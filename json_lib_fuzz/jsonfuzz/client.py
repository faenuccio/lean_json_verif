"""A client for `json_server`: the responses JsonLib, and the reference checker give.

    lean.parse(b'[1.50]')   # Parsed(kind='ok', compact=b'[1.5]', value='[0xfe-1]')
    lean.pretty(b'[1.50]')  # b'[1.5]'
    lean.check(b'[1.50]')   # Checked(kind='ok', value='[0xfe-1]')
    lean.parse(b'[1,]')     # Parsed(kind='parse', detail='offset 3: unexpected input')

`value` is the canonical form of the value of a text: two texts have equivalent values
(`JsonSpec.Value.Equiv`) precisely when their canonical forms are equal, so values are compared with
`==` on strings and Python never interprets JSON.

A server that dies or does not answer in time raises `ServerDied`, and is restarted on the next
request. The server is deterministic, so replies (and deaths) are remembered per input.
"""

from __future__ import annotations

import atexit
import os
import select
import subprocess
import tempfile
from collections import OrderedDict
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from .limits import SERVER, limit_memory

HERE = Path(__file__).resolve().parent.parent
DEFAULT_EXE = HERE / ".lake" / "build" / "bin" / "json_server"


@dataclass(frozen=True)
class Parsed:
    """What JsonLib made of some bytes."""
    kind: Literal["ok", "utf8", "parse"]
    detail: str = ""              # the error message, when rejected
    compact: bytes | None = None  # `compress` of the value
    value: str | None = None      # the canonical form of `toValue` of the value

    @property
    def accepted(self) -> bool:
        return self.kind == "ok"


@dataclass(frozen=True)
class Checked:
    """Response from reference checker `JsonSpec.evaluate implPolicy implNumberLimits`."""
    kind: Literal["ok", "utf8", "reject"]
    value: str | None = None

    @property
    def accepted(self) -> bool:
        return self.kind == "ok"


class ServerDied(Exception):
    def __init__(self, kind: Literal["crash", "timeout"], command: str, data: bytes, detail: str):
        super().__init__(f"{command} {kind}: {detail}")
        self.kind, self.command, self.data, self.detail = kind, command, data, detail


class LeanJson:
    def __init__(self, exe: Path = DEFAULT_EXE, timeout: float = 10.0):
        self.exe, self.timeout = exe, timeout
        self.proc: subprocess.Popen[bytes] | None = None
        self.memo: OrderedDict[tuple[str, bytes], tuple[str, str] | ServerDied] = OrderedDict()

    def parse(self, data: bytes) -> Parsed:
        tag, fields = self._ask("parse", data)
        if tag == "ok":
            compact, value = (bytes.fromhex(f) for f in fields.split(" "))
            return Parsed("ok", compact=compact, value=value.decode())
        stage, _, msg = fields.partition(" ")
        return Parsed(stage, detail=msg)  # type: ignore[arg-type]

    def pretty(self, data: bytes) -> bytes | None:
        """`pretty` of the value, or None if the parser rejects `data`."""
        tag, fields = self._ask("pretty", data)
        return bytes.fromhex(fields) if tag == "ok" else None

    def check(self, data: bytes) -> Checked:
        tag, fields = self._ask("check", data)
        if tag == "ok":
            return Checked("ok", value=bytes.fromhex(fields).decode())
        return Checked(fields.partition(" ")[0])  # type: ignore[arg-type]

    def _ask(self, command: str, data: bytes, memo_size: int = 4096) -> tuple[str, str]:
        key = (command, data)
        if key not in self.memo:
            try:
                self.memo[key] = self._request(command, data)
            except ServerDied as died:
                self.memo[key] = died
            if len(self.memo) > memo_size:
                self.memo.popitem(last=False)
        self.memo.move_to_end(key)
        reply = self.memo[key]
        if isinstance(reply, ServerDied):
            raise reply
        return reply

    def close(self) -> None:
        if self.proc is not None:
            self.proc.kill()
            self.proc.wait()
            self.proc = None

    def _request(self, command: str, data: bytes) -> tuple[str, str]:
        proc = self._ensure_started()
        assert proc.stdin and proc.stdout
        try:
            proc.stdin.write(f"{command} {data.hex()}\n".encode())
            proc.stdin.flush()
        except BrokenPipeError:
            raise self._died(command, data) from None
        line = self._read_line(proc.stdout.fileno())
        if line is None:
            self.close()
            raise ServerDied("timeout", command, data, f"no reply within {self.timeout}s")
        if line == b"":
            raise self._died(command, data)
        tag, _, fields = line.decode().partition(" ")
        if fields.startswith("protocol"):
            raise RuntimeError(f"json_server: {fields}")
        return tag, fields

    def _ensure_started(self) -> subprocess.Popen[bytes]:
        if self.proc is None or self.proc.poll() is not None:
            if not self.exe.exists():
                raise FileNotFoundError(f"{self.exe} not found; run `lake build` in {HERE}")
            self.stderr = tempfile.TemporaryFile()
            # Without this, a Lean panic prints a message and carries on with a default value.
            env = {**os.environ, "LEAN_ABORT_ON_PANIC": "1"}
            self.proc = subprocess.Popen(
                [str(self.exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                stderr=self.stderr, env=env, bufsize=0, preexec_fn=lambda: limit_memory(SERVER),
            )
            self.buffer = b""
        return self.proc

    def _read_line(self, fd: int) -> bytes | None:
        """One line from the server; b"" if it exited, None if it timed out. Uses `select` rather
        than `readline`, which would block forever on a server that hangs."""
        while b"\n" not in self.buffer:
            ready, _, _ = select.select([fd], [], [], self.timeout)
            if not ready:
                return None
            chunk = os.read(fd, 1 << 16)
            if not chunk:
                return b""
            self.buffer += chunk
        line, self.buffer = self.buffer.split(b"\n", 1)
        return line

    def _died(self, command: str, data: bytes) -> ServerDied:
        assert self.proc
        code = self.proc.wait()
        self.stderr.seek(0)
        tail = self.stderr.read()[-500:].decode(errors="replace").strip()
        self.proc = None
        if "out of memory" in tail:
            tail += f" (it may use {SERVER / 2**30:g} GiB, see jsonfuzz/limits.py)"
        return ServerDied("crash", command, data, f"exit {code}: {tail}")


lean = LeanJson()
atexit.register(lean.close)
