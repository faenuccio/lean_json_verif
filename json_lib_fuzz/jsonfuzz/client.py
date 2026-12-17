"""A client for a Lean server that answers each line with one line.

A server that dies or does not answer in time raises `ServerDied`, and is restarted on the next request.
"""

from __future__ import annotations

import atexit
import os
import select
import subprocess
import tempfile
from pathlib import Path
from typing import Literal

from .limits import SERVER, limit_memory


class ServerDied(Exception):
    def __init__(self, kind: Literal["crash", "timeout"], detail: str):
        super().__init__(f"{kind}: {detail}")
        self.kind, self.detail = kind, detail


class LeanServer:
    def __init__(self, exe: Path, timeout: float):
        self.exe, self.timeout = exe, timeout
        self.proc: subprocess.Popen[bytes] | None = None
        atexit.register(self.close)

    def ask(self, request: str) -> str:
        proc = self._ensure_started()
        assert proc.stdin and proc.stdout
        try:
            proc.stdin.write(request.encode() + b"\n")
            proc.stdin.flush()
        except BrokenPipeError:
            raise self._died() from None
        line = self._read_line(proc.stdout.fileno())
        if line is None:
            self.close()
            raise ServerDied("timeout", f"no reply within {self.timeout}s")
        if line == b"":
            raise self._died()
        return line.decode()

    def close(self) -> None:
        if self.proc is not None:
            self.proc.kill()
            self.proc.wait()
            self.proc = None

    def _ensure_started(self) -> subprocess.Popen[bytes]:
        if self.proc is None or self.proc.poll() is not None:
            if not self.exe.exists():
                raise FileNotFoundError(f"{self.exe} not found; run `lake build` first")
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

    def _died(self) -> ServerDied:
        assert self.proc
        code = self.proc.wait()
        self.stderr.seek(0)
        tail = self.stderr.read()[-500:].decode(errors="replace").strip()
        self.proc = None
        if "out of memory" in tail:
            tail += f" (it may use {SERVER / 2**30:g} GiB, see jsonfuzz/limits.py)"
        return ServerDied("crash", f"exit {code}: {tail}")
