# /// script
# requires-python = ">=3.11"
# dependencies = ["matplotlib==3.10.8"]
# ///
"""The con-leche trials against upstream, in one picture. con-leche, a checker of Lean exports, was built with a JsonLib reader in a series of
controlled trials, each against con-leche's own reader (upstream) in the same blocks; the raw data of each is in `bench/results`.

    uv run bench/con-leche/chart.py

writes `trials.csv` beside this file (per trial, fixture and measure: the medians and ranges of both builds and of the ratio between them in each
block) and draws `bench/con-leche.png` from it. Nothing is estimated: every number comes from the timed rows of the results of a trial.
"""

import csv
import json
import math
import statistics
from pathlib import Path

import matplotlib

matplotlib.use("agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, NullLocator

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
# In the order they were run: name shown, directory of results, the JsonLib build, upstream's build, request issue, results pull request.
# The first three are the production builds; from #148 on both builds also print the time of their phases (the "-ms" builds, diagnostic).
TRIALS = [
    ("adapter", "followup-con-leche-serial", "candidate", "baseline", 142, 143),
    ("app", "followup-con-leche-app", "app", "baseline", 144, 145),
    ("runtime", "followup-con-leche-runtime", "runtime", "upstream", 146, 147),
    ("runtime-ms", "followup-con-leche-phases", "runtime-ms", "upstream-ms", 148, 149),
    ("direct-ms", "followup-con-leche-direct", "direct-ms", "upstream-ms", 151, 152),
    ("fast-ms", "followup-con-leche-fast", "fast-ms", "upstream-ms", 157, 158),
    ("cursor-ms", "followup-con-leche-cursor", "cursor-ms", "upstream-ms", 190, 194),
    ("cursor-lean", "followup-con-leche-lean", "cursor-lean", "upstream-ms", 230, 231),
    ("cursor-C", "followup-con-leche-lean", "cursor-fast", "upstream-ms", 230, 231),
    ("fits-lean", "followup-con-leche-fits", "fits-lean", "upstream-ms", 239, 252),
    ("fits-C", "followup-con-leche-fits", "fits-fast", "upstream-ms", 239, 252),
]
# Name in the results, name shown, colour, marker: in the fixed order of the palette.
FIXTURES = [
    ("good/init-prelude.ndjson", "init-prelude", "#257de0", "o"),
    ("good/perf/grind-ring-5.ndjson", "grind-ring-5", "#f47230", "s"),
    ("good/perf/let-ladder.ndjson", "let-ladder (control)", "#00b894", "^"),
]
# Field of the results, name in trials.csv, title of the panel, ticks of its axis.
MEASURES = [("elapsed", "elapsed", "Whole process (elapsed)", (1, 1.25, 1.5, 2, 3)),
            ("frontend_and_prepare_ms", "frontend", "Front end and preparation", (0.75, 1, 2, 3, 5, 10, 15))]
INK, QUIET, GRID, EDGE, REFERENCE = "#191919", "#666666", "#e4e4e2", "#b5b5b2", "#8c8c8c"
plt.rcParams |= {"font.family": "sans-serif", "font.size": 10}


def value(row, field):
    """Milliseconds."""
    return row["elapsed_ns"] / 1e6 if field == "elapsed" else float(row[field]) if row.get(field) is not None else None


def table():
    """One row per trial, fixture and measure that the results have."""
    rows = []
    for name, directory, ours, theirs, issue, pull in TRIALS:
        timed = [json.loads(line) for line in open(BENCH / "results" / directory / "results.jsonl")]
        timed = [row for row in timed if row["mode"] == "time"]
        for fixture, *_ in FIXTURES:
            for field, measure, *_ in MEASURES:
                blocks = {}
                for row in timed:
                    if row["fixture"] == fixture and value(row, field) is not None:
                        block = blocks.setdefault(row.get("block", row.get("pair")), {})
                        assert row["build"] not in block, f"{directory}: two timed rows of {row['build']} on {fixture} in one block"
                        block[row["build"]] = value(row, field)
                pairs = [(b[ours], b[theirs]) for b in blocks.values() if ours in b and theirs in b]
                if not pairs:
                    continue
                a, u = [p[0] for p in pairs], [p[1] for p in pairs]
                ratios = [x / y for x, y in pairs]
                rows.append({
                    "trial": name, "issue": issue, "results_pr": pull, "fixture": fixture.rsplit("/", 1)[1].removesuffix(".ndjson"),
                    "measure": measure, "build": ours, "upstream_build": theirs, "blocks": len(pairs),
                    "build_median_ms": f"{statistics.median(a):.1f}", "build_min_ms": f"{min(a):.1f}", "build_max_ms": f"{max(a):.1f}",
                    "upstream_median_ms": f"{statistics.median(u):.1f}", "upstream_min_ms": f"{min(u):.1f}", "upstream_max_ms": f"{max(u):.1f}",
                    "ratio_median": f"{statistics.median(ratios):.3f}", "ratio_min": f"{min(ratios):.3f}", "ratio_max": f"{max(ratios):.3f}",
                })  # fmt: skip
    return rows


def spread(values, gap):
    """Positions for labels at the given heights (logarithms), moved apart by at least gap, as little as possible."""
    order = sorted(range(len(values)), key=lambda i: values[i])
    placed = [values[i] for i in order]
    for _ in range(50):
        for k in range(1, len(placed)):
            if placed[k] - placed[k - 1] < gap:
                middle, half = (placed[k] + placed[k - 1]) / 2, gap / 2
                placed[k - 1], placed[k] = middle - half, middle + half
    result = [0.0] * len(values)
    for k, i in enumerate(order):
        result[i] = placed[k]
    return result


def draw(rows, path):
    widths = [sum(1 for t in TRIALS if any(r["trial"] == t[0] and r["measure"] == m for r in rows)) for _, m, _, _ in MEASURES]
    figure, axes = plt.subplots(1, 2, figsize=(13.5, 5.9), gridspec_kw={"width_ratios": [w + 2 for w in widths], "wspace": 0.28})
    figure.patch.set_facecolor("white")
    for ax, (_, measure, title, choices) in zip(axes, MEASURES):
        trials = [t for t in TRIALS if any(r["trial"] == t[0] and r["measure"] == measure for r in rows)]
        x = {t[0]: i for i, t in enumerate(trials)}
        ax.axhline(1, color=REFERENCE, linewidth=1.2, linestyle=(0, (4, 3)), zorder=1)
        ends = []
        for k, (fixture, label, color, marker) in enumerate(FIXTURES):
            short = fixture.rsplit("/", 1)[1].removesuffix(".ndjson")
            mine = [r for r in rows if r["measure"] == measure and r["fixture"] == short]
            xs = [x[r["trial"]] + (k - 1) * 0.1 for r in mine]
            mid = [float(r["ratio_median"]) for r in mine]
            low = [m - float(r["ratio_min"]) for m, r in zip(mid, mine)]
            high = [float(r["ratio_max"]) - m for m, r in zip(mid, mine)]
            ax.plot(xs, mid, color=color, linewidth=2, zorder=3)
            ax.errorbar(xs, mid, yerr=[low, high], fmt="none", ecolor=color, elinewidth=1.4, capsize=3, zorder=3)
            ax.plot(xs, mid, linestyle="none", marker=marker, markersize=8, color=color, markeredgecolor="white", markeredgewidth=1.2, zorder=4)
            ends.append((xs[-1], mid[-1], label.split(" (")[0], mine[-1]))
        ax.set_yscale("log")
        top = max(float(r["ratio_max"]) for r in rows if r["measure"] == measure)
        bottom = min(float(r["ratio_min"]) for r in rows if r["measure"] == measure)
        ax.set_ylim(bottom / 1.12, top * 1.15)
        ticks = [t for t in choices if bottom / 1.12 <= t <= top * 1.15]
        ax.yaxis.set_major_locator(FixedLocator(ticks))
        ax.yaxis.set_minor_locator(NullLocator())
        ax.set_yticklabels([f"{t:g}×" for t in ticks])
        ax.set_xticks(range(len(trials)), [f"{t[0]}\n#{t[5]}" for t in trials], rotation=40, ha="right",
                      rotation_mode="anchor")
        ax.set_xlim(-0.5, len(trials) - 0.5 + 2)
        ax.grid(axis="y", color=GRID, linewidth=0.8, zorder=0)
        for side in ("top", "right"):
            ax.spines[side].set_visible(False)
        for side in ("left", "bottom"):
            ax.spines[side].set_color(EDGE)
        ax.tick_params(colors=QUIET, labelcolor=INK, labelsize=9)
        ax.set_title(title, color=INK, fontsize=11, loc="left", pad=10)
        ax.set_ylabel("build ÷ upstream, same blocks (log scale; lower is better)", color=QUIET, fontsize=9)
        ax.text(-0.45, 1, "upstream", color=QUIET, fontsize=8.5, va="bottom", ha="left")
        # Direct labels at the ends, with the values of the latest trial, moved apart so that they do not collide.
        span = math.log(top * 1.15) - math.log(bottom / 1.12)
        gap = 0.085 * span
        heights = spread([math.log(e[1]) for e in ends], gap)
        # No label on the line of parity: if one is near it, all move up together until it is half a gap above it.
        closest = min(heights, key=abs)
        if abs(closest) < gap / 2:
            heights = [h + gap / 2 - closest for h in heights]
        for (ex, ey, label, r), h in zip(ends, heights):
            ax.annotate(f"{label}  {float(r['ratio_median']):.3f}", (ex, ey), xytext=(len(trials) - 1 + 0.32, math.exp(h)), textcoords="data",
                        color=INK, fontsize=9, va="center", ha="left", bbox={"facecolor": "white", "edgecolor": "none", "pad": 1},
                        arrowprops={"arrowstyle": "-", "color": EDGE, "linewidth": 0.8, "shrinkA": 0, "shrinkB": 5})  # fmt: skip
        if measure == "elapsed":
            # The production builds and the diagnostic builds that print their phases.
            ax.axvline(2.5, color=EDGE, linewidth=1, zorder=0)
            for at, text in ((1, "production builds"), (4.5, "diagnostic builds (phases timed)")):
                ax.text(at, 1.0, text, color=QUIET, fontsize=8.5, ha="center", va="bottom", transform=ax.get_xaxis_transform())
    handles = [Line2D([], [], color=c, marker=m, linewidth=2, markersize=8, markeredgecolor="white", label=l) for _, l, c, m in FIXTURES]
    handles.append(Line2D([], [], color=REFERENCE, linestyle=(0, (4, 3)), linewidth=1.2, label="upstream (parity)"))
    figure.legend(handles=handles, loc="lower center", ncol=4, frameon=False, fontsize=9, labelcolor=INK, bbox_to_anchor=(0.5, -0.01))
    title = "con-leche with a JsonLib reader against con-leche's own reader, trial by trial"
    figure.suptitle(title, color=INK, fontsize=13, x=0.06, ha="left", y=0.99)
    note = ("Log scale. Median of the per-block ratio, whiskers the range over 7 or 8 blocks, slow runs kept; one core, fixed frequency. "
            "Pull requests under each trial.\nFront-end times are whole milliseconds, so the let-ladder control (3–4 ms) moves in steps of 25–33 %.")
    figure.text(0.06, 0.885, note, color=QUIET, fontsize=9, ha="left", linespacing=1.4)
    figure.subplots_adjust(left=0.06, right=0.99, top=0.82, bottom=0.17)
    figure.savefig(path, dpi=110, facecolor="white")


def main():
    rows = table()
    with open(HERE / "trials.csv", "w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    draw(rows, BENCH / "con-leche.png")


if __name__ == "__main__":
    main()
