# /// script
# requires-python = ">=3.11"
# dependencies = ["matplotlib==3.10.8"]
# ///
"""One chart for each point and task: the steps of our library from left to right in the order of steps.toml,
with a line for each way of use (tree, document), and the reference libraries as horizontal lines. Run by `bench.py report DIRECTORY`, or

    uv run suite/plot.py DIRECTORY
"""

import gzip
import json
import math
import statistics
import sys
from pathlib import Path

import matplotlib

matplotlib.use("svg")
import matplotlib.pyplot as plt

OURS, REFERENCE, TEXT, QUIET, SURFACE = "#2a78d6", "#a9a8a2", "#0b0b0b", "#52514e", "#fcfcfb"
plt.rcParams |= {"svg.fonttype": "none", "svg.hashsalt": "bench", "font.family": "sans-serif", "font.size": 9}


def speeds(directory):
    """{(point, task): {library: [MB/s in each round]}}"""
    found, disturbed = {}, {}
    with gzip.open(directory / "results.jsonl.gz", "rt") as file:
        environment = json.loads(next(file))
        for record in map(json.loads, file):
            if "round" in record and record["status"] == "ok":
                time = statistics.median(record["samples_ns"] or [record["first_ns"]])
                # Disturbed rounds count only where there are no others.
                libraries = (disturbed if record["disturbed"] else found).setdefault(
                    (record["point"], record["task"]), {}
                )
                libraries.setdefault(record["library"], []).append(record["bytes"] / time * 1000)
    for key, libraries in disturbed.items():
        found[key] = libraries | found.get(key, {})
    # The records are in the random order of the measurement, the environment has the order of steps.toml.
    order = list(environment["libraries"])
    return environment, {key: dict(sorted(found[key].items(), key=lambda item: order.index(item[0]))) for key in found}


def ways_of_use(libraries):
    """The names of our steps, and {way of use: {step: values}}. A step without a way
    reads into a tree; where only documents are measured (typed data), it is on their line."""
    names, ways = [], {}
    plain = "tree" if any(library.endswith("-tree") for library in libraries) else "document"
    for library, values in libraries.items():
        if library.startswith("ours:"):
            name, way = library.removeprefix("ours:"), plain
            for known in ("tree", "document"):
                if name.endswith("-" + known):
                    name, way = name.removesuffix("-" + known), known
            names += [name] if name not in names else []
            ways.setdefault(way, {})[name] = values
    return names, ways


def spread_labels(places, gap):
    """Move labels (positions on the logarithmic axis, in increasing order) apart by at least `gap`."""
    placed = []
    for place in places:
        placed.append(max(place, placed[-1] + gap) if placed else place)
    shift = (placed[-1] - places[-1]) / 2
    return [place - shift for place in placed]


def draw(environment, point, task, libraries, target):
    names, ways = ways_of_use(libraries)
    references = {name: statistics.median(v) for name, v in libraries.items() if not name.startswith("ours:")}
    if not names:
        return
    figure, axes = plt.subplots(figsize=(7.2, 4.4), facecolor=SURFACE)
    axes.set_facecolor(SURFACE)
    axes.set_yscale("log")
    for value in references.values():
        axes.axhline(value, color=REFERENCE, linewidth=1, zorder=1)
    everything, last = [*references.values()], []
    for way, steps in ways.items():
        medians = [statistics.median(values) for values in steps.values()]
        ranges = [
            [m - min(v) for m, v in zip(medians, steps.values())],
            [max(v) - m for m, v in zip(medians, steps.values())],
        ]
        dashed = way == "document" and len(ways) > 1
        axes.errorbar([names.index(name) for name in steps], medians, yerr=ranges, color=OURS, linewidth=2,
                      linestyle="--" if dashed else "-", marker="o", markersize=7, markeredgewidth=2,
                      markerfacecolor=SURFACE if dashed else OURS, markeredgecolor=OURS if dashed else SURFACE,
                      elinewidth=1.5, capsize=3, zorder=3)  # fmt: skip
        everything += medians
        last.append((medians[-1], f"ours, {way}" if len(ways) > 1 else "ours", True))
    low, high = math.log10(min(everything)) - 0.15, math.log10(max(everything)) + 0.15
    axes.yaxis.set_major_formatter(lambda value, _: f"{value:,g}")
    axes.yaxis.set_minor_formatter(lambda value, _: "")
    axes.set_ylim(10**low, 10**high)
    axes.set_xlim(-0.4, len(names) - 0.6)
    # Names at the right end, moved apart where the lines are close together.
    ends = sorted([(value, name, False) for name, value in references.items()] + last)
    places = spread_labels([math.log10(value) for value, _, _ in ends], (high - low) / 21)
    for (value, name, mine), place in zip(ends, places):
        axes.annotate(
            f"{name}  {value:,.0f}" if value >= 10 else f"{name}  {value:.2g}", xy=(1, value), xytext=(1.04, (place - low) / (high - low)),
            xycoords=("axes fraction", "data"), textcoords="axes fraction", va="center",
            color=TEXT if mine else QUIET, fontweight="bold" if mine else "normal",
            arrowprops={"arrowstyle": "-", "color": OURS if mine else REFERENCE, "linewidth": 0.7, "shrinkA": 0, "shrinkB": 0, "relpos": (0, 0.5)},
        )  # fmt: skip
    many = len(names) > 6
    axes.set_xticks(range(len(names)), names, rotation=40 if many else 0, ha="right" if many else "center", rotation_mode="anchor")
    axes.set_ylabel("MB of input text per second (logarithmic)", color=QUIET)
    axes.set_title(f"{point}: {task}", loc="left", color=TEXT, fontweight="bold")
    note = f"{environment['plan']['kind']} run {environment['run']}; median, with the range over {environment['plan']['rounds']} processes"
    figure.text(0.01, 0.01, note, color=QUIET, fontsize=7.5)
    axes.tick_params(colors=QUIET, which="both", length=0)
    for side in ("top", "right", "left"):
        axes.spines[side].set_visible(False)
    axes.spines["bottom"].set_color(REFERENCE)
    figure.subplots_adjust(left=0.1, right=0.74, top=0.91, bottom=0.25 if many else 0.13)
    figure.savefig(target, metadata={"Date": None})
    plt.close(figure)


def main():
    directory = Path(sys.argv[1])
    environment, found = speeds(directory)
    target = directory / "charts"
    target.mkdir(exist_ok=True)
    for (point, task), libraries in found.items():
        draw(environment, point, task, libraries, target / f"{point}-{task}.svg")
    print(f"wrote {len(list(target.glob('*.svg')))} charts to {target}")


if __name__ == "__main__":
    main()
