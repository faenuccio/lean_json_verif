# /// script
# requires-python = ">=3.11"
# dependencies = ["matplotlib==3.10.8", "pillow==12.0.0"]
# ///
"""The speed of our library beside five others, in one picture, and how it changed from step to step of steps.toml, in an animation. Two charts:
`speed.png` and `speed.gif` show the relative speed on a logarithmic scale, which is fair to every test; `time.png` and `time.gif` show the
relative time on a linear scale, which shows how much time the steps saved.
Run by `bench.py speed`, or

    uv run suite/speed.py [--steps STEP...] [--to DIRECTORY] -- RUN...

where each RUN is a directory of results. Each test has a scale of its own: in each run, the geometric mean of the two middle ones of the four
other libraries of `OTHERS`. It does not depend on ours, one extreme result does not move it, and as it comes from the same run, results of several days fit together.
A test is shown if all five libraries have it, ours at every step. From the step of the routines in C on, ours has two lines: the version all in Lean, the default build (solid; the steps of `steps.toml` with `pure = true`, each the version of its commit all in Lean), and the same version with the routines in C (dashed; the default build before #193, the opt-in fast mode since). The libraries of `ALSO` are drawn on the same scale, which they do not change, where they were measured.
"""

import argparse
import gzip
import json
import math
import statistics
import tomllib
from pathlib import Path

import matplotlib

matplotlib.use("agg")
import matplotlib.pyplot as plt
import numpy
from matplotlib.legend_handler import HandlerLine2D
from matplotlib.lines import Line2D
from PIL import Image

BENCH = Path(__file__).resolve().parent.parent
# Name in the results, name shown, colour (told apart also by the colour-blind), marker.
OTHERS = [("lean-core", "Lean core", "#ec4647", "s"), ("serde", "serde_json", "#00b894", "^"),
          ("yyjson", "yyjson", "#f2a600", "D"), ("simdjson", "simdjson", "#8a3aa0", "v")]  # fmt: skip
# Drawn as well, but not part of the scale, so that adding one moves no line; a test is shown also where they were not measured.
ALSO = [("python", "Python json", "#3e2723", "X"), ("rapidjson", "RapidJSON", "#7fb800", "P"), ("nlohmann", "nlohmann/json", "#00a8cc", "h")]
OURS, INK, QUIET, GRID, EDGE, SURFACE = "#257de0", "#1c1c1c", "#5c5c5c", "#e4e4e2", "#b5b5b2", "#ffffff"
# Ours is drawn twice from the step of the routines in C on, the step that is pure (steps.toml) being the same version all in Lean: solid all in
# Lean, the default build since #193, dashed with the routines in C (the default before #193, opt-in since: `-K fast=true`, `-K cRoutines=true` from #249 on); before, they are one version and one line.
LEAN_LABEL, FAST_LABEL, FAST_STYLE = "ours, all in Lean", "ours, fast (C)", {"linestyle": (0, (3.5, 2)), "marker": "p"}
FADED = 0.6  # how far the colours of the others are mixed with the background, so that ours stands out
# The libraries measured only when named (see "Three more drivers" in README.md), drawn as those of ALSO where a run has them.
ALSO += [("yojson", "yojson", "#d9622b", "<"), ("node", "Node", "#c51b7d", "*"), ("jackson", "Jackson", "#546e7a", ">")]


class MarkFirst(HandlerLine2D):
    """The legend of the two lines of ours: the mark at the left end of the handle, so that the line beside it shows whether it is solid or dashed
    (a mark in the middle of a short handle leaves two stubs, and solid looks dashed)."""

    def create_artists(self, legend, orig_handle, xdescent, ydescent, width, height, fontsize, trans):
        y = height / 2 - ydescent
        line = Line2D([-xdescent, -xdescent + width], [y, y])
        mark = Line2D([-xdescent + 0.2 * width], [y])
        self.update_prop(line, orig_handle, legend)
        self.update_prop(mark, orig_handle, legend)
        line.set_marker("None")
        mark.set_linestyle("None")
        for artist in (line, mark):
            artist.set_transform(trans)
        return [line, mark]


# The dashes of the line of ours with the routines in C in the legend: shorter than on the chart, so that a short handle shows several.
LEGEND_DASHES = (0, (1.2, 0.8))


def faded(color):
    """The colour mixed with the background (not drawn transparent, so that the animation keeps one palette)."""
    mix = [round(int(color[i : i + 2], 16) * (1 - FADED) + int(SURFACE[i : i + 2], 16) * FADED) for i in (1, 3, 5)]
    return "#" + "".join(f"{c:02x}" for c in mix)

TASKS = {"read": "Reading", "write": "Writing"}
GROUPS = {
    "strings and spacing": "strings_plain strings_non_ascii strings_unicode_escapes strings_escapes texts_lines texts_french texts_short whitespace",
    "structure": "small_containers array_flat object_flat records nested_100",
    "numbers": "integers decimals_17 exponents",
    "size": "documents_100k size_1KB size_100KB size_10MB",
    "real files": "twitter twitterescaped citm_catalog canada gsoc-2018 poet lottie github_events",
}
# For each chart: file name, title, label of the axis, scale, range, ticks, whether time (1 / speed) is shown, and the scale in the note.
CHARTS = [
    ("speed", "Speed in each test, higher is faster", "relative speed", "log", (0.07, 4), [0.1, 0.2, 0.5, 1, 2, 4], False, "Logarithmic"),
    ("time", "Time in each test, lower is faster", "relative time", "linear", (0, 12), [0, 1, 2, 4, 6, 8, 10, 12], True, "Linear"),
]
LENGTH, ENDS, MOVES = 15000, 1500, 4  # milliseconds of the animation if its last picture lasted ENDS, and of its first; pictures between two steps
HOLD = 5000  # milliseconds the last picture is in fact held, in place of ENDS, before the animation starts again
plt.rcParams |= {"font.family": "sans-serif", "font.size": 10}


class Speeds:
    """The relative speed of every library in every test: the median over the runs, in each of them the median over the processes."""

    def __init__(self, runs):
        self.environments, self.found = [], {}
        rejected = set()
        for run in runs:
            times = {}
            with gzip.open(run / "results.jsonl.gz", "rt") as file:
                self.environments.append(json.loads(next(file)))
                for record in map(json.loads, file):
                    if "round" not in record:
                        continue
                    if record["status"] == "rejected":
                        rejected.add((record["point"], record["library"]))
                    elif record["status"] == "ok" and record.get("samples_ns"):
                        time = statistics.median(record["samples_ns"]) / record["bytes"]
                        test = times.setdefault((record["point"], record["task"]), {})
                        test.setdefault(record["library"], []).append((record["disturbed"], time))
            for test, libraries in times.items():
                # Disturbed processes count only where there are no others.
                medians = {
                    library: statistics.median([t for bad, t in values if not bad] or [t for _, t in values])
                    for library, values in libraries.items()
                    if (test[0], library) not in rejected
                }
                if all(name in medians for name, *_ in OTHERS):
                    middle = sorted(medians[name] for name, *_ in OTHERS)[1:3]
                    for library, time in medians.items():
                        self.found.setdefault((*test, library), []).append(math.sqrt(middle[0] * middle[1]) / time)
        self.rejected = rejected

    def __call__(self, point, task, library):
        values = self.found.get((point, task, library))
        return None if not values or (point, library) in self.rejected else statistics.median(values)

    def ours(self, point, task, step):
        """A step with several modes reads and writes trees as `tree`, and typed data as `document`."""
        mode = "document" if task.endswith("-typed") else "tree"
        return self(point, task, f"ours:{step['name']}" + (f"-{mode}" if mode in step.get("modes", []) else ""))


def layout(speeds, steps):
    """The tests from left to right: [(name of the group, typed, [(point, place)])]"""
    last = [step for step in steps if not step.get("pure")][-1]

    for step in steps:
        if not any(library.startswith(f"ours:{step['name']}") for _, _, library in speeds.found):
            raise SystemExit(f"the step {step['name']} was not measured")

    def complete(point, suffix):
        tasks = [task + suffix for task in TASKS]
        return all(speeds(point, task, name) for task in tasks for name, *_ in OTHERS) and all(
            speeds.ours(point, task, step) for task in tasks for step in steps
        )

    measured = list(dict.fromkeys(point for point, _, _ in speeds.found))
    known = [point for names in GROUPS.values() for point in names.split()]
    groups = [(name, "", names.split()) for name, names in GROUPS.items()]
    groups += [("others", "", [point for point in measured if point not in known]), ("typed data", "-typed", measured)]
    result, place, left_out = [], 0.0, []
    read = {(point, task) for point, task, _ in speeds.found}
    for name, suffix, points in groups:
        left_out += [point + suffix for point in points if (point, "read" + suffix) in read and not complete(point, suffix)]
        shown = sorted((p for p in points if complete(p, suffix)), key=lambda p: speeds.ours(p, "read" + suffix, last))
        if shown:
            result.append((name, suffix, [(point, place + i) for i, point in enumerate(shown)]))
            place += len(shown) + 0.6
    if left_out:
        print("not measured for all steps and libraries, so left out:", *left_out)
    if not result:
        raise SystemExit("no test was measured for all steps and libraries")
    return result


def note(environments, scale):
    """What the reader has to know about the measurement."""
    days = sorted({environment[key][:10] for environment in environments for key in ("started", "finished") if environment.get(key)})
    kinds = sorted({environment["plan"]["kind"] for environment in environments})
    processes = sorted({rounds for environment in environments for rounds in environment.get("rounds_per_result", [environment["plan"]["rounds"]])})
    return (
        f"{' and '.join(kinds).capitalize()} measurement of {' to '.join(dict.fromkeys((days[0], days[-1])))}, one core, median of {' or '.join(map(str, processes))} processes. "
        f"{scale} scale. Lines only guide the eye. Points beyond the scale are not drawn; lines towards them stop at its edge."
    )


class Axis:
    """What is drawn of a relative speed: itself or the time. A line goes on to the edge towards a point beyond the range, which is not drawn."""

    def __init__(self, chart):
        _, _, _, self.scale, (self.low, self.high), _, self.time, _ = chart

    def values(self, speeds):
        return [math.nan if speed is None else 1 / speed if self.time else speed for speed in speeds]

    def points(self, speeds):
        return [value if self.low <= value <= self.high else math.nan for value in self.values(speeds)]


class Line:
    """A line with its points: the line is cut off by the edge of the axes, the points beyond it are left out."""

    def __init__(self, axes, axis, places, speeds, **style):
        self.axis = axis
        plain = {key: value for key, value in style.items() if key not in ("marker", "markersize", "label")}
        (self.line,) = axes.plot(places, axis.values(speeds), **plain)
        # The marks only mark; a line through them again would start its dashes anew after each gap.
        (self.marks,) = axes.plot(places, axis.points(speeds), markeredgecolor=SURFACE, markeredgewidth=1, **{**style, "linestyle": "none"})
        self.handle = Line2D([], [], markeredgecolor=SURFACE, markeredgewidth=1, **style)  # for the legend: line and mark

    def set(self, speeds):
        self.line.set_ydata(self.axis.values(speeds))
        self.marks.set_ydata(self.axis.points(speeds))

    def show(self, shown):
        self.line.set_visible(shown)
        self.marks.set_visible(shown)


def draw(speeds, steps, leans, groups, chart):
    """The picture at the last step; also the lines of ours with their values, and the text that names the step. `leans` are
    the steps of a version all in Lean, in order: the line starts at the first step that has the commit of the first, and from the step of
    each on it shows that one."""
    starts = [next((i for i, step in enumerate(steps) if step["commit"] == lean["commit"]), 0) for lean in leans]
    first_lean = starts[0] if starts else 0
    lean = leans[0] if leans else None
    solid = LEAN_LABEL if lean else "ours"
    _, heading, quantity, scale, (low, high), ticks, _, words = chart
    axis = Axis(chart)
    figure, both = plt.subplots(2, 1, figsize=(15, 10), sharex=True, sharey=True, facecolor=SURFACE)
    moving, legend = [], {}
    for axes, (task, title) in zip(both, TASKS.items()):
        axes.set_yscale(scale)
        axes.set_ylim(low, high)
        axes.set_axisbelow(True)
        axes.grid(axis="y", color=GRID, linewidth=0.8)
        for _, _, tests in groups[:-1]:
            axes.axvline(tests[-1][1] + 0.8, color=GRID, linewidth=1)
        for _, suffix, tests in groups:
            places = [place for _, place in tests]

            def line(values, axes=axes, places=places, label=None, **style):
                drawn = Line(axes, axis, places, values, **style)
                legend[label] = drawn.handle
                return drawn

            for name, label, color, marker in reversed(OTHERS + ALSO):
                values = [speeds(point, task + suffix, name) for point, _ in tests]
                if any(value is not None for value in values):
                    line(values, label=label, color=faded(color), marker=marker, markersize=5.5, linewidth=1.2, zorder=3)
            mine = [[speeds.ours(point, task + suffix, step) for point, _ in tests] for step in steps]
            values = mine
            if lean:
                # The solid line: the version all in Lean from its first step on, before it the one version there is.
                same = [[speeds.ours(point, task + suffix, pure) for point, _ in tests] for pure in leans]
                values = mine[:first_lean] + [same[max(k for k, start in enumerate(starts) if start <= i)] for i in range(first_lean, len(steps))]
            moving.append((line(values[-1], label=solid, color=OURS, marker="o", markersize=9, linewidth=3, zorder=5), values, 0))
            if lean:
                # The dashed line, with the routines in C: before the first step all in Lean it has the values of the solid one, and is not shown.
                moving.append((line(mine[-1], label=FAST_LABEL, color=OURS, markersize=9, linewidth=3, zorder=6, **FAST_STYLE), mine, first_lean))
        axes.set_title(title, loc="left", color=INK, fontweight="bold", fontsize=12)
        axes.set_ylabel(quantity, color=QUIET)
        axes.set_yticks(ticks, [f"{tick:g}" for tick in ticks])
        axes.minorticks_off()
        axes.tick_params(colors=QUIET, length=0, which="both")
        for side in ("top", "right", "left"):
            axes.spines[side].set_visible(False)
        axes.spines["bottom"].set_color(EDGE)
    tests = [test for _, _, tests in groups for test in tests]
    both[1].set_xticks([place for _, place in tests], [point for point, _ in tests], rotation=45, ha="right", rotation_mode="anchor", color=INK)
    both[0].set_xlim(-0.6, tests[-1][1] + 0.6)
    for name, _, tests in groups:
        middle = (tests[0][1] + tests[-1][1]) / 2
        both[0].text(middle, 1.09, name, transform=both[0].get_xaxis_transform(), ha="center", color=QUIET, fontsize=10.5)
    names = [solid, *([FAST_LABEL] if lean else [])] + [label for _, label, _, _ in OTHERS + ALSO if label in legend]
    if lean:
        legend[FAST_LABEL].set_linestyle(LEGEND_DASHES)
    # In one row under the name of the step, which may be long, so that neither covers the other.
    figure.legend([legend[name] for name in names], names, loc="upper left", ncol=len(names), frameon=False, bbox_to_anchor=(0.05, 0.925), fontsize=9.5, columnspacing=1.0, handlelength=2.0,
                  handler_map={legend[name]: MarkFirst() for name in names[:2] if lean})  # fmt: skip
    figure.text(0.055, 0.965, heading, fontsize=16, fontweight="bold", color=INK)
    stage = figure.text(0.055, 0.933, f"Ours, after: {steps[-1]['title']}", color=OURS, fontsize=12, fontweight="bold")
    figure.text(0.055, 0.012, note(speeds.environments, words), color=QUIET, fontsize=9)
    figure.subplots_adjust(left=0.055, right=0.985, top=0.845, bottom=0.17, hspace=0.15)
    return figure, moving, stage, axis


def animate(figure, moving, stage, axis, steps, target):
    """One picture for each step, shown for a while, and a few between, reaching the last in `LENGTH - ENDS` milliseconds whatever the
    number of steps. All have the same colours, so that only what changes is stored. It holds the last picture for `HOLD` milliseconds,
    so that the final result can be read, and then starts again: `loop=0` makes Pillow write a NETSCAPE2.0 block that repeats it forever."""
    figure.set_dpi(75)
    pictures, durations = [], []

    def picture(first, second, weight, duration):
        for line, values, start in moving:
            line.set([a ** (1 - weight) * b**weight for a, b in zip(values[first], values[second])])
            line.show(second >= start)  # a line that starts at a step grows out of the other one on the way to it
        shown = second if weight > 0.5 else first
        stage.set_text(f"Version {shown + 1} of {len(steps)}: {steps[shown]['title']}")
        figure.canvas.draw()
        pictures.append(Image.fromarray(numpy.asarray(figure.canvas.buffer_rgba())[..., :3].copy()))
        durations.append(duration)

    last = len(steps) - 1
    each = (LENGTH - 2 * ENDS) / max(last, 1)  # for each step after the first: the pictures that lead to it, then it
    move = round(0.4 * each / MOVES, -1)  # a GIF counts in hundredths of a second
    for i in range(len(steps)):
        picture(i, i, 0, HOLD if i == last else ENDS if i == 0 else round(each - MOVES * move, -1))
        if i < last:
            for j in range(1, MOVES + 1):
                picture(i, i + 1, (1 - math.cos(math.pi * j / (MOVES + 1))) / 2, move)
    palette = pictures[-1].quantize(64, dither=Image.Dither.NONE)
    pictures = [p.quantize(palette=palette, dither=Image.Dither.NONE) for p in pictures]
    for p in pictures:  # the background is the nearest colour of the palette, which is not quite white
        colors, background = p.getpalette(), 3 * p.getpixel((0, 0))
        p.putpalette(colors[:background] + [255, 255, 255] + colors[background + 3 :])
    pictures[0].save(target, save_all=True, append_images=pictures[1:], duration=durations, loop=0, optimize=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--steps", nargs="+", help="draw only these steps of steps.toml (default: all)")
    parser.add_argument("--to", type=Path, default=BENCH, help="the directory for the four files (default: bench/)")
    parser.add_argument("runs", nargs="+", type=Path)
    arguments = parser.parse_args()
    speeds = Speeds(arguments.runs)
    steps = tomllib.loads((BENCH / "steps.toml").read_text())["step"]
    if arguments.steps:
        if unknown := set(arguments.steps) - {step["name"] for step in steps}:
            raise SystemExit(f"no such step: {' '.join(sorted(unknown))}")
        steps = [step for step in steps if step["name"] in arguments.steps]
    for step in steps:
        step.setdefault("title", step["name"])
    groups = layout(speeds, steps)
    leans = [step for step in steps if step.get("pure")]
    steps = [step for step in steps if not step.get("pure")]  # the versions; those all in Lean are a second line
    for chart in CHARTS:
        figure, moving, stage, axis = draw(speeds, steps, leans, groups, chart)
        figure.savefig(arguments.to / f"{chart[0]}.png", dpi=110, metadata={"Software": None})
        animate(figure, moving, stage, axis, steps, arguments.to / f"{chart[0]}.gif")
        plt.close(figure)
    print(f"wrote speed.png, speed.gif, time.png and time.gif: {2 * sum(len(tests) for _, _, tests in groups)} tests, {len(steps)} steps")
    for task in TASKS:
        means = [statistics.geometric_mean(speeds.ours(p, task + s, step) for _, s, tests in groups if not s for p, _ in tests) for step in (steps[0], *leans[-1:], steps[-1])]
        now = f"{means[1]:.2f} now all in Lean, {means[2]:.2f} with the routines in C" if leans else f"{means[1]:.2f} now"
        print(f"  {task}, trees: {means[0]:.2f} at the start, {now}")


if __name__ == "__main__":
    main()
