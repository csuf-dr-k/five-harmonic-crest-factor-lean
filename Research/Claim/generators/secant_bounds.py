"""Emit exact rational enclosures and Lean interval proofs for the five secant rows."""

from fractions import Fraction
from math import ceil, floor

from contact_bounds_pilot import CENTER, RADIUS, SCALE, Interval, secant_intervals


def rational(value):
    n, d = value.as_integer_ratio()
    return f"({n} / {d})"


def main():
    box = [Interval(c-r*RADIUS, c+r*RADIUS) for c, r in zip(CENTER, SCALE)]
    rows = secant_intervals(box)
    times = (
        ("false", "false", 8),
        ("false", "false", 9),
        ("true", "true", 10),
        ("false", "false", 11),
        ("false", "true", 12),
    )
    for i, (row, (reciprocal, neg, time)) in enumerate(zip(rows, times)):
        print(f"private theorem secant_row_bounds_{i} (q : Vec) (hq : TightBox q) (x : Row)")
        print("    (hx : Contains localBox x.a x.b x.c x.d) :")
        print(f"    let row := secantRow {reciprocal} {neg} (q {time}) x (candidate q)")
        conclusions = []
        for column, interval in zip("abcd", row):
            scale = 100000
            lo = Fraction(floor(scale * interval.lo) - 1, scale)
            hi = Fraction(ceil(scale * interval.hi) + 1, scale)
            conclusions.append(f"row.{column} ∈ Set.Icc {rational(lo)} {rational(hi)}")
        print("    " + " ∧\n    ".join(conclusions) + " := by")
        print("""  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := hx
  have ha' : x.a ∈ Set.Icc (localBox.a : ℝ) (localBox.b : ℝ) := ⟨ha,hb⟩
  have hb' : x.b ∈ Set.Icc (localBox.c : ℝ) (localBox.d : ℝ) := ⟨hc,hd⟩
  have hc' : x.c ∈ Set.Icc (localBox.e : ℝ) (localBox.f : ℝ) := ⟨he,hf⟩
  have hd' : x.d ∈ Set.Icc (localBox.g : ℝ) (localBox.h : ℝ) := ⟨hg,hh⟩
  clear ha hb hc hd he hf hg hh
  norm_num [localBox, Rat.cast_div] at ha' hb' hc' hd'""")
        for k in (0, 1, 2, 3, 4, 5, 6, 7, time):
            print(f"  have h{k} := tight{k} q hq")
        print("""  clear hq
  norm_num only [secantRow, signedSecant, candidate, secant, phaseMode, timeCoords, orient,
    Bool.false_eq_true, ↓reduceIte, harmonic, chartC, chartS]
  generalize x.a = xa at *
  generalize x.b = xb at *
  generalize x.c = xc at *
  generalize x.d = xd at *
  generalize_contact q
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    dyadic_interval [prec := 64]
""")


if __name__ == "__main__":
    main()
