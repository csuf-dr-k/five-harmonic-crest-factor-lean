"""Emit the primary and reciprocal epigraph coefficients and their Lean checks."""

import sympy as sp


def lean_polynomial(expr, coordinates):
    literals = []
    for powers, coef in sp.Poly(expr, *coordinates).terms():
        factors = [
            f"q {i}" if exponent == 1 else f"(q {i}) ^ {exponent}"
            for i, exponent in enumerate(powers) if exponent
        ]
        if not factors or abs(coef) != 1:
            factors.insert(0, str(abs(coef)))
        literals.append((coef < 0, " * ".join(factors)))
    if not literals:
        return "0"
    first, *rest = literals
    return ("-" if first[0] else "") + first[1] + "".join(
        (" - " if neg else " + ") + term for neg, term in rest
    )


def emit_coefficients(reciprocal):
    z = sp.Symbol("z")
    coordinates = sp.symbols("q0:14")
    c, s = 1, 0
    den = 1 + z*z
    u, v = (z*z - 1 if reciprocal else 1 - z*z), 2*z
    phases = [(1, 0)]
    phases.extend(zip(coordinates[:8:2], coordinates[1:8:2]))
    epigraph = coordinates[13] * den**5
    for k, (ck, sk) in enumerate(phases, 1):
        c, s = u*c - v*s, v*c + u*s
        epigraph += (1 if reciprocal else -1) * (ck*s + sk*c) * den**(5-k)
    poly = sp.Poly(epigraph, z)
    suffix = "Reciprocal" if reciprocal else ""
    print(f"private def epCoeffs{suffix} (q : Vec) : Fin 11 → ℝ :=")
    print("  ![" + ",\n    ".join(
        lean_polynomial(poly.nth(k), coordinates) for k in range(11)
    ) + "]")


def emit_division(n):
    print(f"private def quotient{n} (a : Fin {n+1} → ℝ) (r : ℝ) : Fin {n-1} → ℝ :=")
    print(f"  let b{n-2} := a {n}")
    print(f"  let b{n-3} := a {n-1} + 2 * r * b{n-2}")
    for k in range(n-4, -1, -1):
        print(f"  let b{k} := a {k+2} + 2 * r * b{k+1} - r ^ 2 * b{k+2}")
    print("  ![" + ", ".join(f"b{k}" for k in range(n-1)) + "]")
    print(f"""
private theorem divide{n} (a : Fin {n+1} → ℝ) (r z : ℝ) :
    eval{n} a z = (z - r)^2 * eval{n-2} (quotient{n} a r) z +
      eval{n} a r + (z - r) * slope{n} a r := by
  simp only [eval{n}, eval{n-2}, quotient{n}, slope{n}, Matrix.cons_val]
  ring""")
    if n != 6:
        print(f"""
private theorem divide{n}_slope (a : Fin {n+1} → ℝ) (r z : ℝ) :
    slope{n} a z = 2 * (z - r) * eval{n-2} (quotient{n} a r) z +
      (z - r)^2 * slope{n-2} (quotient{n} a r) z + slope{n} a r := by
  simp only [slope{n}, eval{n-2}, slope{n-2}, quotient{n}, Matrix.cons_val]
  ring

private theorem quotient{n}_contact (a : Fin {n+1} → ℝ) (r s : ℝ) (hne : s ≠ r)
    (hr : eval{n} a r = 0) (hdr : slope{n} a r = 0)
    (hs : eval{n} a s = 0) (hds : slope{n} a s = 0) :
    eval{n-2} (quotient{n} a r) s = 0 ∧ slope{n-2} (quotient{n} a r) s = 0 := by
  have hn : (s - r)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
  have h := divide{n} a r s
  rw [hr, hdr, hs, mul_zero, add_zero, add_zero] at h
  have hq := (mul_eq_zero.mp h.symm).resolve_left hn
  have hd := divide{n}_slope a r s
  rw [hds, hq, hdr, mul_zero, zero_add, add_zero] at hd
  exact ⟨hq, (mul_eq_zero.mp hd.symm).resolve_left hn⟩""")


def main():
    print("-- Generated coefficient identities and synthetic double division.")
    for n in (10, 8, 6, 4):
        print(f"private def eval{n} (a : Fin {n+1} → ℝ) (z : ℝ) : ℝ :=")
        print("  " + " +\n    ".join(
            f"a {i} * z ^ {i}" if i >= 2 else "a 1 * z + a 0" for i in range(n, 0, -1)
        ))
        if n == 4:
            continue
        print(f"private def slope{n} (a : Fin {n+1} → ℝ) (z : ℝ) : ℝ :=")
        print("  " + " +\n    ".join(
            f"{i} * a {i} * z ^ {i-1}" if i >= 2 else "a 1" for i in range(n, 0, -1)
        ))
    for reciprocal in (False, True):
        emit_coefficients(reciprocal)
        suffix = "Reciprocal" if reciprocal else ""
        sign = "+" if reciprocal else "-"
        q_name = "Qr" if reciprocal else "Q"
        r_name = "Rr" if reciprocal else "R"
        print(f"""
private theorem ep_eval{suffix} (q : Vec) (z : ℝ) :
    eval10 (epCoeffs{suffix} q) z = q 13 * D z ^ 5 {sign} contactValue{suffix} q z := by
  simp only [eval10, epCoeffs{suffix}, Matrix.cons_val, contactValue{suffix}, {q_name},
    D, U, V, waveNumerator, modeTerm, harmonic]
  ring

private theorem ep_slope{suffix} (q : Vec) (z : ℝ) :
    D z * slope10 (epCoeffs{suffix} q) z - 10 * z * eval10 (epCoeffs{suffix} q) z =
      -2 * contactSlope{suffix} q z := by
  simp only [slope10, eval10, epCoeffs{suffix}, Matrix.cons_val, contactSlope{suffix},
    {r_name}, D, U, V, derivativeNumerator, derivativeMode, harmonic]
  ring

private theorem ep_slope_zero{suffix} (q : Vec) (z : ℝ)
    (hv : eval10 (epCoeffs{suffix} q) z = 0) (hr : contactSlope{suffix} q z = 0) :
    slope10 (epCoeffs{suffix} q) z = 0 := by
  have h := ep_slope{suffix} q z
  rw [hv, hr, mul_zero, sub_zero, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (D_pos z).ne'""")
    for n in (10, 8, 6):
        emit_division(n)


if __name__ == "__main__":
    main()
