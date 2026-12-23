# Adapted from the Apache-2.0 four-harmonic contraction generator by Keaton Coletti and Pawel Kalczynski.
"""Exact rational bounds for the centered contraction of the frozen contact system."""

import argparse

import sympy as sp

CENTER = tuple(map(sp.Rational, """
.884225101365 .467060991859 .494047420707 .869434957943 .247737918766
-.968827086536 .288847768770 .957375039614 .152850858179 2.712313749557
-.012784041243 -2.588695405725 -.319019334857 2.343516036025
""".split()))
BOX = tuple(zip(
    map(sp.Rational, ".88421 .46705 .49403 .86942 .24772 -.96884 .28883 .95736 .15283 2.71225 -.01280 -2.58875 -.31904 2.34350".split()),
    map(sp.Rational, ".88424 .46708 .49406 .86945 .24776 -.96881 .28887 .95739 .15287 2.71238 -.01277 -2.58864 -.31900 2.34354".split()),
))
SCALE = tuple(sp.ceiling(10**5 * max(c-lo, hi-c)) / 10**5
              for c, (lo, hi) in zip(CENTER, BOX))
RADIUS = sp.Rational(1, 10**6)
Y = sp.symbols("y0:14")


def polynomials():
    q = [c + r*y for c, r, y in zip(CENTER, SCALE, Y)]
    phases = [(1, 0)] + list(zip(q[:8:2], q[1:8:2]))
    equations = [c*c + s*s - 1 for c, s in phases[1:]]
    for i, (z, sign) in enumerate(zip(q[8:13], (1, 1, -1, 1, -1))):
        den, u, v = 1+z*z, 1-z*z, 2*z
        if i == 2:
            u = -u
        value, slope, cos, sin = -sign*q[13]*den**5, 0, 1, 0
        for k, (c, s) in enumerate(phases, 1):
            cos, sin = sp.expand(u*cos-v*sin), sp.expand(v*cos+u*sin)
            value += (c*sin+s*cos)*den**(5-k)
            slope += k*(c*cos-s*sin)*den**(5-k)
        equations.extend((value, slope))
    return [sp.Poly(expr, *Y) for expr in equations]


def lean_rat(value):
    n, d = map(int, sp.Rational(value).as_numer_denom())
    return str(n) if d == 1 else f"({n} / {d})"


def lean_vector(values):
    return "![" + ", ".join(values) + "]"


def lean_matrix(matrix):
    return "![\n  " + ",\n  ".join(
        lean_vector(lean_rat(value) for value in matrix.row(i))
        for i in range(matrix.rows)
    ) + "]"


def emit(linear, inverse, polys, sample_row=None):
    """Emit the exact centered coefficients and the Lean expansion proofs."""
    print("private noncomputable def center : Vec :=\n  " + lean_vector(map(lean_rat, CENTER)))
    print("private noncomputable def scale : Vec :=\n  " + lean_vector(map(lean_rat, SCALE)))
    print("private noncomputable def point (x : Vec) : Vec := fun i => center i + scale i * x i")
    print("private def linear : Mat := " + lean_matrix(linear))
    print("private def inverse : Mat := " + lean_matrix(inverse))
    rows = []
    indices = range(len(Y)) if sample_row is None else (sample_row,)
    for i, poly in enumerate(polys):
        terms = []
        if i in indices:
            for powers, coef in poly.terms():
                if sum(powers) == 1:
                    continue
                factors = [str(j) for j, count in enumerate(powers) for _ in range(count)]
                terms.append(f"({lean_rat(coef)}, [{', '.join(factors)}])")
        rows.append("[" + ",\n    ".join(terms) + "]")
    print("private def remainder : Fin 14 → Poly :=\n  ![" + ",\n  ".join(rows) + "]")
    for i in indices:
        print(f"""
private theorem expansion_{i} (x : Vec) :
    equations (point x) {i} = matApply linear x {i} + eval x (remainder {i}) := by
  norm_num [equations, point, center, scale, matApply, linear, remainder, eval,
    monomial, Fin.sum_univ_succ, Matrix.cons_val, contactValue, contactValueReciprocal,
    contactSlope, contactSlopeReciprocal, Q, Qr, R, Rr, D, U, V, waveNumerator,
    modeTerm, derivativeNumerator, derivativeMode, harmonic]
  ring""")
    if sample_row is None:
        print("""
private theorem expansion (x : Vec) :
    equations (point x) = matApply linear x + (fun i => eval x (remainder i)) := by
  funext i
  fin_cases i""")
        for i in indices:
            print(f"  · exact expansion_{i} x")


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit", action="store_true")
    mode.add_argument("--sample-row", type=int, choices=range(len(Y)))
    args = parser.parse_args()
    polys = polynomials()
    linear = sp.Matrix([[p.coeff_monomial(y) for y in Y] for p in polys])
    inverse = linear.inv()
    assert inverse * linear == sp.eye(len(Y))
    if args.emit or args.sample_row is not None:
        emit(linear, inverse, polys, args.sample_row)
        return
    weights = sp.Matrix([
        sum(abs(c)*sum(m) for m, c in p.terms() if sum(m) >= 2)
        for p in polys
    ])
    lipschitz = max(inverse.applyfunc(abs)*weights)
    residual = max(map(abs, inverse*sp.Matrix([p.coeff_monomial(1) for p in polys])))
    for c, r, (lo, hi) in zip(CENTER, SCALE, BOX):
        assert c-r <= lo < c-r*RADIUS < c+r*RADIUS < hi <= c+r
    print("Center", CENTER)
    print("Scale", SCALE)
    print("Terms per row", [len(p.terms()) for p in polys])
    print("Lipschitz bound", float(lipschitz))
    print("Center displacement bound", float(residual))
    assert lipschitz < sp.Rational(3, 4)
    assert residual < RADIUS/4
    print("Exact rational assertions passed. Lean verification pending.")


if __name__ == "__main__":
    main()
