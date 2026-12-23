"""Exact interval checks for contact quotients, omitted times and local secants."""

from fractions import Fraction as F
from functools import reduce
from itertools import permutations
from operator import mul

from contraction_certificate import CENTER, RADIUS, SCALE
from replay_phase_cover import CENTER as PHASE_CENTER, RADIUS as PHASE_RADIUS


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(lo if hi is None else hi)
        assert self.lo <= self.hi

    @staticmethod
    def make(value):
        return value if isinstance(value, Interval) else Interval(value)

    def __add__(self, other):
        other = self.make(other)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -self.make(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = self.make(other)
        products = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo*self.hi > 0
        return Interval(1/self.hi, 1/self.lo)

    def __truediv__(self, other):
        return self*self.make(other).reciprocal()

    def display(self):
        return float(self.lo), float(self.hi)


def add(left, right):
    return [a+b for a,b in zip(left+[0]*max(0,len(right)-len(left)),
                              right+[0]*max(0,len(left)-len(right)))]


def scale(coefficients, factor):
    return [factor*c for c in coefficients]


def multiply(left, right):
    result = [0]*(len(left)+len(right)-1)
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            result[i+j] += a*b
    return result


def quotient(coefficients, root):
    result = [coefficients[-1]]
    for a in reversed(coefficients[1:-1]):
        result.append(a+root*result[-1])
    return result[::-1]


def residual(phases, m, roots, reciprocal):
    den, u, v = [1,0,1], [-1,0,1] if reciprocal else [1,0,-1], [0,2]
    powers = [[1]]
    for _ in range(5):
        powers.append(multiply(powers[-1], den))
    cos, sin = [1], [0]
    result = scale(powers[5], m)
    for k, (c,s) in enumerate(phases, 1):
        cos, sin = add(multiply(u,cos),scale(multiply(v,sin),-1)), add(multiply(v,cos),multiply(u,sin))
        mode = add(scale(sin,c),scale(cos,s))
        result = add(result, scale(multiply(mode, powers[5-k]), 1 if reciprocal else -1))
    for root in roots:
        result = quotient(quotient(result, root), root)
    return result


def determinant(matrix):
    n = len(matrix)
    result = 0
    for permutation in permutations(range(n)):
        inversions = sum(permutation[i] > permutation[j] for i in range(n) for j in range(i+1,n))
        result += (-1)**inversions * reduce(mul, (row[j] for row,j in zip(matrix,permutation)), 1)
    return result


def check_gram(gram, label):
    bounds = [determinant([row[:n] for row in gram[:n]]) for n in range(1,len(gram)+1)]
    print(label, "leading principal minors", [x.display() for x in bounds])
    assert all(x.lo > 0 for x in bounds)


def secant_intervals(q):
    z1,z2,w3,z4,z5,_ = q[8:]
    candidate = [q[1]/(1+q[0]), -q[2]/(1+q[3]),
                 q[5]/(1+q[4]), q[7]/(1+q[6])]
    local = [Interval(c-PHASE_RADIUS,c+PHASE_RADIUS) for c in PHASE_CENTER]
    assert all(x.lo < p.lo <= p.hi < x.hi for p,x in zip(candidate,local))
    rows = []
    for z, sign, reciprocal in zip((z1,z2,w3,z4,z5),(1,1,-1,1,-1),(False,False,True,False,False)):
        den = 1+z*z
        u,v = ((z*z-1 if reciprocal else 1-z*z)/den, 2*z/den)
        cos,sin = u,v
        row = []
        for k,(x,p) in enumerate(zip(local,candidate),2):
            cos,sin = u*cos-v*sin, v*cos+u*sin
            a,b = (cos,-sin) if k == 3 else (sin,cos)
            # Each omitted positive factor depends only on the column.
            row.append(sign*(b*(1-x*p)-a*(x+p)))
        rows.append(row)
    return rows


def main():
    q = [Interval(c-r*RADIUS,c+r*RADIUS) for c,r in zip(CENTER,SCALE)]
    phases = [(1,0)] + list(zip(q[:8:2], q[1:8:2]))
    z1,z2,w3,z4,z5,m = q[8:]
    assert m.hi < F("2.343517")
    a,b,c,d,e = residual(phases,m,(z1,z2,z4),False)
    g = F(-3,2)
    check_gram([[a,b/2,g],[b/2,c-2*g,d/2],[g,d/2,e]], "quartic")
    a,b,c,d,e,f,h = residual(phases,m,(w3,z5.reciprocal()),True)
    g02,g03,g13 = F(-21,2),F(17,4),F(-3)
    check_gram([[a,b/2,g02,g03],[b/2,c-2*g02,d/2-g03,g13],
                [g02,d/2-g03,e-2*g13,f/2],[g03,g13,f/2,h]], "sextic")
    for x in (sum(q[1:8:2]),q[1]-q[3]+q[5]-q[7]):
        assert max(abs(x.lo),abs(x.hi)) < m.lo
        print("omitted value", x.display())

    rows = secant_intervals(q)
    cofactors = [(-1)**i*determinant(rows[:i]+rows[i+1:]) for i in range(5)]
    print("alternating secant cofactors", [x.display() for x in cofactors])
    assert all(x.lo > 0 for x in cofactors) or all(x.hi < 0 for x in cofactors)
    print("Exact rational interval assertions passed. Lean verification pending.")


if __name__ == "__main__":
    main()
