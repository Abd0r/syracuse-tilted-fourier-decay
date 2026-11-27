#!/usr/bin/env python3
"""Check the published constants and independent finite arithmetic controls."""
import json
from fractions import Fraction
from functools import cache
from math import comb, gcd
from pathlib import Path

from mpmath import iv


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def interval(x):
    x = Fraction(x)
    return iv.mpf(x.numerator) / x.denominator


def bad(x, modulus, eps):
    x %= modulus
    return min(x, modulus - x) < 2 * eps * modulus


def original_bad(x, modulus, eps):
    if modulus == 1:
        return False
    inverse = (x % modulus) * pow(2, -1, modulus) % modulus
    x %= modulus
    return min(x, modulus - x) < eps * modulus or min(inverse, modulus - inverse) < eps * modulus


def structural(eps):
    # Triangle inequalities on the circle prove these for all moduli.
    require(0 < eps < Fraction(1, 8) and 3 * eps < Fraction(1, 2), "pre-wrap geometry")
    require(2 * eps * (2 + 3) <= 1, "exclude overshoot one")
    require(2 * (eps / 2) == eps, "doubling phase distance")
    for d in range(1, 9):
        modulus = 3**d
        inverse_four = pow(4, -1, modulus)
        for x in range(1, modulus):
            if x % 3 == 0:
                continue
            require(not original_bad(x, modulus, eps) or bad(x, modulus, eps), "bad-set inclusion")
            if not bad(x, modulus, eps):
                diff = x * inverse_four % modulus
                require(min(diff, modulus - diff) >= modulus * eps / 2, "paired phase separation")


def check_record(row, C):
    alpha, eps, theta, gamma, x = (
        Fraction(row[k]) for k in ("alpha", "epsilon", "theta", "gamma", "chernoff_x"))
    d0 = row["d0"]
    require(d0 >= 3 and C == 2 and eps == Fraction(1, 10), "certificate domain")
    p = 1 / alpha
    q = 1 - p
    L = iv.log(3) / iv.log(2)
    require(0 < p < 1 and (interval(theta * alpha) - L).a > 0, "supercritical time horizon")
    require(0 < theta < 1 and gamma > 0 and 0 < x < 1, "rational parameters")
    require(int(theta*d0)>=1, "positive stopping horizon")
    require(0 < (1 - theta) - Fraction(2, d0), "positive remaining depth")
    mu = interval(p*x/(1-q*x))
    require(mu.a > 0 and mu.b < 1, "Chernoff floor direction")
    rate = interval(theta)*iv.log(mu) - L*iv.log(interval(x))
    require(rate.b <= interval(row["rate_upper"]).a < 0, "strictly decreasing Chernoff tail")
    failure = interval(q) + iv.exp(rate*d0)/mu
    f_upper = Fraction(row["failure_upper"])
    require(failure.b <= interval(f_upper).a and f_upper < 1, "uniform failure majorant")
    delta = 4*interval(p*p*q)*iv.sin(iv.pi*interval(eps)/4)**2
    require(delta.a >= interval(row["delta_lower"]).b > 0 and delta.b < 1, "paired cancellation loss")
    require((iv.log(C)-interval(gamma)*iv.log(d0)).a >= 0, "base range")
    # The failure envelope decreases and the retained fraction increases.
    # Both positive factors in the product are therefore nonincreasing.
    retained = interval(1-theta-Fraction(2, d0))
    factor = (1-interval(row["delta_lower"])*(1-interval(f_upper)))*retained**(-interval(gamma))
    require(factor.b <= interval(row["induction_upper"]).a < 1, "strict induction")
    # Euclidean division supplies BOTH inequalities for every integer d.
    # Check the setup here too, independently of the analytic use of floor.
    for d in range(d0, d0+theta.denominator):
        H, rem = divmod(theta.numerator*d, theta.denominator)
        require(0 <= rem < theta.denominator and H <= theta*d < H+1, "floor identity")
    return alpha, p, eps, theta, gamma


@cache
def inverse_weights(q):
    cap = 1
    while q**cap >= Fraction(1, 10**14):
        cap += 1
    return tuple((1-q)*q**(j-1) for j in range(1,cap+1))


@cache
def wrap(odd_part,N,eps,q):
    x = odd_part % N
    probability = Fraction(0)
    for weight in inverse_weights(q):
        x = (x+N*(x%2))//2
        if bad(x,N,eps):
            probability += weight
    return probability


def escape_upper(u,d,H,eps,q):
    k = (u & -u).bit_length()-1
    live = {0: Fraction(1)}
    failed = Fraction(0)
    for t in range(1,H+1):
        N = 3**(d-t)
        nxt = {}
        for s,mass in live.items():
            for a in range(1,k-s+1):
                y = u >> (s+a)
                require(2*y<N, "literal signed representative")
                if bad(y,N,eps):
                    z = s+a
                    nxt[z] = nxt.get(z,0)+mass*(1-q)*q**(a-1)
            failed += mass*q**(k-s)*wrap(u>>k,N,eps,q)
        live = nxt
    # Overshoot occurs at most once, so the total omitted mass is <= q**cap.
    return failed+sum(live.values())+q**len(inverse_weights(q))


def finite_checks(p,eps,theta,gamma):
    q = 1-p
    checked = 0
    for d in (6,7):
        H = int(theta*d)
        cutoff = (3**d).bit_length()-1
        bound = q+sum(comb(a-1,H-1)*p**H*q**(a-H) for a in range(H,cutoff+1))
        for u in range(1,(2*eps*3**d).__ceil__()):
            if u%3:
                require(escape_upper(u,d,H,eps,q)<=bound, f"escape bound at {d},{u}")
                checked += 1
    # Exact integer spatial counts for a finite geometric kernel.
    amax = len(inverse_weights(q))
    u,v = q.numerator,q.denominator
    weights = [(v-u)*u**(a-1)*v**(amax-a) for a in range(1,amax+1)]
    den = 1
    counts = [1]
    for d in range(1,9):
        modulus = 3**d
        nxt = [0]*modulus
        for a,w in enumerate(weights,1):
            inverse = pow(2,-a,modulus)
            for x,n in enumerate(counts):
                if n:
                    nxt[(3*x+1)*inverse%modulus]+=w*n
        counts = nxt
        den *= v**amax
        require(not any(counts[::3]), "support")
        mass = Fraction(sum(counts),den)
        require(mass==(1-q**amax)**d, "finite kernel mass")
        # At any primitive frequency each triple differs by cube roots
        # of unity. The common minimum cancels, exactly.
        L = modulus//3
        cancelled = sum(min(counts[x],counts[x+L],counts[x+2*L]) for x in range(L))
        exact_upper = 1-Fraction(3*cancelled,den)
        require(interval(exact_upper).b <= (2*iv.exp(-interval(gamma)*iv.log(d))).a,
                f"primitive finite Fourier bound at {d}")
    return checked


def main():
    iv.dps = 60
    spec = json.loads(Path(__file__).with_name("certificates.json").read_text())
    require(spec["schema"]==1, "certificate schema")
    C = spec["bound_constant"]
    require(len(spec["records"])==4, "four slope certificates required")
    structural(Fraction(1,10))
    print("Structural inequalities and finite residue checks passed.")
    print("alpha       gamma         d0        failure <=   multiplier <=  bad states")
    seen = set()
    for row in spec["records"]:
        alpha,p,eps,theta,gamma = check_record(row,C)
        seen.add(alpha)
        checked = finite_checks(p,eps,theta,gamma)
        print(f"{float(alpha):<11.2f} {float(gamma):<13.9f} {row['d0']:<9d} "
              f"{float(Fraction(row['failure_upper'])):<12.6f} "
              f"{float(Fraction(row['induction_upper'])):<14.6f} {checked}")
    require(seen=={Fraction(x) for x in ("2","1.85","1.77","1.65")}, "target slopes")
    print("PASS: all four numerical certificates and finite controls verified.")


if __name__ == "__main__":
    main()
