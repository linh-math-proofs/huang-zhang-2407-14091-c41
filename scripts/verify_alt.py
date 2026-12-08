"""verify_alt.py — independent checks for PROOF.md (disproof of Conjecture 4.1 of arXiv:2407.14091).

PROOF.md shows (non-constructively, via two applications of the symmetric Lovász Local Lemma) that for m = 2000
there are families 𝒟 ⊂ C(X,m), 𝒢 ⊂ C(X,m-1) on a 2m-set X with

  (C1) every G∈𝒢 meets every D∈𝒟,           (C2) 𝒟 has no complementary pair,
  (D0) every (m-1)-set E ⊂ X has d_E(𝒟) >= t0 := ceil((m+4)/3),
  (D2) every (m-3)-set of X lies in a member of 𝒢,

and that then the composite family F(𝒟,𝒢) on [2m+3] is intersecting with every (m-1)-set of degree > m+3 =
C(n-d-1, k-d-1), (n,k,d) = (2m+3, m+1, m-1).  This script checks, with EXACT integer arithmetic:

  Part 1  the numerical hypotheses of both Local-Lemma applications for (m, Q, L) = (2000, 60000, 150);
  Part 2  the arithmetic side conditions used in the deduction (bound value, D1 from D0, type j=3);
  Part 3  Lemma A (intersection criterion) and Lemma B (degree formulas) by brute force on random small
          instances (m = 4, 5), and the Proposition "(C1),(C2),(D0'),(D2') => all d-degrees >= predicted
          minimum" in the form: brute-force minimum d-degree == minimum of the Lemma-B formulas;
  Part 4  an end-to-end brute-force sanity check of the whole mechanism on Östergård's (9,4,2) tie (m = 3).

Exit code 0 iff everything passes.
"""
import random
import sys
from collections import Counter
from itertools import combinations
from math import comb

try:
    from gmpy2 import mpz
except Exception:  # pragma: no cover
    mpz = int

M_PARAM, Q_PARAM, L_PARAM = 2000, 60000, 150


def part1(m, Q, L):
    # ---- Step 1: random 𝒢, each (m-1)-set independently with probability p = 1/Q ----
    NA = comb(m + 3, 2)          # (m-1)-sets containing a fixed (m-3)-set
    NB = comb(m + 1, 2)          # (m-1)-subsets of a fixed (m+1)-set
    per_var = comb(m - 1, 2) + comb(m + 1, 2)   # events using a fixed variable G
    D1 = max(NA, NB) * per_var   # each event shares a variable with at most D1 events (itself included)
    # P(A) = (1-1/Q)^NA <= 2^-jA   (checked exactly:  (Q-1)^NA * 2^jA <= Q^NA)
    jA = 47
    assert mpz(Q - 1) ** NA * (mpz(1) << jA) <= mpz(Q) ** NA, "P(A) bound fails"
    # Local Lemma needs e * P * (D+1) <= 1; we check the stronger 3 * P * (D1+1) <= 1  (e < 3; D <= D1-1)
    assert 3 * (D1 + 1) <= (1 << jA), "LLL condition for events A fails"
    # P(B) <= C(NB, L+1) * Q^-(L+1)  (union bound over (L+1)-subsets of the NB candidates)
    assert 3 * (D1 + 1) * comb(NB, L + 1) <= mpz(Q) ** (L + 1), "LLL condition for events B fails"
    # ---- Step 2: random colouring ----
    t0 = -(-(m + 4) // 3)
    Mp = m + 1 - 2 * L           # at least Mp non-forbidden supersets for every (m-1)-set E
    assert Mp >= 2 * t0
    tail = sum(comb(Mp, i) for i in range(t0))      # 2^Mp * P(Bin(Mp,1/2) <= t0-1)
    D2 = 2 * m * (m + 1)         # each event C_E shares a coin with at most D2 events (itself included)
    assert 3 * (D2 + 1) * tail <= (1 << Mp), "LLL condition for events C fails"
    print(f"Part 1 OK: m={m} p=1/{Q} L={L} t0={t0} NA={NA} NB={NB} D1={D1} Mp={Mp} D2={D2}")


def part1_alt(m, Q, L):
    """Alternative, more 'elementary' parameter set: uses only (1-1/Q)^Q <= 1/2, i.e. (1-1/Q)^NA <= 2^-floor(NA/Q)."""
    NA = comb(m + 3, 2)
    NB = comb(m + 1, 2)
    D1 = max(NA, NB) * (comb(m - 1, 2) + comb(m + 1, 2))
    jA = NA // Q
    assert mpz(Q - 1) ** Q * 2 <= mpz(Q) ** Q                      # (1-1/Q)^Q <= 1/2
    assert 3 * (D1 + 1) <= (1 << jA), "alt: LLL condition for events A fails"
    assert 3 * (D1 + 1) * comb(NB, L + 1) <= mpz(Q) ** (L + 1), "alt: LLL condition for events B fails"
    t0 = -(-(m + 4) // 3)
    Mp = m + 1 - 2 * L
    tail = sum(comb(Mp, i) for i in range(t0))
    D2 = 2 * m * (m + 1)
    assert 3 * (D2 + 1) * tail <= (1 << Mp), "alt: LLL condition for events C fails"
    print(f"Part 1 (alternative parameters) OK: m={m} p=1/{Q} L={L} floor(NA/Q)={jA} Mp={Mp}")


def part2(m):
    n, k, d = 2 * m + 3, m + 1, m - 1
    assert n == 2 * k + 1 and d < k
    B = comb(n - d - 1, k - d - 1)
    assert B == m + 3
    t0 = -(-(m + 4) // 3)
    assert 3 * t0 >= m + 4                     # type j=0:  3 d_E(𝒟) >= m+4 > B
    assert (m + 2) * t0 >= 2 * (m + 3)         # type j=1:  d_E(𝒟) >= (m+2) t0 / 2 >= m+3, plus 1 > B
    assert comb(m + 4, 2) > B                  # type j=3
    assert (m + 3) + 1 > B                     # type j=2:  top = m+3 = B, plus at least one G
    print(f"Part 2 OK: (n,k,d)=({n},{k},{d}) bound B={B} t0={t0}")


def build(m, D, G):
    N = 2 * m
    Y = [N, N + 1, N + 2]
    fam = set()
    for y in Y:
        for Dd in D:
            fam.add(frozenset(Dd) | {y})
    for a, b in combinations(Y, 2):
        for g in G:
            fam.add(frozenset(g) | {a, b})
    for R in combinations(range(N), m - 2):
        fam.add(frozenset(R) | set(Y))
    return fam


def brute(m, D, G, d):
    n, k = 2 * m + 3, m + 1
    fam = build(m, D, G)
    assert all(len(a) == k for a in fam)
    fl = list(fam)
    inter = all(a & b for i, a in enumerate(fl) for b in fl[i:])
    cnt = Counter()
    for a in fam:
        for s in combinations(sorted(a), d):
            cnt[s] += 1
    return fam, inter, cnt


def part3(m, seed, with_violation):
    rng = random.Random(seed)
    N = 2 * m
    X = list(range(N))
    Xs = frozenset(X)
    G = rng.sample(list(combinations(X, m - 1)), 3)
    forb = {Dd for g in G for Dd in combinations(sorted(Xs - set(g)), m)}
    D = []
    for Dd in combinations(X, m):
        if 0 not in Dd:
            continue
        cp = tuple(sorted(Xs - set(Dd)))
        ch = Dd if rng.random() < 0.5 else cp
        if ch in forb:
            ch = cp if ch == Dd else Dd
            if ch in forb:
                continue
        if rng.random() < 0.9:
            D.append(ch)
    c1 = all(set(g) & set(Dd) for g in G for Dd in D)
    c2 = not any(tuple(sorted(Xs - set(Dd))) in set(D) for Dd in D)
    assert c1 and c2
    if with_violation == "C1":      # add a D disjoint from G[0]  -> family must stop being intersecting
        D = D + [tuple(sorted(Xs - set(G[0])))[:m]]
        c1 = False
    if with_violation == "C2":      # add a complement
        D = D + [tuple(sorted(Xs - set(D[0])))]
        c2 = all(set(g) & set(Dd) for g in G for Dd in D) and False
    d = m - 1
    fam, inter, cnt = brute(m, D, G, d)
    c1_now = all(set(g) & set(Dd) for g in G for Dd in D)
    c2_now = not any(tuple(sorted(Xs - set(Dd))) in set(D) for Dd in D)
    assert inter == (c1_now and c2_now), "Lemma A violated"
    # Lemma B
    Ds = [frozenset(x) for x in set(D)]
    Gs = [frozenset(x) for x in G]
    n = N + 3
    for S in combinations(range(n), d):
        j = sum(1 for x in S if x >= N)
        E = frozenset(x for x in S if x < N)
        dD = sum(1 for x in Ds if E <= x)
        dG = sum(1 for x in Gs if E <= x)
        e = len(E)
        top = comb(N - e, m - 2 - e) if m - 2 - e >= 0 else 0
        pred = {0: 3 * dD + 3 * dG + top, 1: dD + 2 * dG + top, 2: dG + top, 3: top}[j]
        assert pred == cnt.get(S, 0), ("Lemma B violated", S, pred, cnt.get(S, 0))
    return inter


def part4():
    # Östergård's (9,4,2) family: m = 3, 𝒟 = 2-(6,3,2) design, 𝒢 = ∅; all pair degrees = 6 = bound.
    D = [(0, 1, 2), (0, 1, 3), (0, 2, 5), (0, 3, 4), (0, 4, 5), (1, 2, 4), (1, 3, 5), (1, 4, 5), (2, 3, 4), (2, 3, 5)]
    for a, b in combinations(range(6), 2):
        assert sum(1 for t in D if a in t and b in t) == 2
    fam, inter, cnt = brute(3, D, [], 2)
    assert inter and len(fam) == 36
    assert len(cnt) == comb(9, 2) and set(cnt.values()) == {6} and comb(9 - 2 - 1, 4 - 2 - 1) == 6
    print("Part 4 OK: m=3 composite = intersecting 2-(9,4,6) design, delta_2 = 6 = bound (tie, as predicted)")


def main():
    part1(M_PARAM, Q_PARAM, L_PARAM)
    part1_alt(2000, 40000, 200)
    part2(M_PARAM)
    n_ok = 0
    for m in (4, 5):
        for seed in range(3):
            assert part3(m, seed, None) is True
            assert part3(m, seed, "C1") is False
            assert part3(m, seed, "C2") is False
            n_ok += 3
    print(f"Part 3 OK: Lemma A and Lemma B verified by brute force on {n_ok} random instances (m = 4, 5)")
    part4()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
