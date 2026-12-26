"""Recompute the paper's scalar and final bounds using Python integers.

Run with Python 3.10+. The structural and endpoint certificates are checked
separately by Lean. A score unit below is 1/(100000*t*t) unless noted.
"""
from fractions import Fraction
from itertools import combinations_with_replacement as combinations

SCALE = 100000
LEVELS = [(6, 20452), (10, 15750), (14, 6924), (16, 6400), (18, 25038)]
# lambda times SCALE, class bound, endpoint cutoff, cap, cycle coefficients
SMALL = {
    6: (40500, 8, 4, 1647923, [18270, 18750]),
    8: (37500, 10, 6, 5639000, [5060, 32940, 20000]),
    10: (35000, 13, 6, 11560000, [0, 15290, 23080, 15390]),
    12: (30000, 15, 6, 18903520, [12460, 0, 15840, 21310, 2230]),
    14: (30000, 18, 7, 27503480, [0, 28140, 9370, 15570, 19620, 750]),
    16: (29000, 25, 8, 37004480, [11370, 0, 24660, 12550, 12000, 9000, 3000]),
    18: (29000, 28, 9, 48296000, [0, 4110, 28640, 9010, 12350, 10710, 9130, 0]),
}
PRICES = {
    6: [0, 202500, 130555, 113888, 91666, 45000],
    8: [0, 187500, 137400, 116000, 98000, 80000, 59000, 0],
    10: [0, 175000, 142900, 126400, 113400, 94900, 72000, 45000, 25000, 0],
    12: [0, 150000, 145700, 128100, 114200, 101700, 90300, 79600, 53700, 33600, 0, 0],
    14: [0, 150000, 149000, 132000, 120700, 109500, 99300, 90000, 81000,
         58000, 40000, 27000, 0, 0],
}


def price(t, k):
    if t in PRICES:
        return PRICES[t][k] * t*t
    if 4*k > 3*t:
        return 0
    return min(145000*t, 152500*t - 125000*k, 240000*t - 300000*k) * t


def blocks(t, q):
    # Diagonals x <= y <= z and absolute skew s determine the two
    # cyclic directions up to reversal. The last entries are min/max forward.
    for x, y, z in combinations(range(q+1), 3):
        if x+y+z != q:
            continue
        for s in range((t-q) % 2, t-q+2*x+1, 2):
            cost = SCALE*(3*(x*x+y*y+z*z)-q*q) + 150000*s*s
            yield cost, z, s, (t-q+2*x+s)//2, (t-q+2*z+s)//2


def local_cost(t, k, q, a, b, limit, coeffs):
    loss = a[0]+b[0]+25000*(k-2*q)**2+200000*(k-max(a[1], b[1]))
    peak = max(a[2], b[2])
    if t == 6 and k in (2, 3) and max(a[4], b[4]) <= 7-k:
        loss += 199000*t*t - price(t, k)
    if t == 8 and 2 <= k <= 4 and k+peak <= 6:
        loss += 182000*t*t - price(t, k)
    if t == 10 and k <= 4 and k+peak < 9 and max(a[4]+b[1], b[4]+a[1]) < 9:
        loss += 10000*t*t
    if t == 12 and k <= 5:
        loss += 6470*t*t + (6470*t*t*58//15 if k+peak <= 5 else 0)
    for j, alpha in enumerate(coeffs, 1):
        if j < k:
            continue
        active = [u for u in (a, b) if u[2] >= t-k-j]
        if not active:
            loss += 2*alpha*t*t
        elif len(active) == 1:
            loss += alpha*min(t*t, limit*active[0][3])
        if t == 6:
            beta = (4730, 3448)[j-1]
            loss += beta*t*t + (0 if active else beta*t*t*29//8)
    return loss


def upper(t, lam, limit, cap, alpha):
    extra = {6: 8178, 12: 6470}.get(t, 0)
    layer = alpha + (5000 if t == 10 else 0)
    value = (Fraction(5, t) + Fraction(5*lam + limit*layer, 6*t*SCALE)
             + Fraction((6*t+1)*(cap+extra*t*t), 12*t**3*SCALE))
    assert value < Fraction(5, 4), (t, value)
    print(f"t = {t:2d}    upper bound = {value} < 5/4")
    return value


def required_cap(scores, threshold):
    tri = max(scores[i]+scores[j]+scores[k]
              for i, j, k in combinations(range(len(scores)), 3)
              if i+j+k >= threshold)
    return max(max(scores), (tri+1)//2)


def small(t):
    lam, limit, cutoff, cap, coeffs = SMALL[t]
    options = [list(blocks(t, q)) for q in range(cutoff)]
    scores = [0]
    for k in range(1, t):
        loss = 0
        if k < cutoff:
            loss = min(local_cost(t, k, q, a, b, limit, coeffs)
                       for q in range(k//2+1) for a in options[q] for b in options[k-q])
        gain = ((375000+lam)*t-200000)*(t-k)+75000*(t-k)**2
        scores.append(max(0, gain-price(t, k)-loss))
    assert required_cap(scores, 2*t+2) <= cap
    return upper(t, lam, limit, cap, sum(coeffs))


def credit(t, k, s, r, j, grid):
    if j < k:
        return 0
    count = int(k+j+s >= t) + int(k+j+r >= t)
    if count != 1:
        return (2-count)*t*t
    if grid:
        return min(1600, 30*(80-2*k-j))
    return min(t*t, (1+3*t//2)*((2*t-2*k-j+1)//2))


def scalar(t, grid=False):
    levels = [(h*t//40, a) for h, a in LEVELS]
    if t == 20:
        levels = list(enumerate([9391, 8161, 7201, 5790, 40942, 992], 4))
    scores = []
    for k in range(t):
        j0 = k + int(grid)
        gain = (404000*t-(0 if grid else 200000))*(t-k)+75000*(t-k)**2
        loss = 0
        if 2*k < t:
            loss = min(150000*(s*s+r*r)+sum(a*credit(t, j0, s, r, j, grid)
                       for j, a in levels) for s, r in combinations(range(t+1), 2))
        scores.append(max(0, gain-price(t, j0)-loss) if grid or k else 0)
    if grid:
        rounded = [(p+1599)//1600 for p in scores]
        assert required_cap(rounded, 77) <= 184876
        print("Grid scores:", rounded)
        return
    cap = required_cap(scores, 2*t+2)
    upper(t, 29000, 1+3*t//2, cap, sum(a for _, a in levels))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the arithmetic checks.")
    for t, bound in zip(SMALL, [12492, 12347, 12442, 12438, 12424, 12469, 12352], strict=True):
        assert small(t) < Fraction(bound, 10000)
    for t in range(20, 42, 2):
        scalar(t)
    scalar(40, grid=True)
    total = sum(a for _, a in LEVELS)
    slope = 12*125000-184876*6-3*total
    constant = 12*500000+184876+2*(145000+total)
    assert slope > 0 and 42*slope > constant
    print(f"Uniform margin after scaling: {slope}*t - {constant} > 0 for t >= 42")
