"""Evaluate the Lean definitions `axisSum` and `allSum` literally and compare with brute force."""
import random


def axis_squares(n, S):
    return sum(1 for i in range(n) for j in range(n) for k in range(1, n)
               if (i, j) in S and (i, j + k) in S and (i + k, j + k) in S and (i + k, j) in S)


def all_squares(n, S):
    return sum(1 for p1 in range(n) for p2 in range(n) for v1 in range(n) for v2 in range(1, n)
               if (p1, p2) in S and (p1 + v1, p2 + v2) in S
               and (p1 + v1 + v2, p2 + v2 - v1) in S and (p1 + v2, p2 - v1) in S)


def axis_sum(B, S):
    N = B ** 4
    D = [[x for x in range(N) if (x // B ** t) % B == 0] for t in range(4)]
    cell = lambda r, c: (r % N, c % N) in S
    return sum(1 for x1 in D[0] for x2 in D[1] for x3 in D[2] for x4 in D[3]
               if cell(-x3 - x4, -x2 - x3) and cell(-x3 - x4, x1 + x4)
               and cell(x1 + x2, x1 + x4) and cell(x1 + x2, -x2 - x3))


def all_sum(n, S):
    R = range(n)
    return sum(1 for a in R for b in R for c in R for d in R
               if (a + d - b, a) in S and a < b and (a + c - b, b) in S
               and (c, b + d - c) in S and d <= c and (d, a + d - c) in S)


def random_matrix(rng, n, p):
    return {(i, j) for i in range(n) for j in range(n) if rng.random() < p}


if __name__ == '__main__':
    rng = random.Random(1)
    for _ in range(60):
        n = rng.randint(0, 8)
        S = random_matrix(rng, n, rng.choice([0.3, 0.6, 1.0]))
        assert axis_sum(2, S) == len(S) + 2 * axis_squares(n, S), (n, S)
        assert all_sum(n, S) == all_squares(n, S), (n, S)
    print('60 random matrices of side at most 8 agree (B = 2)')
    n = 30
    S = random_matrix(rng, n, 0.7)
    assert axis_sum(3, S) == len(S) + 2 * axis_squares(n, S)
    print('one 30 x 30 matrix agrees (B = 3)')
