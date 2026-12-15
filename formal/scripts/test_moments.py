"""Compare exposure formulas with exact enumeration of small assignment spaces."""
from fractions import Fraction as F
from itertools import product
from math import prod
import unittest


def rising(x, n):
    return prod((x + j for j in range(n)), start=F(1))


def dirichlet_mass(assignment, alpha, arms):
    """Integrated categorical mass; assignments are labeled, so no multinomial factor."""
    return prod((rising(alpha, assignment.count(a)) for a in range(arms)), start=F(1)) / \
        rising(arms * alpha, len(assignment))


def library_mass(assignment, weights, vectors):
    return sum((weight * prod((vector[a] for a in assignment), start=F(1))
                for weight, vector in zip(weights, vectors)), start=F(0))


def conditional_share(law, focal, arm, exposure):
    denominator = sum((weight for assignment, weight in law if assignment[focal] == arm), F(0))
    numerator = sum((weight * F(assignment.count(exposure), len(assignment))
                     for assignment, weight in law if assignment[focal] == arm), F(0))
    return numerator / denominator


def arm_total_ratio(law, arm, beta, delta):
    """Ratio of expected cluster totals, not the expectation of a finite-sample ratio."""
    numerator = denominator = F(0)
    for assignment, weight in law:
        count = assignment.count(arm)
        shares = [F(assignment.count(a), len(assignment)) for a in range(1, len(beta))]
        outcome = beta[arm] + sum((slope * share for slope, share in
                                  zip(delta[arm], shares)), F(0))
        numerator += weight * count * outcome
        denominator += weight * count
    return numerator / denominator


class MomentEnumerationTests(unittest.TestCase):
    def test_balanced_dirichlet_exposures_and_limit_bias(self):
        arms = 3
        beta = [F(1, 10), F(3, 5), F(7, 10)]
        delta = [[F(1, 5), F(-1, 10)], [F(2, 5), F(3, 5)], [F(-3, 10), F(1, 2)]]
        for n in (1, 2, 4):
            for alpha in (F(1, 10), F(1), F(5)):
                with self.subTest(n=n, alpha=alpha):
                    law = [(a, dirichlet_mass(a, alpha, arms))
                           for a in product(range(arms), repeat=n)]
                    self.assertEqual(sum((w for _, w in law), F(0)), 1)
                    self.assertTrue(all(w > 0 for _, w in law))
                    for focal in range(n):
                        for arm, exposure in product(range(arms), repeat=2):
                            expected = F(arm == exposure, n) + F(n - 1, n) * \
                                (alpha + (arm == exposure)) / (arms * alpha + 1)
                            self.assertEqual(conditional_share(law, focal, arm, exposure), expected)
                    rho = 1 / (arms * alpha + 1)
                    for arm in (1, 2):
                        limit = arm_total_ratio(law, arm, beta, delta) - \
                            arm_total_ratio(law, 0, beta, delta)
                        gate = beta[arm] + delta[arm][arm - 1] - beta[0]
                        expected_bias = F(n - 1, n) * (1 - rho) * \
                            (sum((delta[arm][l] - delta[0][l] for l in range(2)), F(0)) / arms -
                             delta[arm][arm - 1])
                        self.assertEqual(limit - gate, expected_bias)

    def test_nonuniform_library_with_boundary_vectors(self):
        weights = [F(1, 5), F(3, 10), F(1, 2)]
        vectors = [[F(1), F(0), F(0)], [F(1, 4), F(1, 2), F(1, 4)], [F(1, 3)] * 3]
        for n in (1, 2, 4):
            with self.subTest(n=n):
                law = [(a, library_mass(a, weights, vectors))
                       for a in product(range(3), repeat=n)]
                self.assertEqual(sum((w for _, w in law), F(0)), 1)
                self.assertTrue(all(w >= 0 for _, w in law))
                for focal in range(n):
                    for arm, exposure in product(range(3), repeat=2):
                        marginal = sum((w * v[arm] for w, v in zip(weights, vectors)), F(0))
                        joint = sum((w * v[arm] * v[exposure]
                                     for w, v in zip(weights, vectors)), F(0))
                        expected = F(arm == exposure, n) + F(n - 1, n) * joint / marginal
                        self.assertEqual(conditional_share(law, focal, arm, exposure), expected)


if __name__ == "__main__":
    unittest.main()
