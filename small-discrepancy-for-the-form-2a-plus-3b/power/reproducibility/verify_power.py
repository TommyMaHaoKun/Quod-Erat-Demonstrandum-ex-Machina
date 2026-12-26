"""Rational inequalities in A power saving for binary linear forms.

Run with Python 3.9 or newer. Every comparison uses fractions.
"""

from fractions import Fraction as F

checks = []


def check(name, left, right):
    left, right = F(left), F(right)
    if not left < right:
        raise AssertionError((name, left, right))
    checks.append((name, left, right))


half = F("0.5")
delta = F(".00202")
nu, gamma, d = F(".019"), F(".037"), F(".117")
a, b, A, B = map(F, (".0105", ".0045", ".011", ".005"))
s, t = F(".00425"), F(".0022")
F1, K1, Hf, Hk, Kw = map(F, (".0031", ".0041", ".0051", ".0061", ".0064"))
mark, notch = F(".127"), F(".83")
C0, C1 = F("1.2"), F("1.96")
Cgain = F(".2025")
R1 = F(".0053")
Umax, Uone = F(".4885"), F(".468")
r = 1 / (1 - nu / 2)
target = F(".499")
analytic = F(".49895")
noise = F("-.0011")

# Fourier bounds
check("low frequencies", 2 * delta, s)
check("high frequencies", delta, t)
check("f and its packet weights", 3 * delta / 2, F1)
check("k and both low bounds", 2 * delta, K1)
check("f tail", 5 * delta / 2, Hf)
check("k tail", 3 * delta, Hk)
check("weighted k near zero", K1 + t, Kw)
check("weighted k at infinity", Hk, Kw)
check("mean of a single packet", K1 + 2 * delta, ".0085")
check("two separated packets", K1 + F1 + 2 * delta, ".0115")
check("four packets", 4 * K1 + 2 * delta, ".021")
check("marked interval count", (d + a / 2 + F1) / (1 - b), mark)
check("marked interval attenuation", (1 + notch) * (1 + a) - 2 + a / 2, -d)
check("positive spatial tail", mark + notch, C1 - 1)
check("norm of C", Cgain, notch - mark - half)
check("cost of left cutoff", C0 - 1 - Cgain, 0)
check("multiplier differentiations", C1 * (1 + a) - 1, ".99")
check("R integral below low threshold", K1 - s / 2, R1)
check("R integral above low threshold", F1 + s / 2, R1)
check("discarded low band", K1 - a / 2, noise)
check("discarded high band", Hf - 3 * b / 2, noise)
check("overlap at lower cutoff", a, A)
check("overlap at upper cutoff", b, B)

# Bounds relating the three corrections
check("U and its first derivative", -gamma + nu / 2 + max(A, B) / 2, "-.021")
check("T and its first derivative", gamma + (nu - d + R1) / 2 + b, "-.0045")
check("T Fourier L1", gamma + R1, ".0424")
check("T squared Fourier L2", 1 - d + 2 * gamma + R1, ".9624")
check("support of U at scale M", 1 - r * (1 - B), -s)
check("maximum amplitude of U", r * (1 + half - gamma + A) - 1, Umax)
check("Fourier integral of U", r * (half - gamma), Uone)
check("independent future rates", "1.009", 2 / (C1 * (1 + a)))
check("small shift from C", 1 - 2 / C1, -s)
check("reference with C", (half - Cgain) / C0, ".248")
check("reference with U", (half - gamma + nu / 2 + A) / (2 - nu), ".248")
check("reference with U, mean", 1 - gamma + A / 2 - 1 + nu + A, 0)
check("symbol decay", A / 2, gamma)

# Linear terms
check("spatial cutoff errors", Uone + K1 - half, noise)
check("F against U", F1 + (half - gamma) * (1 + a) / (1 - B) - half, noise)
check("unmatched principal mean", R1 - 1 + nu + a, noise)
check("variance with T", 2 * gamma + nu - d + a + R1, 2 * noise)
check("variance with KT", 2 * gamma + nu - d + K1 + a / 2 + F(".0115"), 2 * noise)
check("mean with KT", -1 + nu + a / 2 + F(".0115"), noise)
check("KC", -Cgain + K1 + s / 2, noise)
check("variance with KU", -1 + 2 * Umax + 2 * K1, 2 * noise)
check("mean with KU", -1 + Umax + K1, noise)

# Quadratic terms
W1, Wtail, Wweight, W2 = map(F, (".0466", ".0485", ".051", ".971"))
check("T products, L1", gamma + R1 + K1, W1)
check("T products, L2 squared", 1 - d + 2 * gamma + R1 + 2 * K1, W2)
check("T products, tail", gamma + R1 + Hk, Wtail)
check("T products, weighted integral", max(gamma + R1 + K1 + b, Wtail), Wweight)
check("group II low with M > L^1.009", 1 + F("1.009") * (b - 1), -s)
check("groups I and II, separation", b + 2 * (gamma + a / 2) + F(".021"), ".12")
check("groups I and II, tails", Wtail + W1, ".12")
check("groups I and II, smaller side in II", b + W1 + K1, ".12")
check("groups I and II, very small side", b + W1 - F(1, 4), ".12")
check("group III weighted maximum", Umax + Kw, ".495")
check("group III versus f", F(".495") + F1, ".4985")
check("group III low bound", Uone + K1, ".4722")
wide = F("1.03")
check("wide band separation", 1 + s, wide * (1 - b))
check("wide, inner part", F(".4722") + 1 - wide + wide * Wweight, ".497")
check("wide, outer part", F(".4722") + 1 - wide + s + wide * Wtail, ".497")
V = -1 + 2 * Umax + 2 * Kw
check("variance with group III", V, "-.0101")
check("narrow, L <= M", V + W2, ".997")
check("narrow, L >= M", V + wide - 1 + wide * (W2 - F(".997")), 0)
check("shared label mean", -1 + Umax + F(".0085") + r * Wweight, 0)
check("double group III variance", V + 2 * Umax + 2 * K1, ".997")
check("double group III mean", 2 * Umax + Kw + K1 - 1, 0)
check("cutoff errors on smaller side", max(W1 + b, F(".495")), ".4985")

# Final selection
check("positivity after rescaling", delta, F(".0045"))
check("linear summation", half + noise, analytic)
check("quadratic summation", F(".997") / 2, analytic)
check("reference summation", 2 * F(".248"), analytic)
check("analytic error", analytic, target)
check("slab width", analytic, 1 - delta)
check("bounded differences", 1 - delta, 2 * target)

if __name__ == "__main__":
    for name, left, right in checks:
        print(f"{name:44} {float(left): .10f} < {float(right): .10f}")
    print(f"All {len(checks)} strict rational inequalities hold.")
    print(f"Integer pair-count exponent: {target / 2} = 1/4 - {F(1, 4) - target / 2}.")
