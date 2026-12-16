"""Emit direct Lean proofs. Python supplies only candidate identities."""

from pathlib import Path
from fractions import Fraction as F
import json
from itertools import permutations

here = Path(__file__).resolve().parent
output = here.parent / "UI3"
grams = json.loads((here / "triple-grams.json").read_text())
header = """
@[expose] public section
open Matrix Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
"""


def ldl(g, data):
    n = next(i for i in range(10) if i * (i + 1) == 2 * len(data))

    def entry(i, j):
        a, b = max(i, j), min(i, j)
        return F(data[a * (a + 1) // 2 + b])

    m = [[entry(i, j) for j in range(n)] for i in range(n)]
    x = [f"x{i}" for i in range(n)]
    q = " +\n    ".join(
        f"({m[i][j]}) * form M {a} {b}"
        for i, a in enumerate(x)
        for j, b in enumerate(x)
        if m[i][j]
    )
    proof = ""
    steps = []
    for i in range(n):
        r = m[0]
        a = " + ".join(
            ([x[i]])
            + [f"({v / r[0]} : ℝ) • {x[i + j]}" for j, v in enumerate(r) if j and v]
        )
        t = f"(weighted h ({a}) (r := {r[0]}) (by norm_num))"
        proof = f"(combine {proof}\n      {t})" if proof else t
        steps.insert(
            0,
            f"  have e{i} : M * x{i} = 0 := by\n    simpa only [Matrix.mul_add, mul_smul_comm, "
            + ", ".join([f"e{j}" for j in range(i + 1, n)] + ["smul_zero", "add_zero"])
            + f"] using h{i}",
        )
        m = [[row[j] - row[0] * r[j] / r[0] for j in range(1, len(r))] for row in m[1:]]
    pat = "h0"
    for j in range(1, n):
        pat = f"⟨{pat},h{j}⟩"
    return f"""def gram{g} (M {" ".join(x)} : Mat d K) : ℝ :=
    {q}

lemma gram{g}_strict {{M : Mat d K}} (h : 0 ≤ M) ({" ".join(x)} : Mat d K) :
    Strict M (gram{g} M {" ".join(x)}) ({" ∧ ".join("M * " + v + " = 0" for v in x)}) := by
  have hs := {proof}
  refine Strict.transfer hs ?_ ?_
  · simp only [gram{g}, form, conjTranspose_add, conjTranspose_smul, star_trivial,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, tr_add, tr_smul]
    ring
  intro hh
  obtain {pat} := hh
{chr(10).join(steps)}
  exact {"⟨" + ",".join("e" + str(i) for i in range(n)) + "⟩" if n > 1 else "e0"}
"""


for g, data in enumerate(grams):
    result = ldl(g, data)
    if len(data) == 1:
        result = result.split("  refine Strict.transfer")[0] + "  exact hs\n"
    (output / f"Gram{g}.lean").write_text(
        "module\npublic import UI3.Base\n" + header + result
    )


variables = (
    header
    + """
namespace Slot
variable {t : ℝ} (a b c : Slot d K t)
"""
)


def wd(w):
    return ["xyz"[i] + "." + s.lower() for s, i in w]


def prod(w):
    a, *xs = wd(w)
    if not xs:
        return a
    if len(xs) == 1:
        return f"({a} * {xs[0]})"
    return f"({a} * ({xs[0]} * {xs[1]}))"


def trace(w):
    return f"sym a b c (fun x y z => tr {prod(w)})"


def rotate(w):
    return w[1:] + w[:1]


def canon(w):
    def key(v):
        return (
            0
            if len(v) >= 2 and {v[0][0], v[1][0]} == {"K", "H"} and v[0][1] == v[1][1]
            else 1,
            v,
        )

    return min(
        (
            (tuple((s, p[i]) for s, i in w[j:] + w[:j]), j, p)
            for j in range(len(w))
            for p in permutations(range(3))
        ),
        key=lambda x: key(x[0]),
    )


def perm(p):
    return "".join("xyz"[i] for i in p)


rules = "module\npublic import UI3.Slot\n" + variables
for p in permutations(range(3)):
    rules += f"""lemma perm{perm(p)} (f : Slot d K t → Slot d K t → Slot d K t → ℝ) :
    sym a b c f = sym a b c (fun x y z => f {" ".join(perm(p))}) := by
  unfold sym
  ring
"""


# Read only the arithmetic data. Supply every trace rotation explicitly.
def expansions():
    I = [(1, ())]

    def mul(*xs):
        out = I
        for x in xs:
            out = [(c * d, w + v) for c, w in out for d, v in x]
        return out

    def scale(c, x):
        return [(c * d, w) for d, w in x]

    def sub(x, y):
        return x + scale(-1, y)

    K, H, U, V = [[[(1, ((s, i),))] for i in range(3)] for s in "KHUV"]
    B = [sub(I, k) for k in K]
    X = [b + h for b, h in zip(B, H)]
    D = U[0] + V[0]
    W = sub(X[0], D)
    J = sub(I + H[0], U[0])
    negB = [scale(-1, b) for b in B]
    spec = [
        (B[0], [], [U]),
        (H[0], [J], [negB, U, V]),
        (U[0], [J, K[0]], [negB, H, U, V]),
        (V[0], [I, K[0], H[0], U[0], V[0]], [K, H, U, V]),
        (W, [H[0], U[0], V[0]], [H, U, V]),
    ]
    for i, (M, s, f) in enumerate(spec):
        for j in range(2):
            words = (s if not j else []) + [a[1] + scale((-1) ** j, a[2]) for a in f]
            yield [w for a in words for b in words for _, w in mul(a, M, b)]
    yield [w for _, w in mul(D + W + H[0] + K[0], sum(X, []), sum(X, []) + D)]
    yield [
        w
        for _, w in mul(K[0], B[0], U[0] + H[1] + U[1] + V[1])
        + mul(H[0], H[1] + V[0] + W)
    ]


groups = list(expansions())
names = {}
for w in sorted(set(sum(groups, []))):
    if not w:
        continue
    v, j, p = canon(w)
    if v == w:
        continue
    name = "w" + "".join(s + str(i) for s, i in w)
    names[w] = name
    rules += f"lemma {name} : {trace(w)} = {trace(v)} :=\n"
    for _ in range(j):
        args = " ".join("(fun _x _y _z => _" + a + ")" for a in wd(w))
        rules += f"  (sym_{'rot' if len(w) == 3 else 'cyc'} a b c {args}).trans <|\n"
        w = rotate(w)
    rules += f"  perm{perm(p)} a b c (fun x y z => tr {prod(w)})\n"
(output / "Rotations.lean").write_text(rules)

args = [
    ("a.B", "(b.u + c.u)"),
    ("a.B", "(b.u - c.u)"),
    ("a.h", "a.J (-b.B + -c.B) (b.u + c.u) (b.v + c.v)"),
    ("a.h", "(-b.B - -c.B) (b.u - c.u) (b.v - c.v)"),
    ("a.u", "a.J a.k (-b.B + -c.B) (b.h + c.h) (b.u + c.u) (b.v + c.v)"),
    ("a.u", "(-b.B - -c.B) (b.h - c.h) (b.u - c.u) (b.v - c.v)"),
    (
        "a.v",
        "(t • (1 : Mat d K)) a.k a.h a.u a.v (b.k + c.k) (b.h + c.h) (b.u + c.u) (b.v + c.v)",
    ),
    ("a.v", "(b.k - c.k) (b.h - c.h) (b.u - c.u) (b.v - c.v)"),
    ("a.W", "a.h a.u a.v (b.h + c.h) (b.u + c.u) (b.v + c.v)"),
    ("a.W", "(b.h - c.h) (b.u - c.u) (b.v - c.v)"),
]
s = (
    "module\npublic import UI3.Rotations\n"
    + "".join(f"public import UI3.Gram{i}\n" for i in range(10))
    + variables
)
s += (
    "def cert :=\n  "
    + " +\n  ".join(f"gram{i} {m} {x}" for i, (m, x) in enumerate(args))
    + " + a.extra b\n"
)
s += """
lemma merge {M N : Mat d K} {x y : ℝ} {P Q : Prop}
    (h : Strict M x P) (g : Strict N y Q) : Strict M (x+y) (P ∧ Q) :=
  combine h (show Strict M y Q from g)

lemma cert_nn (ht : 0 ≤ t) : 0 ≤ a.cert b c ∧
    (a.cert b c = 0 → a.v = 0 ∧ a.W*a.u = 0 ∧ b.X*a.u = 0) := by
"""
for i, (m, x) in enumerate(args):
    s += f"  have q{i} := gram{i}_strict a.{m[-1].lower()}p {x}\n"
s += """
  have e := a.extra_nn b ht
  unfold cert
  change 0 ≤ a.extra b at e
  have z := merge (merge (merge (merge (merge (merge (merge (merge
    (merge q0 q1) q2) q3) q4) q5) q6) q7) q8) q9
  refine ⟨add_nonneg z.1 e, fun h => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨_,r⟩,s⟩,v⟩,_⟩,w⟩,_⟩ := z.2 ((add_eq_zero_iff_of_nonneg z.1 e).mp h).1
  refine ⟨conjTranspose_mul_self_eq_zero.mp (by rw [a.adjv]; exact v.2.2.2.2.1),w.2.1,?_⟩
  have i := r.2.2.1
  have j := s.1
  have k := r.2.2.2.1
  have l := s.2.1
  have m : a.u * b.X = 0 := by
    unfold X
    simp only [mul_add,mul_sub,mul_neg] at i j k l ⊢
    apply_fun ((2 : ℝ) • ·) using smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)
    simp only [two_smul,smul_zero]
    exact (show _ = -(a.u * -b.B + a.u * -c.B) - (a.u * -b.B - a.u * -c.B) + (a.u * b.h + a.u * c.h) + (a.u * b.h - a.u * c.h) by simp only [mul_neg]; abel).trans (by simp only [mul_neg,i,j,k,l]; abel)
  simpa [X,B,a.adju,b.adjk,b.adjh] using congrArg conjTranspose m

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 100000000 in
lemma certificate :
    sym a b c cert = 2000 * sym a b c gap := by
  unfold sym
  -- Expose the functions under the six-term sum.
  change sym a b c (fun x y z => cert x y z) = 2000 * sym a b c (fun x y z => gap x y z)
  simp (config := {maxSteps := 1000000}) only [cert, gap, score, budget, phi₂, extra, form,
    gram0, gram1, gram2, gram3, gram4, gram5, gram6, gram7, gram8, gram9,
    J,W,X,B,D,conjTranspose_add,conjTranspose_sub,conjTranspose_neg,conjTranspose_smul,
    conjTranspose_one,star_trivial,adjk,adjh,adju,adjv,
    add_mul,mul_add,sub_mul,mul_sub,neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,tr_smul,tr_add,tr_sub,
    show ∀ M : Mat d K, tr (-M) = -tr M by simp [tr],
    sym_add,sym_sub,sym_mul,
    show ∀ f : Slot d K t → Slot d K t → Slot d K t → ℝ,
      sym a b c (fun x y z => -f x y z) = -sym a b c f by intro f; unfold sym; ring]
  simp (config := {maxSteps := 1000000}) only [
"""
nn = list(names.values())
s += ",\n".join("    " + ",".join(nn[i : i + 9]) for i in range(0, len(nn), 9))
s += """,vanish,vanish',vanish₂,vanish₂',sym_zero]
  ring
"""
(output / "Certificate.lean").write_text(s)
