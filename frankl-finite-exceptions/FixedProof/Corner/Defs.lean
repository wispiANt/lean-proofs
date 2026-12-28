module

public import FixedProof.LargeT.Step
public import FixedProof.LargeT.Labels
public import FixedProof.LargeT.Mono
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open Finset
namespace Corner
open LargeT

/-! ## Parameters -/

/-- `n, d, t` together with the solution `ρ, a, b, w` of the exact equations of Lemma 1. No smallness. -/
structure Dat (r : ℕ) where
  (n d t : ℕ)
  (ρ a b w : ℝ)
  r3 : 3 ≤ r
  t3 : 3 ≤ t
  d1 : 1 ≤ d
  dn : d ≤ n
  hu : n ≤ r * d
  rho1 : 1 < ρ
  ha : a = pa r ρ
  hb : b = ρ ^ (r - 1) * a
  wt : w * (1 - r * a) = t
  wd : w * a + (n - w) * b = d

/-- `h = (u + 2t) / (r n)`, `u = r d - n` -/
noncomputable def hh (r n d t : ℕ) : ℝ := ((r * d : ℝ) - n + 2 * t) / (r * n)
/-- the smallness parameter `σ` -/
noncomputable def sigma (r n d t : ℕ) : ℝ := hh r n d t + √(Real.log t / (t * hh r n d t))

/-- the binomial coefficient with real lower entry, `0` at the poles -/
noncomputable def gb (N : ℕ) (x : ℝ) : ℝ :=
  Real.Gamma (N + 1) / (Real.Gamma (x + 1) * Real.Gamma (N - x + 1))

namespace Dat
variable {r : ℕ} (P : Dat r)

noncomputable def h : ℝ := hh r P.n P.d P.t
noncomputable def sg : ℝ := sigma r P.n P.d P.t
/-- `ε = σ^(1/2)` -/
noncomputable def ep : ℝ := √P.sg
/-- `η = σ^(1/4)` -/
noncomputable def et : ℝ := √P.ep
noncomputable def q (_ : Dat r) : ℝ := 1 / r
noncomputable def v (_ : Dat r) : ℝ := 1 / r * (1 - 1 / r)
noncomputable def L : ℝ := r * Real.log P.ρ
/-- `χ = w^(-60)` -/
noncomputable def chi : ℝ := (P.w ^ 60)⁻¹

/-- `x_m = (m - t) / r` -/
noncomputable def x (m : ℕ) : ℝ := ((m : ℝ) - P.t) / r
/-- the layer weight `W_m(z)` for the parameter `D` -/
noncomputable def W (m : ℕ) (D z : ℝ) : ℝ := gb m z * gb (P.n - m) (D - z)
/-- `F_m(z) = ∑_{ℓ=0}^{t} W_m(z - ℓ)` -/
noncomputable def F (m : ℕ) (D z : ℝ) : ℝ := ∑ l ∈ range (P.t + 1), P.W m D (z - l)

/-- the window for width and layer parameter -/
def Win (m : ℕ) (D : ℝ) : Prop := |(m : ℝ) - P.w| ≤ 2 * P.et * P.w ∧ (P.d : ℝ) ≤ D ∧ D ≤ P.d + 2 * P.et * P.t
/-- the window for ranks and radii -/
def Rk (m : ℕ) (z : ℝ) : Prop := |z - P.x m| ≤ 2 * P.et * P.t

open Classical in
/-- the radius of a mass `N`: the solution of `F_m(z) = N` with `|z - x_m| ≤ 3ηt`, and a value outside if there is none -/
noncomputable def rad (m : ℕ) (D N : ℝ) : ℝ :=
  if h : ∃ z, |z - P.x m| ≤ 3 * P.et * P.t ∧ P.F m D z = N then h.choose else P.x m + 4 * P.et * P.t + 1

/-- the paper's `H_0` at width `s + 1`: `F_{s+1}(z + H z) = F_s(z)` -/
noncomputable def H (s : ℕ) (D z : ℝ) : ℝ := P.rad (s + 1) D (P.F s D z) - z
/-- the paper's `g_{s+1}(D)` -/
noncomputable def g (s : ℕ) (D : ℝ) : ℝ := 1 - r * P.H s D (P.x s)
/-- the envelope `B_m(D)` -/
noncomputable def B : ℕ → ℝ → ℝ
  | 0, _ => P.x 0
  | s + 1, D => if 0 ≤ P.g s D then P.x (s + 1) else B s D + P.H s D (B s D)
/-- the paper's `G_{s+1}(D)` -/
noncomputable def G (s : ℕ) (D : ℝ) : ℝ := if 0 ≤ P.g s D then 0 else r * (P.B (s + 1) D - P.B s D) - 1

open Classical in
/-- the turn `J(D)`: the last width `m` in the window with `g_m(D) ≥ 0` -/
noncomputable def J (D : ℝ) : ℕ :=
  Nat.findGreatest (fun m => 1 ≤ m ∧ |(m : ℝ) - P.w| ≤ 2 * P.et * P.w ∧ 0 ≤ P.g (m - 1) D) P.n

end Dat

/-- `p P` for all data with `σ` small, the bound may depend on `r` -/
def Ev (r : ℕ) (p : Dat r → Prop) : Prop := ∃ s : ℝ, 0 < s ∧ ∀ P : Dat r, P.sg ≤ s → p P

theorem Ev.and {r : ℕ} {p q : Dat r → Prop} (h1 : Ev r p) (h2 : Ev r q) : Ev r fun P => p P ∧ q P := by
  obtain ⟨s, hs, h1⟩ := h1; obtain ⟨s', hs', h2⟩ := h2
  exact ⟨min s s', lt_min hs hs', fun P hP => ⟨h1 P (hP.trans (min_le_left _ _)), h2 P (hP.trans (min_le_right _ _))⟩⟩

theorem Ev.imp {r : ℕ} {p q : Dat r → Prop} (h1 : Ev r p) (h : ∀ P, p P → q P) : Ev r q := by
  obtain ⟨s, hs, h1⟩ := h1; exact ⟨s, hs, fun P hP => h P (h1 P hP)⟩

theorem Ev.of {r : ℕ} {p : Dat r → Prop} (h : ∀ P, p P) : Ev r p := ⟨1, one_pos, fun P _ => h P⟩

/-! ## One row as two sequences -/

/-- the proportion of the `j`-subsets of `[s]` that lie in `T` -/
noncomputable def prop (s : ℕ) (T : Finset (Finset ℕ)) (j : ℕ) : ℝ := ((T.filter fun I => I.card = j).card : ℝ) / s.choose j

namespace Dat
variable {r : ℕ} (P : Dat r)

/-- the mass of a family of subsets of `[m]` -/
noncomputable def mass (m : ℕ) (D : ℝ) (T : Finset (Finset ℕ)) : ℝ := ∑ I ∈ T, gb (P.n - m) (D - I.card)

/-- Hypotheses of Lemma 11: `u`, `v` are the proportions of the sections without and with the last label at width `s + 1`,
`z` and `z - l` their radii at width `s`. -/
structure Row (s : ℕ) (D : ℝ) (u v : ℕ → ℝ) (z l : ℝ) : Prop where
  win : P.Win s D
  u1 : ∀ j, u j ≤ 1
  vu : ∀ j, v j ≤ u j
  uv : ∀ j, u (j + 1) ≤ v j
  u0 : ∀ j, 0 ≤ u j
  top : ∀ j : ℕ, P.x s + 2 * P.et * P.t < j → u j = 0
  rz : P.Rk s z
  rl : P.Rk s (z - l)
  hz : P.F s D z = ∑ j ∈ range (s + 1), P.W s D j * u j
  hl : P.F s D (z - l) = ∑ j ∈ range (s + 1), P.W s D j * v j

/-- `X` is the radius at width `s + 1` of the family with sections `u`, `v` -/
def RowX (s : ℕ) (D : ℝ) (u v : ℕ → ℝ) (X : ℝ) : Prop :=
  P.Rk (s + 1) X ∧ P.F (s + 1) D X =
    ∑ j ∈ range (s + 1), P.W s D j * ((1 - (D - j) / (P.n - s)) * u j + (D - j) / (P.n - s) * v j)

end Dat

/-! ## The descent -/

/-- a node of the tree: width, layer parameter, template -/
structure Nd (r : ℕ) where
  m : ℕ
  D : ℝ
  S : Fin r → Finset (Finset ℕ)

namespace Dat
variable {r : ℕ} (P : Dat r)

/-- radius `X_i` of row `i` -/
noncomputable def XX (x : Nd r) (i : Fin r) : ℝ := P.rad x.m x.D (P.mass x.m x.D (x.S i))
/-- radius `z_i` of the section without the last label -/
noncomputable def zz (x : Nd r) (i : Fin r) : ℝ := P.rad (x.m - 1) x.D (P.mass (x.m - 1) x.D (minus (x.m - 1) (x.S i)))
/-- radius `z_i - l_i` of the section with the last label -/
noncomputable def yy (x : Nd r) (i : Fin r) : ℝ := P.rad (x.m - 1) x.D (P.mass (x.m - 1) x.D (plus (x.m - 1) (x.S i)))
/-- the drop `l_i` -/
noncomputable def ll (x : Nd r) (i : Fin r) : ℝ := P.zz x i - P.yy x i
/-- the average drop `p`, cut at `0` -/
noncomputable def pp (x : Nd r) : ℝ := max 0 ((∑ i, P.ll x i) / r)
/-- the average `E₀` of `e_i = 1 - l_i`, cut at `0` -/
noncomputable def E0 (x : Nd r) : ℝ := max 0 ((∑ i, (1 - P.ll x i)) / r)
/-- the probability of giving the last label to row `i`, `α = 1/20`. The sum over `i` is exactly `1`. -/
noncomputable def pr (x : Nd r) (i : Fin r) : ℝ :=
  1 / r + (P.H (x.m - 1) x.D (P.zz x i) - (∑ l, P.H (x.m - 1) x.D (P.zz x l)) / r)
    + 1 / 20 * P.h * ((1 - P.ll x i) - (∑ l, (1 - P.ll x l)) / r)
/-- give the last label to row `i`, raise `D` by `κ h p` -/
noncomputable def child (κ : ℝ) (x : Nd r) (i : Fin r) : Nd r where
  m := x.m - 1
  D := x.D + κ * P.h * P.pp x
  S := fun l => if l = i then plus (x.m - 1) (x.S l) else minus (x.m - 1) (x.S l)
/-- `S = ∑ X_i - r B_m(D)` -/
noncomputable def SS (x : Nd r) : ℝ := ∑ i, P.XX x i - r * P.B x.m x.D
/-- the cost `γ = h p E₀ + E₀ (g_m)₊ + p G_m` of a node -/
noncomputable def gam (x : Nd r) : ℝ :=
  P.h * P.pp x * P.E0 x + P.E0 x * max 0 (P.g (x.m - 1) x.D) + P.pp x * max 0 (P.G (x.m - 1) x.D)

/-- the node is inside the window. `|X_i - x_m| ≤ ηt` contains the existence of the radius. -/
structure Ok (x : Nd r) : Prop where
  m1 : 1 ≤ x.m
  wm : |(x.m : ℝ) - P.w| ≤ P.et * P.w
  D0 : (P.d : ℝ) ≤ x.D
  D1 : x.D ≤ P.d + P.et * P.t
  tm : Tm P.t x.m x.S
  size : ∀ i, ∀ I ∈ x.S i, (I.card : ℝ) ≤ P.x x.m + P.et * P.t
  rX : ∀ i, |P.XX x i - P.x x.m| ≤ P.et * P.t

open Classical in
/-- expected total cost of the next `k` nodes, the descent stops outside the window -/
noncomputable def cost (κ : ℝ) : ℕ → Nd r → ℝ
  | 0, _ => 0
  | k + 1, x => if P.Ok x then P.gam x + ∑ i, P.pr x i * cost κ k (P.child κ x i) else 0

open Classical in
/-- weight of the paths that leave the window within `k` steps -/
noncomputable def bad (κ : ℝ) : ℕ → Nd r → ℝ
  | 0, x => if P.Ok x then 0 else 1
  | k + 1, x => if P.Ok x then ∑ i, P.pr x i * bad κ k (P.child κ x i) else 1

end Dat

/-! ## The cube -/

/-- `Pr(Beta(x+1, m-x) ≥ Q)` -/
noncomputable def cubeF (m : ℕ) (Q x : ℝ) : ℝ :=
  (∫ u in Q..1, u ^ x * (1 - u) ^ ((m : ℝ) - x - 1)) * (Real.Gamma (m + 1) / (Real.Gamma (x + 1) * Real.Gamma (m - x)))

/-- the measure of a family of subsets of `[m]` -/
noncomputable def cubeMu (m : ℕ) (Q : ℝ) (T : Finset (Finset ℕ)) : ℝ := ∑ I ∈ T, Q ^ I.card * (1 - Q) ^ (m - I.card)

end Corner
