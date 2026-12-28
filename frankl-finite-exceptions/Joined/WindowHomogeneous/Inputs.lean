module

public import Joined.WindowHomogeneous.HalfSpace

@[expose] public section

/-! The estimates of §§16 to 18 that enter the last step of §18, in the order of
constants of §11: `ε`, then `δ`, then `q`, then the sequence. -/

namespace WindowHomogeneous

open Filter Finset Window Window.Location
open scoped BigOperators Topology

/-- `η = δ/(10q)`. -/
noncomputable def cut (δ : ℝ) (q : ℕ) : ℝ := δ/(10*q)

/-- (16.1): `ET = √(2π)μ₀-M/3+O(δ𝖣₀)+o(ξ)`. The factor `σ` of `c_σ` is `1+O(1/r)` and
is absorbed by the last term. -/
def RowMean (C δ : ℝ) (q : ℕ) (s : HomogeneousSequence) (T : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop,
    |T i-(Real.sqrt (2*Real.pi)*leafMean s (cut δ q) δ i-s.cubic i/3)| ≤
      C*δ*leafDiscrepancy s (cut δ q) δ i+κ*s.xi i

/-- Proposition 17.1: `𝖣₀ ≤ C(𝖯₁+τ+δ𝖦)`, up to `o(ξ)`. -/
def PairGain (C δ : ℝ) (q : ℕ) (s : HomogeneousSequence) (G : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop, leafDiscrepancy s (cut δ q) δ i ≤
    C*(leafProjection s (cut δ q) δ i+s.tau i+δ*G i)+κ*s.xi i

/-- (18.3) without the gain of 18.6: `ET+(M-J)/2+c𝖦 ≤ a_qξ+o(ξ)`. -/
def TreeSum (a c : ℝ) (s : HomogeneousSequence) (T G : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop,
    T i+(s.cubic i-s.pairCubic i)/2+c*G i ≤ (a+κ)*s.xi i

/-- What §§16 to 18 prove at one `ε`. In the second part `g q` stands for `c₃q^{j-5}`
with `j = ⌊εq/4⌋`. Only its growth is used. -/
def SectionInputs (ε : ℝ) : Prop :=
  ∃ C c δ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ₀ ∧ δ₀ ≤ 1/10 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    (∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ᶠ q in atTop,
      ∀ s : HomogeneousSequence, s.Valid ε → ∃ T G : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ G i) ∧
        RowMean C δ q s T ∧ PairGain C δ q s G ∧ TreeSum (a q) c s T G) ∧
    ∀ b : ℝ, 4*δ < b → b < 1 → ∀ c₁ : ℝ, 0 < c₁ →
      ∃ g : ℕ → ℝ, Tendsto (fun q => g q/q) atTop atTop ∧ ∀ᶠ q in atTop,
        ∀ s : HomogeneousSequence, s.Valid ε → (∀ᶠ i in atTop, c₁*s.xi i ≤ s.tail b i) →
          ∃ T : ℕ → ℝ, RowMean C δ q s T ∧ ∀ᶠ i in atTop,
            T i+(s.cubic i-s.pairCubic i)/2+g q*s.xi i ≤ 2*s.xi i

/-- Restriction to a subsequence. -/
def restrict (s : HomogeneousSequence) (φ : ℕ → ℕ) : HomogeneousSequence :=
  ⟨s.r ∘ φ,s.d ∘ φ,fun i => s.test (φ i),fun i => s.coeff (φ i)⟩

theorem restrict_valid {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : (restrict s φ).Valid ε := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  have ht := hφ.tendsto_atTop
  exact ⟨h₁.comp ht,h₂.comp ht,ht.eventually h₃,h₄.comp ht,h₅.comp ht⟩

theorem valid_anti {s : HomogeneousSequence} {ε ε' : ℝ} (hs : s.Valid ε) (h : ε' ≤ ε) :
    s.Valid ε' := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  refine ⟨h₁,h₂,?_,h₄,h₅⟩
  filter_upwards [h₃] with i hi
  exact ⟨hi.1,fun rows hr => (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
    (hi.2.1 rows hr),hi.2.2⟩

theorem sqrt_two_pi_bounds : 2 ≤ Real.sqrt (2*Real.pi) ∧ Real.sqrt (2*Real.pi) ≤ 3 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [Real.pi_lt_four]⟩

theorem cut_pos {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 0 < q) : 0 < cut δ q := by
  have : (0:ℝ) < q := by exact_mod_cast hq
  unfold cut; positivity

theorem cut_le {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 0 < q) : cut δ q ≤ δ := by
  have : (1:ℝ) ≤ q := by exact_mod_cast hq
  unfold cut
  exact div_le_self hδ.le (by linarith)

end WindowHomogeneous
