module

public import TT.Shortfall
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

/-! Root enclosures and interpolation of the linear phi test. -/
namespace TT.Cells
noncomputable section
def lo : ℝ := 558257569495 / 10^12
def hi : ℝ := 558257569496 / 10^12
theorem bracket : lo ≤ P ∧ P ≤ hi := by
  unfold lo hi
  constructor <;> nlinarith [endpoint, P_pos]

def root (d : ℕ) (x : ℝ) := x ^ ((1:ℝ)/d)
def A (d : ℕ) (s : ℝ) := root d ((1-s)/P)
def T (d : ℕ) (s : ℝ) := root d (s/Q)
def R (d : ℕ) (s : ℝ) := A d s - T d s

variable {d : ℕ} {s c a b u v : ℝ}

theorem root_pow (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) : root d x ^ d = x := by
  unfold root
  rw [← Real.rpow_mul_natCast hx, div_mul_cancel₀ _ (by positivity), Real.rpow_one]

theorem enclose (hd : 0 < d) {x y L H : ℝ} (hy : 0 < y)
    (hl : L ≤ y) (hh : y ≤ H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^d*H ≤ x) (k : x ≤ b^d*L) :
    a ≤ root d (x/y) ∧ root d (x/y) ≤ b := by
  have h1 := (le_div_iff₀ hy).mpr ((mul_le_mul_of_nonneg_left hh (pow_nonneg ha d)).trans h)
  have h2 := (div_le_iff₀ hy).mpr (k.trans (mul_le_mul_of_nonneg_left hl (pow_nonneg hb d)))
  have hx := (pow_nonneg ha d).trans h1
  have he := root_pow hd hx
  constructor
  · by_contra! hlt
    exact (pow_lt_pow_left₀ hlt (Real.rpow_nonneg hx _) hd.ne').not_ge (h1.trans he.ge)
  · by_contra! hlt
    exact (pow_lt_pow_left₀ hlt hb hd.ne').not_ge (he.le.trans h2)

structure Point (d : ℕ) (s c l h : ℝ) : Prop where
  nonneg : 0 ≤ s
  lt : s < Q
  c0 : 0 ≤ c
  c1 : c ≤ 1
  lower : l ≤ R d s
  upper : R d s ≤ h
  test : 1 ≤ (1-c)*A d s + c*T d s

theorem point (hd : 0 < d) (s c a b u v : ℝ)
    (h : 0 ≤ s ∧ s < 1-hi ∧ 0 ≤ c ∧ c ≤ 1 ∧
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ u ∧ 0 ≤ v ∧ a^d*hi ≤ 1-s ∧
      1-s ≤ b^d*lo ∧ u^d*(1-lo) ≤ s ∧ s ≤ v^d*(1-hi) ∧
      1 ≤ (1-c)*a + c*u) : Point d s c (a-v) (b-u) := by
  obtain ⟨hs,hs',hc,hc',ha,hb,hu,hv,h1,h2,h3,h4,h5⟩ := h
  have hl : 1-hi ≤ Q := sub_le_sub_left bracket.2 _
  have hh : Q ≤ 1-lo := sub_le_sub_left bracket.1 _
  have f := enclose hd P_pos bracket.1 bracket.2 ha hb h1 h2
  have g := enclose hd Q_pos hl hh hu hv h3 h4
  exact ⟨hs,hs'.trans_le hl,hc,hc',sub_le_sub f.1 g.2,sub_le_sub f.2 g.1,
    h5.trans (add_le_add (mul_le_mul_of_nonneg_left f.1 (sub_nonneg.mpr hc'))
      (mul_le_mul_of_nonneg_left g.1 hc))⟩

theorem Point.transfer {l h : ℝ} (w : Point d s c l h) (hd : 0 < d)
    (ha : s ≤ a) (hq : a ≤ Q) : c*R d a ≤ A d a - 1 := by
  let t := (Q-a)/(Q-s)
  have hs := w.lt
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hs.le)
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hs)).mpr
    (sub_le_sub_left ha Q))
  have he : t*(Q-s) = Q-a := div_mul_cancel₀ _ (sub_pos.mpr hs).ne'
  have aux (x : ℝ) (hx : 0 ≤ x) :
      t*root d x + (1-t) ≤ root d (t*x+(1-t)) := by
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have f := (Real.concaveOn_rpow (by positivity : 0 ≤ (1:ℝ)/d)
      ((div_le_one (by positivity)).mpr hd')).2
      (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (zero_le_one' ℝ)) ht ht' (by ring)
    simpa only [root,smul_eq_mul,Real.one_rpow,mul_one] using f
  have f : t*A d s + (1-t) ≤ A d a := by
    have eq : (1-a)/P = t*((1-s)/P)+(1-t) := by
      have := P_pos
      field_simp
      unfold Q at he
      linarith
    unfold A
    rw [eq]
    exact aux _ (div_nonneg (sub_nonneg.mpr (hs.trans Q_lt_one).le) P_pos.le)
  have g : t*T d s + (1-t) ≤ T d a := by
    have eq : a/Q = t*(s/Q)+(1-t) := by
      have := Q_pos
      field_simp
      linarith
    unfold T
    rw [eq]
    exact aux _ (div_nonneg w.nonneg Q_pos.le)
  unfold R
  linarith only [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr w.c1),
    mul_le_mul_of_nonneg_left g w.c0,mul_le_mul_of_nonneg_left w.test ht]
end
end TT.Cells
