module

public import CellJoin

@[expose] public section

open Set MeasureTheory TwoColours
noncomputable section
namespace AllColours.Bounded

/-- Use the lower mass only when the full cell is present. Endpoint
cells can contribute arbitrarily little. No finite mass bound is
required on a tail whose excess is nonpositive. -/
def excess (a b : ℝ) (i j k : ℕ) (z : ℝ) :=
  if 0 < z then z*b else if i < k ∧ k < j then z*a else 0

structure Table where
  early : ℕ → ℕ → ℝ
  late : ℕ → ℝ
  lo : ℕ → ℝ
  hi : ℕ → ℝ

namespace Table
variable (T : Table) (G : Mesh) (K : ℝ)

def residual (j t k : ℕ) := T.early k j - (K-T.late t)

/-- Only finite comparisons. i, j and t locate the lower, terminal
and late endpoints. In particular t need not be after j. -/
def Accept : Prop :=
  ∀ i < G.n, ∀ j < G.n, i ≤ j → ∀ t < G.n, i ≤ t →
    T.late t ≤ K ∧
    (∑ k ∈ Finset.Ico i (j+1),
      excess (T.lo k) (T.hi k) i j k (T.residual K j t k)) ≤ 0

variable {r d u : ℕ} {C : Clock r} {m : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {H : Prices}

/-- Enclosures needed from individual cells. The two independent price
and early evaluations can use the same table for many clock parameters. -/
structure Bounds (C : Clock r) (m : ℝ → ℝ) (d u : ℕ) (f : ℝ → ℝ → ℝ) (H : Prices) : Prop where
  early_le : ∀ j < G.n, ∀ k ≤ j, ∀ p ∈ Ioo (0:ℝ) 1, G.InCell j p →
    ∀ v ∈ Ioo 0 p, G.InCell k v →
    mult r d u * charge C d f p v ≤ T.early k j * m v
  late_le : ∀ t < G.n, ∀ p ∈ Ioo (0:ℝ) 1, G.InCell t p →
    mult r d u * C.lateRate (division H d (d+u)) d p ≤ T.late t
  lower : ∀ k < G.n, 0 < G.x k → G.x (k+1) < 1 →
    T.lo k ≤ C.corrected (G.x k) - C.corrected (G.x (k+1))
  upper : ∀ j < G.n, ∀ t < G.n, ∀ k ≤ j, 0 < T.residual K j t k →
    0 < G.x k ∧ G.x (k+1) < 1 ∧
    C.corrected (G.x k) - C.corrected (G.x (k+1)) ≤ T.hi k

variable {T G K} {l p : ℝ} {i j t k : ℕ}

theorem cell_mass (h : T.Bounds G K C m d u f H) (hm : Mass C m)
    (hl : G.InCell i l) (hp : G.InCell j p) (hj : j < G.n) (ht : t < G.n)
    (hl0 : 0 < l) (hle : l ≤ p) (hp1 : p < 1) (hk : k ∈ Finset.Ico i (j+1)) :
    T.residual K j t k * (∫ v in Icc (G.cut l p k) (G.cut l p (k+1)), m v) ≤
      excess (T.lo k) (T.hi k) i j k (T.residual K j t k) := by
  obtain ⟨hi,hk'⟩ := Finset.mem_Ico.mp hk
  have kj : k ≤ j := by omega
  have h0 := hl0.trans_le (G.inside hle k).1
  have h1 := (G.inside hle (k+1)).2.trans_lt hp1
  have he := G.cut_mono l p (Nat.le_succ k)
  rw [(hm.interval h0 he h1).2,excess]
  split
  next hz =>
    obtain ⟨hL,hR,hb⟩ := h.upper j hj t ht k kj hz
    have hx : G.x k ≤ G.cut l p k :=
      le_max_of_le_right (le_min ((G.mono kj).trans hp.1.le) le_rfl)
    have hy : G.cut l p (k+1) ≤ G.x (k+1) :=
      max_le (hl.2.trans (G.mono (by omega))) (min_le_right _ _)
    have anti {x y : ℝ} (ha : 0 < x) (hb : y < 1) (hc : x ≤ y) :
        C.corrected y ≤ C.corrected x := by
      rcases hc.eq_or_lt with rfl|hlt
      · exact le_rfl
      exact (C.corrected_decreasing ⟨ha,hlt.trans hb⟩ ⟨ha.trans hlt,hb⟩ hlt).le
    apply mul_le_mul_of_nonneg_left _ hz.le
    exact (sub_le_sub (anti hL (he.trans_lt h1) hx) (anti (h0.trans_le he) hR hy)).trans hb
  next hz =>
    split
    next hmid =>
      have hL := hl.2.trans (G.mono hmid.1)
      have hR := (G.mono hmid.2).trans hp.1.le
      have he' := G.mono (Nat.le_succ k)
      rw [Mesh.cut,Mesh.cut,min_eq_right (he'.trans hR),min_eq_right hR,max_eq_right hL,
        max_eq_right (hL.trans he')]
      exact mul_le_mul_of_nonpos_left
        (h.lower k (kj.trans_lt hj) (hl0.trans_le hL) (hR.trans_lt hp1)) (le_of_not_gt hz)
    apply mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hz)
    rcases he.eq_or_lt with e|e
    · rw [e,sub_self]
    exact sub_nonneg.mpr (C.corrected_decreasing ⟨h0,e.trans h1⟩ ⟨h0.trans e,h1⟩ e).le

end Table
end AllColours.Bounded
