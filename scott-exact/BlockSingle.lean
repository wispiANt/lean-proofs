module

public import BlockTotal
public import ZeroNat
public import Walk

@[expose] public section

/-! Combine the ordinary checks, the two transferred indices, the
conditional zero term and the factorial tail into a single test. -/
open Set
namespace TwoColours.Cells
open Reduced

variable {r L H n prec : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ} {E : ℝ} {u : Prices}
    {tab : Fin (n+1) → Band} {b : Budget} {index : ℝ → Fin (n+1)}

/-- One pass per cell. It also bounds the diagonal costs at j=1,2 and all
costs on the first cell, which the transfer tests use. -/
def positive (tab : Fin (n+1) → Band) (L H _prec : ℕ) (b : Budget) :=
  b.check H && Walk.check tab L H (min b.J H-1) b.A b.D

namespace Walk
variable {A D : ℕ → Fr} {t j : ℕ} {k : Fin (n+1)} {p v : ℝ}

lemma Fact.singleLate (f : Fact tab L H t A D k j) (e : (tab k).Covers C R dh m u p)
    (hl : L ≤ r-1) (hu : r-1 ≤ H) (hj : j < r-1) (hj1 : 1 ≤ j) (prop : Proposals u)
    (hp : p ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ R p) :
    singleLate C R (cuts C u) j p ≤ (D j).val := by
  refine (transferred prop hp hr).trans ?_
  have hb := Box.lateR_ok e.cell hl hu hj
  have h0 : 0 ≤ stretch r u (j+1) p ^ (r-1-(j+1)) :=
    pow_nonneg (zero_le_one.trans (stretch_ge prop hp)) _
  rcases hj1.eq_or_lt with h|h
  · subst h
    refine le_trans ?_ (f.late1 rfl)
    have hx : 0 ≤ (tab k).box.late.val*(tab k).box.probR L H 1 :=
      le_trans (mul_nonneg (mul_nonneg (div_nonneg (ratio_nn C hp) (C.hpos (Ioo_subset_Icc_self hp)).le)
        (mul_nonneg hr (eta_nn C hp))) (Binomial.nn _ _ ⟨eta_nn C hp,e.cell.y.2.trans e.cell.top⟩)) hb
    exact mul_le_mul hb (Band.multiplier_ok hu prop hp _ (e.shift _) S) h0 hx
  · rw [stretch,prop.high (j+1) (by omega) p hp,zero_div,add_zero,one_pow,mul_one]
    exact hb.trans f.late

lemma Fact.diag (f : Fact tab L H t A D k j) (e : (tab k).box.Covers C R dh m v)
    (sm : SmoothClock C dh dy m) (hv : v ∈ Ioo (0:ℝ) 1) (hL : 1 ≤ L)
    (hl : L ≤ r-1) (hu : r-1 ≤ H) (hj : j < r-1) : singleM C m j v ≤ (A j).val := by
  obtain ⟨q,hq,-,h⟩ := f.early
  refine (Box.diagR_ok e hL hl hu hj).trans (le_trans (le_add_of_nonneg_right ?_) h)
  have := (sm.t_nn j hv).trans (Box.tR_ok e hL hl hu hj)
  positivity

/-- The early cost at v with the price of any later point p. -/
lemma Fact.pay (f : Fact tab L H t A D k j) (ht : t ≤ j) (e : (tab k).box.Covers C R dh m v)
    (sm : SmoothClock C dh dy m) (hv : v ∈ Ioo (0:ℝ) 1) (hL : 1 ≤ L)
    (hl : L ≤ r-1) (hu : r-1 ≤ H) (hj : j < r-1) {k' : Fin (n+1)} (hk : k ≤ k')
    (c : (tab k').Covers C R dh m u p) (hp : p ∈ Ioo (0:ℝ) 1) :
    singleM C m j v + R p * singleW C j p * singleT C dh m j v ≤ (A j).val := by
  obtain ⟨q,hq,hw,h⟩ := f.early
  rw [ite_eq_left ht,one_mul] at h
  refine le_trans (add_le_add (Box.diagR_ok e hL hl hu hj)
    (mul_le_mul ?_ (Box.tR_ok e hL hl hu hj) (sm.t_nn _ hv) hq)) h
  have hw0 : 0 ≤ singleW C j p := by
    have := eta_nn C hp
    have := sub_pos.mpr hp.2
    unfold singleW
    positivity
  exact (mul_le_mul c.price (Box.w_ok c.cell hu j) hw0 (Fr.nn _)).trans (hw k' hk)

end Walk

lemma positive_fact {b : Budget} (ok : positive tab L H prec b = true)
    (k : Fin (n+1)) {j : ℕ} (h1 : 1 ≤ j) (hj : j < min b.J H) :
    Walk.Fact tab L H (if k.val = 0 then 0 else 3) b.A b.D k j := by
  rw [positive,Bool.and_eq_true] at ok
  exact Walk.check_ok ok.2 k j h1 (by omega)

lemma positive_J {b : Budget} (ok : positive tab L H prec b = true) : 3 ≤ b.J := by
  simp only [positive,Budget.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.1

/-- The ordinary tests at every index below J. -/
theorem index_tests (hL : 1 ≤ L) (hl : L ≤ r-1) (hu : r-1 ≤ H)
    (s : SmoothClock C dh dy m)
    (nn : ∀ v ∈ Ioo (0:ℝ) 1, 0 ≤ R v)
    (prop : Proposals u)
    (stop : ∀ v ∈ Ioo (0:ℝ) 1, E ≤ v → C.h v = v ∧ R v = 0)
    (inc : MonotoneOn index (Ioo 0 E))
    (cover : ∀ v ∈ Ioo (0:ℝ) 1, v < E → (tab (index v)).Covers C R dh m u v)
    (small : ∀ j ∈ Icc (1:ℕ) 2, ∀ p ∈ Ioo (0:ℝ) 1,
      EarlyTest C R (cuts C u) dh m j p (b.A j).val)
    (ok : positive tab L H prec b = true) (j : ℕ) (hj : j ∈ Ico 1 (min b.J (r-1))) :
    (∀ p ∈ Ioo (0:ℝ) 1, EarlyTest C R (cuts C u) dh m j p (b.A j).val) ∧
    (∀ p ∈ Ioo (0:ℝ) 1, singleLate C R (cuts C u) j p ≤ (b.D j).val) := by
  have fact := positive_fact ok
  obtain ⟨h1,h2⟩ := hj
  have hjr : j < r-1 := by omega
  have f k := fact k h1 (by omega)
  constructor
  · rcases le_or_gt j 2 with hs|hs
    · exact small j ⟨h1,hs⟩
    intro p hp
    left
    intro v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
    rcases lt_or_ge p E with h|h
    · have hvE := hv.2.trans h
      exact (f (index v)).pay (by split <;> omega) (cover v hv' hvE).cell s hv' hL hl hu hjr
        (inc ⟨hv.1,hvE⟩ ⟨hp.1,h⟩ hv.2.le) (cover p hp h) hp
    rw [(stop p hp h).2,zero_mul,zero_mul,add_zero]
    rcases lt_or_ge v E with h'|h'
    · exact (f (index v)).diag (cover v hv' h').cell s hv' hL hl hu hjr
    have h0 : eta C v = 0 := by simp [eta,(stop v hv' h').1]
    have ht : Binomial.tail (r-1) j 0 = 0 := by
      unfold Binomial.tail
      rw [Finset.sum_eq_single 0]
      · simp [Binomial.prob]
      · intro k _ hk
        simp [Binomial.prob,zero_pow hk]
      · simp
    simpa [singleM,h0,ht,Binomial.prob,zero_pow (show j ≠ 0 by omega)] using (b.A j).nn
  · intro p hp
    rcases lt_or_ge p E with h'|h'
    · exact (f (index p)).singleLate (cover p hp h') hl hu hjr h1 prop hp (nn p hp)
    apply (transferred (j := j) prop hp (nn p hp)).trans
    simpa [(stop p hp h').2] using (b.D j).nn

theorem single (hr : 5 ≤ r) (hL : 1 ≤ L) (hl : L ≤ r-1) (hu : r-1 ≤ H)
    (s : SmoothClock C dh dy m) (strict : StrictMonoOn C.h (Icc 0 1))
    (anti : AntitoneOn (eta C) (Ico 0 1)) (nn : ∀ v ∈ Ioo (0:ℝ) 1, 0 ≤ R v)
    (prop : Proposals u)
    (stop : ∀ v ∈ Ioo (0:ℝ) 1, E ≤ v → C.h v = v ∧ R v = 0)
    (inc : MonotoneOn index (Ioo 0 E))
    (cover : ∀ v ∈ Ioo (0:ℝ) 1, v < E → (tab (index v)).Covers C R dh m u v)
    (high : High C R m b.Y.val b.M.val b.P.val b.F.val)
    (zero : ∀ l p q : ℝ, 0 < l → l ≤ p → p < 1 → l ≤ q → q < 1 →
      zeroCost C dh m l p + singleLate C R (cuts C u) 0 q ≤ b.B.val)
    (small : ∀ j ∈ Icc (1:ℕ) 2, ∀ p ∈ Ioo (0:ℝ) 1,
      EarlyTest C R (cuts C u) dh m j p (b.A j).val)
    (ok : positive tab L H prec b = true) :
    ∃ α D : ℕ → ℝ, SingleTest C R (cuts C u) dh m b.B.val α D := by
  have pos := index_tests hL hl hu s nn prop stop inc cover small ok
  rw [positive,Bool.and_eq_true] at ok
  obtain ⟨hJ,hy,ht⟩ := Budget.sound (by omega : 2 ≤ r) hu ok.1
  refine truncated (J := b.J) high s (shape prop anti nn) (by omega) hy strict
    (fun p _ => by simp [cuts]) ?_ zero (fun j _ => (b.A j).nn)
    (fun j hj => (pos j hj).1) (fun j hj => (pos j hj).2) ht
  intro j hj p hp
  have h := sub_le_sub_left (C.hm (by simp) (Ioo_subset_Icc_self hp) hp.1.le) (1:ℝ)
  have hj' := hj.1
  simp [cuts,stretch,prop.high (j+1) (by omega) p hp,min_eq_right h]

end TwoColours.Cells
