module

public import PachTardos.Kernels

@[expose] public section

/-! Section traffic in the projection lemma of §3. C and L are families
on adjacent ranks. Their structural hypotheses are not needed for traffic. -/
noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ} {w : α → ℝ}
  {C L : Finset (Finset α)}

def weight (w : α → ℝ) (C : Finset (Finset α)) := ∑ E ∈ C, wt w E

def missDown (w : α → ℝ) (I : Finset α) (k : ℕ) (L : Finset (Finset α)) (E : Finset α) :=
  ∑ x ∈ E, if E.erase x ∈ L then 0 else down w I k E x

def missUp (w : α → ℝ) (I : Finset α) (k : ℕ) (C : Finset (Finset α)) (T : Finset α) :=
  ∑ x ∈ I \ T, if insert x T ∈ C then 0 else up w I k T x

def R (w : α → ℝ) (I : Finset α) (k : ℕ) (C L : Finset (Finset α)) :=
  ∑ E ∈ C, wt w E * missDown w I k L E
def S₀ (w : α → ℝ) (I : Finset α) (k : ℕ) (C L : Finset (Finset α)) :=
  ∑ T ∈ L, wt w T * missUp w I k C T

omit [DecidableEq α] in
lemma split_one {D : Finset α} {p : α → ℝ} (hp : ∑ x ∈ D, p x = 1)
    (P : α → Prop) [DecidablePred P] :
    1 - (∑ x ∈ D, if P x then 0 else p x) = ∑ x ∈ D, if P x then p x else 0 := by
  rw [← hp, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

theorem traffic (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k < I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hl : L ⊆ I.powersetCard k) :
    (weight w C - R w I k C L) / total w I (k+1) =
    (weight w L - S₀ w I k C L) / total w I k := by
  let f := fun (T : Finset α) (x : α) => if T ∈ L ∧ insert x T ∈ C then (1 : ℝ) else 0
  have both := balance hw hk f
  refine Eq.trans ?_ (both.trans ?_)
  · congr 1
    unfold weight R
    rw [← sum_sub_distrib, ← sum_subset hc (f := fun E => wt w E *
      ∑ x ∈ E, down w I k E x * f (E.erase x) x) (by
        intro E _ hE
        apply mul_eq_zero_of_right
        exact sum_eq_zero fun x hx => by simp [f, insert_erase hx,hE])]
    refine sum_congr rfl fun E hE => ?_
    rw [← mul_one_sub, missDown, split_one (down_one hw (hc hE))]
    congr 1
    exact sum_congr rfl fun x hx => by simp [f, insert_erase hx,hE]
  · congr 1
    unfold weight S₀
    rw [← sum_sub_distrib, ← sum_subset hl (f := fun T => wt w T *
      ∑ x ∈ I \ T, up w I k T x * f T x) (by
        intro T _ hT
        simp [f,hT])]
    refine sum_congr rfl fun T hT => ?_
    rw [← mul_one_sub, missUp, split_one (up_one hw hk (hl hT))]
    congr 1
    exact sum_congr rfl fun x _ => by simp [f,hT]

theorem traffic_range (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k < I.card)
    (hl : L ⊆ I.powersetCard k) :
    0 ≤ weight w L - S₀ w I k C L ∧ weight w L - S₀ w I k C L ≤ total w I k := by
  constructor
  · unfold weight S₀
    rw [← sum_sub_distrib]
    refine sum_nonneg fun T hT => ?_
    rw [← mul_one_sub, missUp, split_one (up_one hw hk (hl hT))]
    refine mul_nonneg (wt_pos hw (mem_powersetCard.mp (hl hT)).1).le (sum_nonneg ?_)
    intro x hx
    split
    · exact (up_pos hw (hl hT) hx).le
    · exact le_rfl
  · apply le_trans (sub_le_self _ ?_)
    · exact sum_le_sum_of_subset_of_nonneg hl fun T h _ =>
        (wt_pos hw (mem_powersetCard.mp h).1).le
    refine sum_nonneg fun T hT =>
      mul_nonneg (wt_pos hw (mem_powersetCard.mp (hl hT)).1).le (sum_nonneg ?_)
    intro x hx
    split
    · exact le_rfl
    · exact (up_pos hw (hl hT) hx).le

lemma projection_scalar {u v c l r s a : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : (c-r)/u = (l-s)/v) (hr : r ≤ a*s) (hs : 0 ≤ l-s) (hb : l-s ≤ v) :
    c - a*l ≤ max 0 (u - a*v) := by
  have h := (div_eq_div_iff hu.ne' hv.ne').mp ht
  apply le_of_mul_le_mul_right _ hv
  rcases le_total u (a*v) with h' | h'
  · rw [max_eq_left (sub_nonpos.mpr h')]
    nlinarith only [h, mul_le_mul_of_nonneg_right hr hv.le,
      mul_le_mul_of_nonneg_right h' hs]
  · rw [max_eq_right (sub_nonneg.mpr h')]
    nlinarith only [h, mul_le_mul_of_nonneg_right hr hv.le,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h')]

theorem projection_of_loss (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k < I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hl : L ⊆ I.powersetCard k)
    {a : ℝ} (hr : R w I k C L ≤ a * S₀ w I k C L) :
    weight w C - a * weight w L ≤ max 0 (total w I (k+1) - a * total w I k) := by
  obtain ⟨hs,hb⟩ := traffic_range (C := C) hw hk hl
  exact projection_scalar (total_pos hw hk) (total_pos hw hk.le)
    (traffic hw hk hc hl) hr hs hb
end PT.Rank
