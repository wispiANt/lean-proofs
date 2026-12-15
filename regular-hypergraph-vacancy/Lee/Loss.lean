module

public import Lee.Prune
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lee
open Finset

variable {α : Type} [DecidableEq α] {V : Finset α} {H : Finset (Finset α)} {q : ℕ}

/-- Exchange the two orders of summation on incident pairs. -/
lemma incidence_sum (g : LinearOn V H (q+1)) (f : α → Finset α → ℝ) :
    ∑ v ∈ V, ∑ e ∈ H.filter (v ∈ ·), f v e = ∑ e ∈ H, ∑ v ∈ e, f v e := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [← sum_filter, show V.filter (· ∈ e) = e by
    ext v; exact mem_filter.trans ⟨And.right, fun h => ⟨g.edges e he h,h⟩⟩]

def loss (H : Finset (Finset α)) (v : α) (e : Finset α) : ℝ :=
  ∑ f ∈ H.filter (v ∈ ·), (((f.erase v) ∩ e).card : ℝ)

lemma loss_nonneg (H : Finset (Finset α)) (v : α) (e : Finset α) :
    0 ≤ loss H v e := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma loss_le (g : LinearOn V H (q+1)) {e : Finset α} (he : e ∈ H) (v : α) :
    loss H v e ≤ (q : ℝ)+1 := by
  let S := H.filter (v ∈ ·)
  let B := fun f : Finset α => f.erase v ∩ e
  have hd : (S : Set (Finset α)).PairwiseDisjoint B := by
    intro a ha b hb hn
    obtain ⟨ha,hva⟩ := mem_filter.mp ha
    obtain ⟨hb,hvb⟩ := mem_filter.mp hb
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hx,ha'⟩ := mem_erase.mp (mem_inter.mp hx).1
    have hb' := (mem_erase.mp (mem_inter.mp hy).1).2
    exact hx (card_le_one_iff.mp (g.linear a ha b hb hn)
      (mem_inter.mpr ⟨ha',hb'⟩) (mem_inter.mpr ⟨hva,hvb⟩))
  have hs : S.biUnion B ⊆ e := biUnion_subset.mpr fun _ _ => inter_subset_right
  have h := card_le_card hs
  rw [card_biUnion hd,g.uniform e he] at h
  unfold loss
  exact_mod_cast h

lemma degree_drop (g : LinearOn V H (q+1)) {e : Finset α} (he : e ∈ H) {v : α}
    (hv : v ∉ e) :
    (deg (remove H e) v : ℝ) = deg H v - loss H v e := by
  have heq : (remove H e).filter (v ∈ ·) = (H.filter (v ∈ ·)).filter (Disjoint e) := by
    simp [remove,filter_filter,and_comm]
  unfold deg loss
  rw [heq, eq_sub_iff_add_eq, card_filter, Nat.cast_sum, ← sum_add_distrib]
  conv_rhs => rw [show ((H.filter (v ∈ ·)).card : ℝ) = ∑ _f ∈ H.filter (v ∈ ·), (1 : ℝ) by simp]
  apply sum_congr rfl
  intro f hf
  obtain ⟨hf,hvf⟩ := mem_filter.mp hf
  have heq : f.erase v ∩ e = f ∩ e := by
    ext x
    simp only [mem_inter, mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by rintro rfl; exact hv h.2,h.1⟩,h.2⟩⟩
  rw [heq]
  by_cases hd : Disjoint e f
  · simp [hd,disjoint_iff_inter_eq_empty.mp hd.symm]
  have hne : (f ∩ e).card ≠ 0 := fun h =>
    hd (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)).symm
  have hl := g.linear f hf e he (by rintro rfl; contradiction)
  simp [hd,show (f ∩ e).card = 1 by omega]

lemma loss_sum (H : Finset (Finset α)) (v : α) :
    ∑ e ∈ H, loss H v e =
      ∑ f ∈ H.filter (v ∈ ·), ∑ w ∈ f.erase v, (deg H w : ℝ) := by
  unfold loss deg
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm (s := f.erase v)]
  apply sum_congr rfl
  intro e _
  rw [sum_boole,show (f.erase v).filter (· ∈ e) = f.erase v ∩ e by ext; simp [and_assoc]]

def energy (V : Finset α) (H : Finset (Finset α)) (c : ℝ) :=
  ∑ v ∈ V, ((deg H v : ℝ) - c)^2

lemma loss_cross (g : LinearOn V H (q+1)) {D c : ℝ}
    (cap : ∀ v ∈ V, (deg H v : ℝ) ≤ D) (hc : 0 ≤ c) :
    q * c^2 * (∑ v ∈ V, ((deg H v : ℝ)-c)) - D * energy V H c ≤
      ∑ v ∈ V, ((deg H v : ℝ)-c) * ∑ e ∈ H, loss H v e := by
  let δ := fun v => (deg H v : ℝ)-c
  have h₁ : ∑ v ∈ V, δ v * ∑ e ∈ H, loss H v e =
      (∑ v ∈ V, δ v * (deg H v * (q*c))) +
      ∑ e ∈ H, ∑ v ∈ e, δ v * ((∑ w ∈ e, δ w) - δ v) := by
    rw [← incidence_sum g (fun v e => δ v * ((∑ w ∈ e, δ w) - δ v)), ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    have he : (deg H v : ℝ) * (q*c) = ∑ _e ∈ H.filter (v ∈ ·), (q*c) := by simp [deg]
    rw [loss_sum, he, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    rw [← sum_erase_eq_sub hv, ← mul_add]
    have hs : (e.erase v).card = q := by rw [card_erase_of_mem hv,g.uniform e he]; simp
    simp [δ,sum_sub_distrib,hs]
  have h₂ : -(D * energy V H c) ≤
      ∑ e ∈ H, ∑ v ∈ e, δ v * ((∑ w ∈ e, δ w) - δ v) := by
    have h : ∑ e ∈ H, ∑ v ∈ e, δ v ^ 2 ≤ D * energy V H c := by
      rw [← incidence_sum g (fun v _ => δ v ^ 2)]
      unfold energy
      rw [mul_sum]
      exact sum_le_sum fun v hv => by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (cap v hv) (sq_nonneg _)
    refine (neg_le_neg h).trans ?_
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro e _
    simp only [mul_sub,sum_sub_distrib,← sum_mul, ← sq]
    linarith [sq_nonneg (∑ v ∈ e, δ v)]
  rw [h₁,sub_eq_add_neg]
  refine add_le_add ?_ h₂
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  unfold δ
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hc)
    (sq_nonneg ((deg H v : ℝ)-c))]

lemma loss_total (g : LinearOn V H (q+1)) {D : ℝ}
    (cap : ∀ v ∈ V, (deg H v : ℝ) ≤ D) :
    ∑ v ∈ V, ∑ e ∈ H, loss H v e ≤ H.card * (((q : ℝ)+1) * (q*D)) := by
  simp_rw [loss_sum]
  rw [incidence_sum g (fun v f => ∑ w ∈ f.erase v, (deg H w : ℝ))]
  refine le_trans (sum_le_card_nsmul _ _ (((q : ℝ)+1) * (q*D)) ?_) (by rw [nsmul_eq_mul])
  intro e he
  refine le_trans (sum_le_card_nsmul _ _ (q*D) ?_) (by rw [nsmul_eq_mul,g.uniform e he]; simp)
  intro v hv
  refine le_trans (sum_le_card_nsmul _ _ D (fun w hw => cap w
    (g.edges e he (mem_erase.mp hw).2))) ?_
  rw [nsmul_eq_mul,card_erase_of_mem hv,g.uniform e he]
  simp

def offset (V : Finset α) (H : Finset (Finset α)) (c : ℝ) :=
  ∑ v ∈ V, ((deg H v : ℝ) - c)

lemma energy_sum (g : LinearOn V H (q+1)) {D c b : ℝ}
    (cap : ∀ v ∈ V, (deg H v : ℝ) ≤ D) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    ∑ e ∈ H, energy (V \ e) (remove H e) (c-b) ≤
    H.card * (energy V H c + V.card * b^2 + ((q : ℝ)+1)^2 * (q*D)) +
      2 * ((b * H.card - q*c^2) * offset V H c + D * energy V H c) := by
  let δ := fun v => (deg H v : ℝ)-c
  let k := (q : ℝ) + 1
  let f := fun v e => δ v ^ 2 + b^2 + 2*b*δ v - 2*δ v*loss H v e + k*loss H v e
  have h : ∑ e ∈ H, energy (V \ e) (remove H e) (c-b) ≤ ∑ e ∈ H, ∑ v ∈ V, f v e := by
    apply sum_le_sum
    intro e he
    have hu (v : α) : (δ v + b - loss H v e)^2 ≤ f v e := by
      have hl := loss_nonneg H v e
      unfold f k
      linarith only [mul_le_mul_of_nonneg_left (loss_le g he v) hl, mul_nonneg hb hl]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := V) (t := e))
      (f := fun v => f v e) (fun v _ _ => (sq_nonneg _).trans (hu v)))
    apply sum_le_sum
    intro v hv
    rw [degree_drop g he (mem_sdiff.mp hv).2]
    exact le_trans (le_of_eq (by unfold δ; ring)) (hu v)
  refine h.trans ?_
  rw [sum_comm]
  unfold f
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, mul_assoc]
  have hl := mul_le_mul_of_nonneg_left (loss_total g cap) (show 0 ≤ k by unfold k; positivity)
  have hc' := loss_cross g cap hc
  unfold k δ energy offset at *
  linarith only [hl,hc']

end Lee
