module

public import Joined.Location.DownwardMesh
public import Joined.Location.LocalRankLaw

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The within-part error for the upward and downward transfers in
the precision coupling, in the original unit score convention. -/
theorem embedding_upward_centered_moment {l L k : ℕ}
    (hl : 0 < l) (hL : l ≤ L) (hk : 0 < k) (hkl : k < l)
    (v : Fin l → ℝ) (hv : Monotone v) (hV : ∑ x,v x = 0) :
    expectation (jointRows l L k) (fun z =>
      (score v z.1-score (upwardMeshScore (L := L) hl v) (embeddedRow z))^2) ≤
      14*((L-l:ℕ):ℝ)/l*((k:ℝ)/l*(∑ x,(v x)^2)) := by
  let w := refineStep hl L v
  have hL' := hl.trans_le hL
  have hw : ∑ j ∈ range (l*L), w j = 0 := by
    change (∑ j ∈ range (l*L), id (refineStep hl L v j)) = 0
    rw [refine_step_sum hl hL' v id]
    change (L:ℝ)*(∑ x,v x) = 0
    rw [hV,mul_zero]
  have h := embedding_joint_score_error hk hkl hL w (refine_step_monotone hl L v hv) hw
  dsimp only at h
  have he : sourceMeshMean (M := L) w = v := funext (source_mesh_of_step hl hL' v)
  rw [he] at h
  have hSq : ∑ j ∈ range (l*L), w j^2 = (L:ℝ)*(∑ j,(v j)^2) :=
    refine_step_sum hl hL' v (fun x => x^2)
  rw [hSq] at h
  refine h.trans_eq ?_
  rw [Nat.cast_mul]
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hn' : (0:ℝ) < L := by exact_mod_cast hL'
  field_simp

theorem embedding_downward_centered_moment {l L k : ℕ}
    (hl : 0 < l) (hL : l ≤ L) (hk : 0 < k) (hkl : k < l)
    (v : Fin L → ℝ) (hv : Monotone v) (hV : ∑ x,v x = 0) :
    expectation (jointRows l L k) (fun z =>
      (score (downwardMeshScore (l := l) (hl.trans_le hL) v) z.1-score v (embeddedRow z))^2) ≤
      14*((L-l:ℕ):ℝ)/l*((k:ℝ)/L*(∑ x,(v x)^2)) := by
  have hL' := hl.trans_le hL
  let w := refineStep hL' l v
  have hw : ∑ j ∈ range (l*L), w j = 0 := by
    change (∑ j ∈ range (l*L), id (refineStep hL' l v j)) = 0
    rw [Nat.mul_comm l L,refine_step_sum hL' hl v id]
    change (l:ℝ)*(∑ x,v x) = 0
    rw [hV,mul_zero]
  have h := embedding_joint_score_error hk hkl hL w (refine_step_monotone hL' l v hv) hw
  dsimp only at h
  have he : targetMeshMean (l := l) w = v := funext (target_mesh_of_step hl hL' v)
  rw [he] at h
  have hSq : ∑ j ∈ range (l*L), w j^2 = (l:ℝ)*(∑ j,(v j)^2) := by
    rw [Nat.mul_comm l L]
    exact refine_step_sum hL' hl v (fun x => x^2)
  rw [hSq] at h
  refine h.trans_eq ?_
  rw [Nat.cast_mul]
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hn' : (0:ℝ) < L := by exact_mod_cast hL'
  field_simp

/-- The product of the two independent uniform embedding couplings
at a fixed pair of part ranks. -/
def precisionJointRows (m' m N' N k l : ℕ) :=
  (jointRows m' m k) ×ˢ (jointRows N N' l)

def precisionAuxRow {m' m N' N : ℕ} (p : (Row m' × ↥(slice m m')) × (Row N × ↥(slice N' N))) :
    Row (m'+N') := joinParts p.1.1 (embeddedRow p.2)

def precisionOriginalRow {m' m N' N : ℕ} (p : (Row m' × ↥(slice m m')) × (Row N × ↥(slice N' N))) :
    Row (m+N) := joinParts (embeddedRow p.1) p.2.1

/-- Iterating the two finite uniform averages gives the joint mean. -/
theorem finite_product_expectation {α β : Type*} (S : Finset α) (T : Finset β) (F : α × β → ℝ) :
    expectation (S ×ˢ T) F = expectation S (fun x => expectation T (fun y => F (x,y))) := by
  unfold expectation
  rw [card_product,Nat.cast_mul,sum_product,← sum_div,div_div,mul_comm (T.card:ℝ)]

theorem finite_product_expectation_reverse {α β : Type*} (S : Finset α) (T : Finset β) (F : α × β → ℝ) :
    expectation (S ×ˢ T) F = expectation T (fun y => expectation S (fun x => F (x,y))) := by
  unfold expectation
  rw [card_product,Nat.cast_mul,sum_product,sum_comm,← sum_div,div_div]

theorem joint_rows_nonempty {L n d : ℕ} (hd : d ≤ n) (hn : n ≤ L) : (jointRows n L d).Nonempty := by
  unfold jointRows
  apply Nonempty.product
  · apply card_pos.mp
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos hd
  · apply card_pos.mp
    rw [card_attach,slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos hn

private theorem expectation_const_when_nonempty {α : Type*} {S : Finset α}
    (hS : S.Nonempty) (a : ℝ) : expectation S (fun _ => a) = a := by
  unfold expectation
  rw [sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast hS.card_ne_zero)]

private theorem finite_product_left {α β : Type*} (A : Finset α) (B : Finset β)
    (hB : B.Nonempty) (I : α → ℝ) :
    expectation (A ×ˢ B) (fun p : α × β => I p.1) = expectation A I := by
  calc
    _ = expectation A (fun x => expectation B (fun _ => I x)) :=
      finite_product_expectation A B (fun p => I p.1)
    _ = _ := by simp only [expectation_const_when_nonempty hB]

private theorem finite_product_right {α β : Type*} (A : Finset α) (B : Finset β)
    (hA : A.Nonempty) (O : β → ℝ) :
    expectation (A ×ˢ B) (fun p : α × β => O p.2) = expectation B O := by
  calc
    _ = expectation B (fun y => expectation A (fun _ => O y)) :=
      finite_product_expectation_reverse A B (fun p => O p.2)
    _ = _ := by simp only [expectation_const_when_nonempty hA]

private theorem finite_expectation_sum_two {α : Type*} (T : Finset α) (F G : α → ℝ) :
    expectation T (fun a => 2*(F a+G a)) = 2*(expectation T F+expectation T G) := by
  unfold expectation
  rw [← mul_sum,sum_add_distrib]
  ring

private theorem finite_product_sum_two {α β : Type*} (A : Finset α) (B : Finset β)
    (hA : A.Nonempty) (hB : B.Nonempty) (I : α → ℝ) (O : β → ℝ) :
    expectation (A ×ˢ B) (fun p => 2*(I p.1+O p.2)) = 2*(expectation A I+expectation B O) := by
  have h : expectation (A ×ˢ B) (fun p : α × β => 2*(I p.1+O p.2)) =
      2*(expectation (A ×ˢ B) (fun p : α × β => I p.1)+
        expectation (A ×ˢ B) (fun p : α × β => O p.2)) :=
    finite_expectation_sum_two (A ×ˢ B) (fun p => I p.1) (fun p => O p.2)
  exact h.trans
    (congrArg (fun x : ℝ => 2*x)
      (congrArg₂ (fun x y : ℝ => x+y) (finite_product_left A B hB I) (finite_product_right A B hA O)))

set_option maxHeartbeats 1500000 in
/-- The squared error of the full two-part score is bounded by the
sum of the two within-part errors. -/
theorem split_embedding_centered_moment {m' m N' N k l : ℕ} (hm' : 0 < m') (hm : m' ≤ m)
    (hN : 0 < N) (hNN : N ≤ N') (hk : 0 < k) (hkm : k < m') (hl : 0 < l) (hlN : l < N)
    (v : Fin m' → ℝ) (w : Fin N' → ℝ) (hv : Monotone v) (hw : Monotone w)
    (hV : ∑ x,v x = 0) (hW : ∑ x,w x = 0) :
    let u := upwardMeshScore (L := m) hm' v
    let z := downwardMeshScore (l := N) (hN.trans_le hNN) w
    let S := precisionJointRows m' m N' N k l
    expectation S (fun p => (score v p.1.1+score w (embeddedRow p.2)-
      (score u (embeddedRow p.1)+score z p.2.1))^2) ≤
      28*(((m-m':ℕ):ℝ)/m'*((k:ℝ)/m'*(∑ x,(v x)^2))+
        ((N'-N:ℕ):ℝ)/N*((l:ℝ)/N'*(∑ x,(w x)^2))) := by
  intro u z S
  let I (p : Row m' × ↥(slice m m')) := (score v p.1-score u (embeddedRow p))^2
  let O (p : Row N × ↥(slice N' N)) := (score z p.1-score w (embeddedRow p))^2
  let A := jointRows m' m k
  let B := jointRows N N' l
  have hA := joint_rows_nonempty hkm.le hm
  have hB := joint_rows_nonempty hlN.le hNN
  have hPt (p : (Row m' × ↥(slice m m')) × (Row N × ↥(slice N' N))) :
      (score v p.1.1+score w (embeddedRow p.2)-(score u (embeddedRow p.1)+score z p.2.1))^2 ≤
        2*(I p.1+O p.2) := by
    unfold I O
    nlinarith only [sq_nonneg ((score v p.1.1-score u (embeddedRow p.1))+
      (score z p.2.1-score w (embeddedRow p.2)))]
  have hE : expectation S (fun p => 2*(I p.1+O p.2)) =
      2*(expectation A I+expectation B O) := finite_product_sum_two A B hA hB I O
  calc
    _ ≤ expectation S (fun p => 2*(I p.1+O p.2)) := by
      unfold expectation
      exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => hPt p) (Nat.cast_nonneg _)
    _ = _ := hE
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (add_le_add (embedding_upward_centered_moment hm' hm hk hkm v hv hV)
        (embedding_downward_centered_moment hN hNN hl hlN w hw hW)) (by norm_num)).trans_eq (by ring)

end Window.Location
