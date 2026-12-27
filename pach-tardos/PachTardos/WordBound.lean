module

public import PachTardos.Compress

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}

def value (A B : Row b) : ℝ := (A.card : ℝ) * B.card

@[simp] lemma value_compress :
    value (compress z i a A) (compress z i a B) = value A B := by simp [value]

lemma lift_value (hb : valid b) (z : Word b) (C D : Family n) :
    value (lift z C) (lift z D) = Q b ^ 2 * (mass (prob b) C * mass (prob b) D) := by
  rw [value,card_lift hb.2,card_lift hb.2]; ring

lemma reduction (hb : valid b) (hs : Stable z A) (h : agree t A B)
    {v : ℝ} (hv : 0 < v)
    (hm : ∀ C D, cross t C D → mass (prob b) C * mass (prob b) D ≤ v) :
    value A B ≤ Q b ^ 2 * v ∧
    (value A B = Q b ^ 2 * v →
      A = lift z (records z A) ∧ B = lift z (records z B) ∧
      mass (prob b) (records z A) * mass (prob b) (records z B) = v) := by
  have hq := pow_pos (q_pos hb.2) 2
  have hc := hm _ _ (records_cross hs h)
  have h1 : (A.card : ℝ) ≤ (lift z (records z A)).card := by exact_mod_cast card_le_card sub_lift
  have h2 : (B.card : ℝ) ≤ (lift z (records z B)).card := by exact_mod_cast card_le_card sub_lift
  have he : value A B ≤ value (lift z (records z A)) (lift z (records z B)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have hu := mul_le_mul_of_nonneg_left hc hq.le
  rw [← lift_value hb z] at hu
  refine ⟨he.trans hu,fun eq => ?_⟩
  have hp : 0 < value A B := eq.symm ▸ mul_pos hq hv
  have ha : 0 < (A.card : ℝ) := pos_of_mul_pos_left hp (Nat.cast_nonneg _)
  have hd : 0 < (B.card : ℝ) := pos_of_mul_pos_right hp (Nat.cast_nonneg _)
  have e := le_antisymm hu (eq.ge.trans he)
  refine ⟨eq_of_subset_of_card_le sub_lift ?_,eq_of_subset_of_card_le sub_lift ?_,?_⟩
  · have hh := le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left h2 (ha.le.trans h1)).trans (e.trans eq.symm).le) hd
    exact_mod_cast hh
  · have hh := le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right h1 (hd.le.trans h2)).trans (e.trans eq.symm).le) ha
    exact_mod_cast hh
  · rw [lift_value hb] at e
    exact mul_left_cancel₀ hq.ne' e

lemma pair_pos (hb : valid b) (ht : t ≤ m) (hm : m ≤ n) :
    0 < P (prob b) t m := by
  let z := center hb.2
  have hh (r) : 0 < ((ball (first n m) z r).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (ball (first n m) z r).Nonempty from
      ⟨z,by simp [ball,dist]⟩)
  have he := (ball_pair hb ht hm (first_best (prob_capped hb).1 hm) z).2
  exact pos_of_mul_pos_right (he ▸ mul_pos (hh (lo t m)) (hh (hi t m)) :
    0 < Q b ^ 2 * P (prob b) t m) (sq_nonneg _)

lemma bound (hb : valid b) (ht : 2 ≤ t) (hw : winsPair (prob b) t m)
    (h : agree t A B) : value A B ≤ Q b ^ 2 * P (prob b) t m := by
  refine W.induction (center hb.2) (fun X Y => value X Y ≤ _) ?_ ?_ h
  · intro X Y hc hs _
    have hh := ((twoFamilies_proof b t hb ht (hw.1.trans hw.2.1)).2 m hw).1
    exact (reduction hb hs hc (pair_pos hb hw.1 hw.2.1)
      (fun C D hcd => hh.2 ⟨C,D,hcd,rfl⟩)).1
  · intro X Y _ i a _ ih
    simpa only [value_compress] using ih

theorem greatest (hb : valid b) (ht : 2 ≤ t) (hw : winsPair (prob b) t m) :
    IsGreatest {u : ℝ | ∃ A B : Row b, agree t A B ∧ (A.card : ℝ)*B.card = u}
      (Q b ^ 2 * P (prob b) t m) := by
  refine ⟨⟨_,_,ball_pair hb hw.1 hw.2.1 (first_best (prob_capped hb).1 hw.2.1)
    (center hb.2)⟩,?_⟩
  rintro u ⟨X,Y,h,rfl⟩
  exact bound hb ht hw h

theorem stable_balls (hb : valid b) (ht : 2 ≤ t) (hw : winsPair (prob b) t m)
    (h : agree t A B) (hs : Stable z A) (he : value A B = Q b ^ 2 * P (prob b) t m) :
    ∃ k I, winsPair (prob b) t k ∧ best (prob b) I k ∧
      either A B (ball I z (lo t k)) (ball I z (hi t k)) := by
  obtain ⟨hh,heq⟩ := (twoFamilies_proof b t hb ht (hw.1.trans hw.2.1)).2 m hw
  obtain ⟨ha,hd,hv⟩ := (reduction hb hs h (pair_pos hb hw.1 hw.2.1)
    (fun C D hcd => hh.2 ⟨C,D,hcd,rfl⟩)).2 he
  obtain ⟨k,J,hk,hJ,hh'⟩ := (heq _ _).mp ⟨records_cross hs h,hv⟩
  refine ⟨k,J,hk,hJ,?_⟩
  rw [ball_eq,ball_eq,ha,hd]
  rcases hh' with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact .inl ⟨congrArg _ hx,congrArg _ hy⟩
  · exact .inr ⟨congrArg _ hx,congrArg _ hy⟩
end PT.W
