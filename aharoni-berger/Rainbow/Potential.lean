module
public import Rainbow.Explicit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Rainbow
open Classical Finset Real
variable {I Y : Type}

noncomputable def cost (R : Finset I) (F : I → Finset Y) (x : ℝ) (D : Finset Y) :=
  ∑ i ∈ R, exp (x * ((D ∩ F i).card : ℝ))

noncomputable def hits (R : Finset I) (G : I → Finset Y) (D : Finset Y) :=
  R.filter fun i => (D ∩ G i).Nonempty

noncomputable def freq (B : Finset I) (G : I → Finset Y) (y : Y) :=
  (B.filter fun i => y ∈ G i).card

theorem freq_sum (B : Finset I) (G : I → Finset Y) (C : Finset Y) :
    (∑ y ∈ C, freq B G y) = ∑ i ∈ B, (C ∩ G i).card := by
  simp only [freq,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter,filter_mem_eq_inter]

theorem more_hits (R : Finset I) (G : I → Finset Y) (D : Finset Y) (y : Y) :
    (hits R G (insert y D)).card = (hits R G D).card + freq (R \ hits R G D) G y := by
  have h : hits R G D ⊆ hits R G (insert y D) := by
    intro i hi
    obtain ⟨hi,⟨z,hz⟩⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,z,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).1,
      (mem_inter.mp hz).2⟩⟩
  have eq : hits R G (insert y D) \ hits R G D =
      (R \ hits R G D).filter fun i => y ∈ G i := by
    ext i
    simp [hits,Finset.Nonempty]
    grind
  unfold freq
  rw [← eq,card_sdiff_of_subset h,Nat.add_sub_of_le (card_le_card h)]

theorem total_cost (R : Finset I) (F : I → Finset Y) (x : ℝ) (D C : Finset Y)
    (hx : 0 < x) (dis : Disjoint C D) {m : ℕ} (hm : ∀ i ∈ R, (F i).card = m) :
    (∑ y ∈ C, (cost R F x (insert y D) - cost R F x D)) ≤
      m * (exp x - 1) * cost R F x D := by
  unfold cost
  simp only [← sum_sub_distrib]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  let a := exp (x * ((D ∩ F i).card : ℝ))
  have eq (y : Y) (hy : y ∈ C) :
      exp (x * (((insert y D) ∩ F i).card : ℝ)) - exp (x * ((D ∩ F i).card : ℝ)) =
      if y ∈ F i then (exp x-1)*a else 0 := by
    split
    · next h =>
        have hn : y ∉ D ∩ F i := fun h' => disjoint_left.mp dis hy (mem_inter.mp h').1
        have he : (insert y D) ∩ F i = insert y (D ∩ F i) := by
          ext z; simp; grind
        rw [he,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add]
        unfold a
        ring
    · next h =>
        have he : (insert y D) ∩ F i = D ∩ F i := by ext z; simp; grind
        rw [he,sub_self]
  rw [sum_congr rfl eq,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (one_le_exp hx.le))
  exact_mod_cast (card_le_card (show C ∩ F i ⊆ F i from inter_subset_right)).trans_eq (hm i hi)

theorem local_score (R : Finset I) (F G : I → Finset Y) (x b : ℝ) (D C : Finset Y)
    (hx : 0 < x) (dis : Disjoint C D) {m : ℕ} (hm : ∀ i ∈ R, (F i).card = m)
    (hne : R.Nonempty)
    (opt : ∀ y ∈ C, cost R F x D / exp (b * (hits R G D).card) ≤
        cost R F x (insert y D) / exp (b * (hits R G (insert y D)).card)) :
    b * (∑ y ∈ C, (freq (R \ hits R G D) G y : ℝ)) ≤ m * (exp x-1) := by
  have pos : 0 < cost R F x D := sum_pos (fun _ _ => exp_pos _) hne
  apply le_of_mul_le_mul_right _ pos
  apply le_trans _ (total_cost R F x D C hx dis hm)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro y hy
  have h := opt y hy
  rw [div_le_div_iff₀ (exp_pos _) (exp_pos _),more_hits,Nat.cast_add,mul_add,exp_add] at h
  have hl : cost R F x D * exp (b * (freq (R \ hits R G D) G y : ℝ)) ≤
      cost R F x (insert y D) := by
    apply le_of_mul_le_mul_right _ (exp_pos (b * (hits R G D).card))
    convert h using 1
    ring
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (b * (freq (R \ hits R G D) G y : ℝ))) pos.le]

end Rainbow
