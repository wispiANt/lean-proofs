module

public import GeneralPosition.Tail

@[expose] public section

open Finset
namespace Cascade.Scalar
noncomputable section
variable {ι : Type} [Fintype ι] (r : ι → ℕ) (q : ℕ)

def low (i : ℕ) := univ.filter fun j => i ≤ r j ∧ r j ≤ q

@[simp] theorem mem_low {j : ι} {i : ℕ} :
    j ∈ low r q i ↔ i ≤ r j ∧ r j ≤ q := by simp [low]

theorem low_split {M : Type} [AddCommMonoid M] (i : ℕ) (w : ℕ → M) :
    ∑ j ∈ low r q i, w (r j) =
      ((low r q i).filter fun j => r j = i).card • w i +
      ∑ j ∈ low r q (i+1), w (r j) := by
  classical
  rw [← sum_filter_add_sum_filter_not (low r q i) (fun j => r j = i),
    show ((low r q i).filter fun j => ¬ r j = i) = low r q (i+1) by ext; simp; omega]
  congr 1
  rw [← sum_const]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

structure Ideal (v : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ v i
  eq : ∀ i, 1 ≤ i → i ≤ q → v i ^ 2 = i * ∑ j ∈ low r q i, v (r j)
  pos : ∀ j ∈ low r q 1, 0 < v (r j)

theorem ideal_exists : ∃ v, Ideal r q v := by
  classical
  let P := fun m : ℕ => ∃ v : ℕ → ℝ, (∀ i, 0 ≤ v i) ∧
    (∀ i, m ≤ i → i ≤ q → v i ^ 2 = i * ∑ j ∈ low r q i, v (r j)) ∧
    ∀ j ∈ low r q m, 0 < v (r j)
  suffices P 1 by obtain ⟨v,hn,he,hp⟩ := this; exact ⟨v,hn,he,hp⟩
  apply Nat.decreasingInduction' (motive := P) (n := q+1) _ (by omega)
  · exact ⟨fun _ => 0,fun _ => le_rfl,by intro i h h'; omega,
      by intro j hj; simp at hj; omega⟩
  intro i hq hi ih
  obtain ⟨v,hn,he,hp⟩ := ih
  let D := (low r q i).filter fun j => r j = i
  let a := (i:ℝ)*D.card
  let b := (i:ℝ)*∑ j ∈ low r q (i+1), v (r j)
  have hb : 0 ≤ b := mul_nonneg (by positivity) (sum_nonneg fun _ _ => hn _)
  let x := (a + Real.sqrt (a^2+4*b))/2
  have ha : 0 ≤ a := by unfold a; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  let w := Function.update v i x
  have hw (l) (hl : i < l) : ∑ j ∈ low r q l, w (r j) = ∑ j ∈ low r q l, v (r j) := by
    apply sum_congr rfl
    intro j hj
    exact Function.update_of_ne (ne_of_gt (hl.trans_le (mem_low r q |>.mp hj).1)) _ _
  refine ⟨w,?_,?_,?_⟩
  · intro l
    by_cases h : l = i <;> simp [w,h,hn,hx]
  · intro l hl hlq
    rcases hl.eq_or_lt with rfl|h
    · rw [low_split,hw _ (by omega),show w _ = _ from Function.update_self ..,nsmul_eq_mul]
      have hs := Real.sq_sqrt (show 0 ≤ a^2+4*b by positivity)
      change x^2 = _ * ((D.card:ℝ)*x + _)
      unfold x
      unfold a b at *
      nlinarith only [hs]
    rw [hw l h,show w l = v l from Function.update_of_ne h.ne' _ _]
    exact he l h hlq
  intro j hj
  rcases ((mem_low r q).mp hj).1.eq_or_lt with h|h
  · have hd : 0 < D.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,h.symm⟩⟩
    have ha : 0 < a := by unfold a; positivity
    rw [← h,show w i = x from Function.update_self ..]
    unfold x
    positivity
  rw [show w (r j) = v (r j) from Function.update_of_ne h.ne' _ _]
  exact hp _ ((mem_low r q).mpr ⟨h,(mem_low r q |>.mp hj).2⟩)

variable {q r} {v : ℕ → ℝ}

theorem Ideal.ratio (h : Ideal r q v) {i j} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ q) :
    (i:ℝ) * v j ^ 2 ≤ j * v i ^ 2 := by
  have hs : low r q j ⊆ low r q i := fun l hl =>
    (mem_low r q).mpr ⟨hij.trans ((mem_low r q).mp hl).1,((mem_low r q).mp hl).2⟩
  rw [h.eq i hi (hij.trans hj),h.eq j (hi.trans hij) hj,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => h.nn _)) (by positivity)) (by positivity)

theorem Ideal.maximum (h : Ideal r q v) (hn : (low r q 1).Nonempty) :
    ∃ a ∈ low r q 1, ∀ i, 1 ≤ i → i ≤ q → v i ≤ v (r a) := by
  classical
  obtain ⟨a,ha,hm⟩ := (low r q 1).exists_max_image (fun j => v (r j)) hn
  refine ⟨a,ha,fun i hi hq => ?_⟩
  by_cases hne : (low r q i).Nonempty
  · obtain ⟨j,hj,hl⟩ := (low r q i).exists_min_image r hne
    obtain ⟨hij,hjq⟩ := (mem_low r q).mp hj
    have he : low r q i = low r q (r j) := by
      ext z
      constructor
      · exact fun hz => (mem_low r q).mpr ⟨hl _ hz,((mem_low r q).mp hz).2⟩
      exact fun hz => (mem_low r q).mpr
        ⟨hij.trans ((mem_low r q).mp hz).1,((mem_low r q).mp hz).2⟩
    apply le_trans _ (hm j ((mem_low r q).mpr ⟨hi.trans hij,hjq⟩))
    have hs : v i ^ 2 ≤ v (r j) ^ 2 := by
      rw [h.eq i hi hq,he,h.eq _ (hi.trans hij) hjq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (sum_nonneg fun _ _ => h.nn _)
    exact le_of_sq_le_sq hs (h.nn _)
  have hz := h.eq i hi hq
  rw [not_nonempty_iff_eq_empty.mp hne,sum_empty,mul_zero] at hz
  exact (sq_eq_zero_iff.mp hz).trans_le (h.nn _)

theorem Ideal.mass_step (h : Ideal r q v) {i} (hi : 1 ≤ i) (hq : i+1 ≤ q) :
    let n := ((low r q i).filter fun j => r j = i).card
    v i ^ 2 = (i:ℝ)*n*v i + ((i:ℝ)/(i+1))*v (i+1) ^ 2 := by
  dsimp only
  rw [h.eq i hi (by omega),low_split,h.eq (i+1) (by omega) hq,nsmul_eq_mul]
  push_cast
  field_simp

end
end Cascade.Scalar
