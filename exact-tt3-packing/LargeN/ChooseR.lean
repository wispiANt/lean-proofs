module

public import LargeN.ChooseW

@[expose] public section

/-! # Step 3, the choice of `R` for fixed `W` -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-- The vertices with `2 ^ j ≤ d_s(v) < 2 ^ (j + 1)`. -/
def wrD (adj : V → V → Prop) (U : Finset V) (s : Bool) (j : ℕ) (v : V) : Prop :=
  2 ^ j ≤ #(nb adj U s v) ∧ #(nb adj U s v) < 2 ^ (j + 1)

lemma nb_sub (adj : V → V → Prop) (U : Finset V) (s : Bool) (v : V) : nb adj U s v ⊆ U := by
  unfold nb; split_ifs <;> exact filter_subset _ _

lemma nb_inter {adj : V → V → Prop} {U W : Finset V} (h : W ⊆ U) (s : Bool) (v : V) :
    nb adj U s v ∩ W = nb adj W s v := by
  unfold nb; split_ifs <;> (ext w; simp only [mem_inter, mem_filter]; have := @h w; tauto)

lemma wr_card4 {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : k ≤ 9 * m ^ 4) : k ≤ m ^ 6 := by
  refine hk.trans ?_
  calc 9 * m ^ 4 = 3 ^ 2 * m ^ 4 := by norm_num
    _ ≤ m ^ 2 * m ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)
    _ = m ^ 6 := by ring

lemma wr_stageR {m₀ : ℕ} (h1 : WRc1 m₀) (h2 : WRc2 m₀) {adj : V → V → Prop} {U W : Finset V}
    {G : V → V → Prop} {x : Finset V → ℝ} {B : ℝ} (ht : IsTour adj) (hWU : W ⊆ U)
    (hx : XOK adj U G x ((#U : ℝ) ^ (1 / 8 : ℝ)) B) (hG : ∀ x y, G x y → x ∈ U ∧ y ∈ U ∧ x ≠ y)
    (hm : m₀ ≤ #U) (hm3 : 3 ≤ #U)
    (F : Fin 4 → Bool → V → V → Finset V) (hF : ∀ i s v w, F i s v w ⊆ {y ∈ W | G v y}) :
    ∃ R : V → V → Prop, (∀ v w, R v w → v ∈ U \ W ∧ w ∈ W ∧ G v w) ∧
      (∀ i s, ∀ v ∈ U \ W, ∀ w ∈ U,
        |(#{y ∈ F i s v w | R v y} : ℝ) - rr #U * #(F i s v w)| ≤ (#U : ℝ) ^ (-(1 / 10) : ℝ) *
          rr #U * max (#(F i s v w) : ℝ) ((#U : ℝ) ^ (2 / 5 : ℝ))) ∧
      (∀ s, ∀ v ∈ U \ W, ∀ v' ∈ U \ W, v ≠ v' → ∀ u ∈ U,
        |(#{w ∈ nb adj W s u | R v w ∧ R v' w} : ℝ) -
            rr #U ^ 2 * #{w ∈ nb adj W s u | G v w ∧ G v' w}| ≤ (#U : ℝ) ^ (-(1 / 10) : ℝ) *
          rr #U ^ 2 * max (#{w ∈ nb adj W s u | G v w ∧ G v' w} : ℝ) ((#U : ℝ) ^ (2 / 5 : ℝ))) ∧
      (∀ s, ∀ j < #U, ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
        |(#{v ∈ U \ W | wrD adj U s j v ∧ R v w ∧ R v w'} : ℝ) -
            rr #U ^ 2 * #{v ∈ U \ W | wrD adj U s j v ∧ G v w ∧ G v w'}| ≤
          (#U : ℝ) ^ (-(1 / 10) : ℝ) * rr #U ^ 2 *
          max (#{v ∈ U \ W | wrD adj U s j v ∧ G v w ∧ G v w'} : ℝ) ((#U : ℝ) ^ (2 / 5 : ℝ))) ∧
      (∀ u ∈ U \ W, ∀ v ∈ U \ W, G u v → |∑ w ∈ W with ¬ R u w ∧ ¬ R v w, x {u, v, w} -
        (1 - rr #U) ^ 2 * ∑ w ∈ W, x {u, v, w}| ≤ (#U : ℝ) ^ (-(1 / 20) : ℝ)) ∧
      ∀ u ∈ U \ W, ∀ v ∈ W, G u v → |∑ w ∈ U \ W with ¬ R w v, x {u, v, w} -
        (1 - rr #U) * ∑ w ∈ U \ W, x {u, v, w}| ≤ (#U : ℝ) ^ (-(1 / 20) : ℝ) := by
  obtain ⟨-, -, r0, r1, -⟩ := wr_rho (m := #U) (by omega)
  set S : Finset (V × V) := {q ∈ (U \ W) ×ˢ W | G q.1 q.2} with hS
  have mS : ∀ v w, (v, w) ∈ S ↔ (v ∈ U \ W ∧ w ∈ W) ∧ G v w := fun v w => by
    rw [hS, mem_filter, mem_product]
  have cW : #W ≤ #U := card_le_card hWU
  have cUW : #(U \ W) ≤ #U := card_le_card sdiff_subset
  have supp : ∀ u v w, x {u, v, w} ≠ 0 → u ≠ v → v ≠ w ∧ u ≠ w ∧ G u w ∧ G v w := by
    intro u v w h n
    obtain ⟨-, t, g⟩ := hx.supp _ h
    have h3 := ht.card_tr t
    have vw : v ≠ w := by
      rintro rfl
      have : ({u, v, v} : Finset V) = {u, v} := by ext; simp
      rw [this] at h3; have := card_le_two (a := u) (b := v); omega
    have uw : u ≠ w := by
      rintro rfl
      have : ({u, v, u} : Finset V) = {u, v} := by ext; simp; tauto
      rw [this] at h3; have := card_le_two (a := u) (b := v); omega
    exact ⟨vw, uw, g u (by simp) w (by simp) uw, g v (by simp) w (by simp) vw⟩
  have sum_le : ∀ u v, G u v → ∀ X ⊆ U, ∑ w ∈ X with x {u, v, w} ≠ 0, x {u, v, w} ≤ 1 := by
    intro u v g X hX
    obtain ⟨a, b, c⟩ := hG _ _ g
    calc _ ≤ ∑ w ∈ U, x {u, v, w} := sum_le_sum_of_subset_of_nonneg
          ((filter_subset _ _).trans hX) fun _ _ _ => (hx.bd _).1
      _ ≤ 1 := by rw [wr_ld ht hx a b c]; exact hx.load _ _ g
  have a1 := h1 (V × V) V (Fin 4 × Bool × V × V) S (rr #U) #U (univ ×ˢ univ ×ˢ (U \ W) ×ˢ U)
    (fun A => F A.1 A.2.1 A.2.2.1 A.2.2.2) (fun A b => {(A.2.2.1, b)}) 1 hm le_rfl r1
    (wr_card4 hm3 (by
      simp only [card_product, card_univ, Fintype.card_fin, Fintype.card_bool]
      have : #(U \ W) * #U ≤ #U * #U := Nat.mul_le_mul_right _ cUW
      have : #U ^ 2 ≤ #U ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      nlinarith))
    (fun A hA b hb => by
      simp only [mem_product, mem_univ, true_and] at hA
      have := hF _ _ _ _ hb
      rw [mem_filter] at this
      rw [singleton_subset_iff, mS]; exact ⟨⟨hA.1, this.1⟩, this.2⟩)
    (fun A _ b _ b' _ n => disjoint_singleton.2 fun e => n (Prod.ext_iff.1 e).2) (by norm_num)
    (fun _ _ _ _ => card_singleton _)
  have a2 := h1 (V × V) V (Bool × V × V × V) S (rr #U) #U
    {A ∈ univ ×ˢ (U \ W) ×ˢ (U \ W) ×ˢ U | A.2.1 ≠ A.2.2.1}
    (fun A => {w ∈ nb adj W A.1 A.2.2.2 | G A.2.1 w ∧ G A.2.2.1 w})
    (fun A b => {(A.2.1, b), (A.2.2.1, b)}) 2 hm le_rfl r1
    (wr_card4 hm3 ((card_filter_le _ _).trans (by
      simp only [card_product, card_univ, Fintype.card_bool]
      calc _ ≤ 2 * (#U * (#U * #U)) := by gcongr
        _ = 2 * #U ^ 3 := by ring
        _ ≤ 9 * #U ^ 4 := Nat.mul_le_mul (by norm_num)
          (Nat.pow_le_pow_right (by omega) (by norm_num)))))
    (fun A hA b hb => by
      simp only [mem_filter, mem_product, mem_univ, true_and] at hA hb
      have := nb_sub _ _ _ _ hb.1
      simp only [insert_subset_iff, singleton_subset_iff, mS]; tauto)
    (fun A _ b _ b' _ n => by simp [n, Ne.symm n]) le_rfl
    (fun A hA b _ => card_pair fun e => (mem_filter.1 hA).2 (Prod.ext_iff.1 e).1)
  have a3 := h1 (V × V) V (Bool × ℕ × V × V) S (rr #U) #U
    {A ∈ univ ×ˢ range #U ×ˢ W ×ˢ W | A.2.2.1 ≠ A.2.2.2}
    (fun A => {v ∈ U \ W | wrD adj U A.1 A.2.1 v ∧ G v A.2.2.1 ∧ G v A.2.2.2})
    (fun A b => {(b, A.2.2.1), (b, A.2.2.2)}) 2 hm le_rfl r1
    (wr_card4 hm3 ((card_filter_le _ _).trans (by
      simp only [card_product, card_univ, Fintype.card_bool, card_range]
      calc _ ≤ 2 * (#U * (#U * #U)) := by gcongr
        _ = 2 * #U ^ 3 := by ring
        _ ≤ 9 * #U ^ 4 := Nat.mul_le_mul (by norm_num)
          (Nat.pow_le_pow_right (by omega) (by norm_num)))))
    (fun A hA b hb => by
      simp only [mem_filter, mem_product, mem_univ, true_and] at hA hb
      simp only [insert_subset_iff, singleton_subset_iff, mS]
      exact ⟨⟨⟨hb.1, hA.1.2.1⟩, hb.2.2.1⟩, ⟨hb.1, hA.1.2.2⟩, hb.2.2.2⟩)
    (fun A _ b _ b' _ n => by simp [n, Ne.symm n]) le_rfl
    (fun A hA b _ => card_pair fun e => (mem_filter.1 hA).2 (Prod.ext_iff.1 e).2)
  have a4 := h2 (V × V) V (V × V) S (rr #U) #U {q ∈ (U \ W) ×ˢ (U \ W) | G q.1 q.2}
    (fun A => {w ∈ W | x {A.1, A.2, w} ≠ 0}) (fun A b => {(A.1, b), (A.2, b)}) 2
    (fun A w => x {A.1, A.2, w}) hm le_rfl r1
    ((card_filter_le _ _).trans (by
      rw [card_product]
      calc _ ≤ #U * #U := by gcongr
        _ = #U ^ 2 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)))
    (fun A hA b hb => by
      simp only [mem_filter, mem_product] at hA hb
      have := supp _ _ _ hb.2 (hG _ _ hA.2).2.2
      simp only [insert_subset_iff, singleton_subset_iff, mS]; tauto)
    (fun A _ b _ b' _ n => by simp [n, Ne.symm n])
    (fun A hA b _ => card_pair fun e => (hG _ _ (mem_filter.1 hA).2).2.2 (Prod.ext_iff.1 e).1)
    (fun A _ b _ => hx.bd _) (fun A hA => sum_le _ _ (mem_filter.1 hA).2 _ hWU)
  have a5 := h2 (V × V) V (V × V) S (rr #U) #U {q ∈ (U \ W) ×ˢ W | G q.1 q.2}
    (fun A => {w ∈ U \ W | x {A.1, A.2, w} ≠ 0}) (fun A b => {(b, A.2)}) 1
    (fun A w => x {A.1, A.2, w}) hm le_rfl r1
    ((card_filter_le _ _).trans (by
      rw [card_product]
      calc _ ≤ #U * #U := by gcongr
        _ = #U ^ 2 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)))
    (fun A hA b hb => by
      simp only [mem_filter, mem_product] at hA hb
      have := hx.supp _ hb.2
      have h' := supp _ _ _ hb.2 (hG _ _ hA.2).2.2
      simp only [singleton_subset_iff, mS]
      exact ⟨⟨hb.1, hA.1.2⟩, this.2.2 b (by simp) A.2 (by simp) h'.1.symm⟩)
    (fun A _ b _ b' _ n => by simp [n, Ne.symm n])
    (fun A hA b _ => card_singleton _)
    (fun A _ b _ => hx.bd _) (fun A hA => sum_le _ _ (mem_filter.1 hA).2 _ sdiff_subset)
  obtain ⟨R, hR, h⟩ := wr_pick r0.le r1 [(_, 1 / 8), (_, 1 / 8), (_, 1 / 8), (_, 1 / 8), (_, 1 / 8)]
    (by
      intro E' hE'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE'
      rcases hE' with rfl | rfl | rfl | rfl | rfl
      exacts [a1, a2, a3, a4, a5]) (by norm_num)
  clear a1 a2 a3 a4 a5
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨b1, b2, b3, b4, b5⟩ := h
  obtain ⟨R', hR'⟩ : ∃ R' : V → V → Prop, ∀ v w, (v, w) ∈ R ↔ R' v w :=
    ⟨fun v w => (v, w) ∈ R, fun _ _ => Iff.rfl⟩
  have RG : ∀ v w, R' v w → (v ∈ U \ W ∧ w ∈ W) ∧ G v w :=
    fun v w h => (mS v w).1 (hR ((hR' v w).2 h))
  refine ⟨R', fun v w h => ⟨(RG v w h).1.1, (RG v w h).1.2, (RG v w h).2⟩,
    fun i s v hv w hw => ?_, fun s v hv v' hv' n u hu => ?_, fun s j hj w hw w' hw' n => ?_,
    fun u hu v hv g => ?_, fun u hu v hv g => ?_⟩
  · have := b1 (i, s, v, w) (by simp only [mem_product, mem_univ, true_and]; exact ⟨hv, hw⟩)
    simpa only [singleton_subset_iff, pow_one, hR'] using this
  · have := b2 (s, v, v', u)
      (by simp only [mem_filter, mem_product, mem_univ, true_and]; exact ⟨⟨hv, hv', hu⟩, n⟩)
    have e : {w ∈ nb adj W s u | R' v w ∧ R' v' w} =
        {b ∈ {w ∈ nb adj W s u | G v w ∧ G v' w} | ({(v, b), (v', b)} : Finset (V × V)) ⊆ R} := by
      ext w; simp only [mem_filter, insert_subset_iff, singleton_subset_iff, hR']
      have := RG v w; have := RG v' w; tauto
    rw [e]; convert this
  · have := b3 (s, j, w, w')
      (by simp only [mem_filter, mem_product, mem_univ, true_and, mem_range]
          exact ⟨⟨hj, hw, hw'⟩, n⟩)
    have e : {v ∈ U \ W | wrD adj U s j v ∧ R' v w ∧ R' v w'} =
        {b ∈ {v ∈ U \ W | wrD adj U s j v ∧ G v w ∧ G v w'} |
          ({(b, w), (b, w')} : Finset (V × V)) ⊆ R} := by
      ext v; simp only [mem_filter, insert_subset_iff, singleton_subset_iff, hR']
      have := RG v w; have := RG v w'; tauto
    rw [e]; convert this
  · have := b4 (u, v) (by rw [mem_filter, mem_product]; exact ⟨⟨hu, hv⟩, g⟩)
    simp only [disjoint_insert_left, disjoint_singleton_left, hR'] at this
    rw [sum_filter_ne_zero, filter_comm, sum_filter_ne_zero] at this
    exact this
  · have := b5 (u, v) (by rw [mem_filter, mem_product]; exact ⟨⟨hu, hv⟩, g⟩)
    simp only [disjoint_singleton_left, pow_one, hR'] at this
    rw [sum_filter_ne_zero, filter_comm, sum_filter_ne_zero] at this
    exact this

end LargeN
