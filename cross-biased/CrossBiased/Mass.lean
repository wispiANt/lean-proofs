module

public import CrossBiased.Table

@[expose] public section

open Finset
namespace CrossBiased
variable {n d : ℕ}

theorem split_cube (U S : Point n) (hs : S ⊆ U) (p : ℝ) (F : Point n → ℝ) :
    ∑ x ∈ U.powerset, atom U.card p x.card * F x =
      ∑ a ∈ S.powerset, atom S.card p a.card *
        ∑ b ∈ (U \ S).powerset, atom (U \ S).card p b.card * F (a ∪ b) := by
  simp_rw [mul_sum]
  rw [← sum_product']
  symm
  refine sum_nbij' (fun z => z.1 ∪ z.2) (fun x => (x ∩ S,x \ S)) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_product,mem_powerset]
    exact fun _ h => union_subset (h.1.trans hs) (h.2.trans sdiff_subset)
  · simp only [mem_product,mem_powerset]
    exact fun _ h => ⟨inter_subset_right,sdiff_subset_sdiff h Subset.rfl⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_product,mem_powerset] at h
    apply Prod.ext <;> ext i <;> simp only [mem_union,mem_inter,mem_sdiff]
    all_goals
      have ha : i ∈ a → i ∈ S := @h.1 i
      have hb : i ∈ b → i ∉ S := fun hi => (mem_sdiff.mp (h.2 hi)).2
      tauto
  · intro x _
    ext i
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  · rintro ⟨a,b⟩ h
    simp only [mem_product,mem_powerset] at h
    have hd := Disjoint.mono h.1 h.2 disjoint_sdiff
    have h₁ := card_le_card h.1
    have h₂ := card_le_card h.2
    have h₃ := card_sdiff_add_card_eq_card hs
    rw [card_union_of_disjoint hd,← mul_assoc]
    congr 1
    unfold atom
    rw [mul_mul_mul_comm,← pow_add,← pow_add,show S.card-a.card+((U \ S).card-b.card)
      = U.card-(a.card+b.card) by omega]

theorem total_mass (S : Point n) (p : ℝ) :
    ∑ a ∈ S.powerset, atom S.card p a.card = 1 := by
  rw [sum_powerset_apply_card (atom S.card p)]
  simpa [atom,nsmul_eq_mul,mul_comm] using (add_pow p (1-p) S.card).symm

theorem core_mass (U S : Point n) (hs : S ⊆ U) (p : ℝ) (i : ℤ) :
    (∑ x ∈ U.powerset, atom U.card p x.card *
      (if (S.card : ℤ) - (x ∩ S).card ≤ i then (1 : ℝ) else 0)) = H S.card p i := by
  rw [split_cube U S hs]
  trans ∑ a ∈ S.powerset, if (S.card : ℤ) - a.card ≤ i then atom S.card p a.card else 0
  · apply sum_congr rfl
    intro a ha
    have he (b) (hb : b ∈ (U \ S).powerset) : (a ∪ b) ∩ S = a := by
      ext j
      have h₁ : j ∈ a → j ∈ S := @mem_powerset.mp ha j
      have h₂ : j ∈ b → j ∉ S := fun h => (mem_sdiff.mp (mem_powerset.mp hb h)).2
      simp only [mem_inter,mem_union]
      tauto
    rw [sum_congr rfl (fun b hb => by rw [he b hb] : ∀ b ∈ (U \ S).powerset,
      atom (U \ S).card p b.card * (if (S.card : ℤ) - ((a ∪ b) ∩ S).card ≤ i then (1 : ℝ) else 0) =
      atom (U \ S).card p b.card * (if (S.card : ℤ) - a.card ≤ i then (1 : ℝ) else 0)),
      ← sum_mul,total_mass]
    split <;> simp
  · rw [sum_powerset_apply_card (fun k => if (S.card : ℤ) - k ≤ i then atom S.card p k else 0)]
    simp [H,nsmul_eq_mul]

theorem as_cube (p : ℝ) (A : Family n) : mu p A =
    ∑ x ∈ (univ : Point n).powerset, atom (univ : Point n).card p x.card *
      (if x ∈ A then (1 : ℝ) else 0) := by
  simp [mu]

theorem row_mass (S : Point n) (p : ℝ) (i : ℕ) :
    mu p (row S i) = H S.card p i := by
  rw [as_cube,← core_mass univ S (subset_univ S)]
  apply sum_congr rfl
  intro x _
  have := card_le_card (show x ∩ S ⊆ S from inter_subset_right)
  simp only [row, mem_filter, mem_univ, true_and, card_sdiff]
  split <;> split <;> first | rfl | omega

theorem layout_mass (S : Point n) (e : Fin d ↪ Fin n) (he : ∀ i, e i ∉ S)
    (p : ℝ) (f : Heights d) (A : Family n)
    (hA : ∀ x, x ∈ A ↔ (S.card : ℤ) - (x ∩ S).card ≤ f (traceOn e x)) :
    mu p A = ∑ X : Point d, atom d p X.card * H S.card p (f X) := by
  let T := univ.map e
  have hs : S ⊆ univ \ T := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact he j hi
  have ht (X : Point d) (y : Point n) (hy : y ∈ (univ \ T).powerset) :
      traceOn e (X.map e ∪ y) = X := by
    ext i
    have hn : e i ∉ y := fun h => (mem_sdiff.mp (mem_powerset.mp hy h)).2
      (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    simp [traceOn,hn]
  rw [as_cube,split_cube univ T (subset_univ T)]
  symm
  refine sum_nbij' (fun X => X.map e) (traceOn e) ?_ (fun _ _ => mem_univ _) ?_ ?_ ?_
  · exact fun _ _ => mem_powerset.mpr (map_subset_map.mpr (subset_univ _))
  · intro X _
    ext i
    simp [traceOn]
  · intro x hx
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hj).2
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_map.mp (mem_powerset.mp hx h)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  · intro X _
    rw [show T.card = d by simp [T],card_map,← core_mass _ _ hs]
    congr 1
    apply sum_congr rfl
    intro y hy
    have h : (X.map e ∪ y) ∩ S = y ∩ S := by
      ext i
      have hn : i ∈ X.map e → i ∉ S := by
        intro hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        exact he j
      simp only [mem_inter,mem_union]
      tauto
    simp only [hA,h,ht X y hy]

theorem layout_score (t : ℕ) (p q : ℝ) (S : Point n) (e : Fin d ↪ Fin n)
    (he : ∀ i, e i ∉ S) (f : Heights d) :
    score p q (layout t S e f) = extra t S.card p q f := by
  unfold score extra
  congr 1
  · apply layout_mass S e he p f
    intro x
    simp only [layout,mem_filter,mem_univ,true_and]
    omega
  · rw [layout_mass S e he q (fun Y => (S.card : ℤ) - t - f Yᶜ) _ (by
      intro x
      simp only [layout,mem_filter,mem_univ,true_and]
      omega)]
    symm
    refine sum_nbij' (fun X => Xᶜ) (fun X => Xᶜ) (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
    intro X _
    have h : X.card ≤ d := by simpa using card_le_univ X
    simp only [atom,card_compl,Fintype.card_fin,compl_compl,sub_sub_cancel,
      Nat.sub_sub_self h]
    ring

theorem seed_correct {t : ℕ} {p q w : ℝ} {R : Rows n} (h : Seed t p q w R) :
    Cross t R ∧ score p q R = w := by
  rcases h with ⟨h,e⟩|⟨L,d,f,S,e,hf,hw,hs,he,rfl⟩
  · exact ⟨block_cross h,e⟩
  · exact ⟨layout_cross t S e he f hf.2.2.2.2.2.2.2.1,by rw [layout_score _ _ _ _ _ he,hs,hw]⟩

end CrossBiased
