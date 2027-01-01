module
public import ExtentGap.Eval
noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {ι : Type} [Fintype ι] {n m r : ℕ}
theorem low_general (n : ℕ) (hr : 0 < r) (hm : m ≤ r^2) :
    (univ.filter (fun X : ι → Bits n => Low (m) X)).card ≤
      2^(Fintype.card ι) * (2^(4*r*Fintype.card ι) * 2^(n*m)) := by
  let T := univ.filter (fun I : Finset ι => I.card ≤ m)
  let U := fun I : Finset ι => univ.filter (fun X : ι → Bits n =>
    ∀ i, X i ∈ closure (I.image X))
  have hI (I : Finset ι) (hi : I ∈ T) :
      (U I).card ≤ 2^(4*r*Fintype.card ι) * 2^(n*m) := by
    have hi' := (mem_filter.mp hi).2
    let F := fun X : ι → Bits n => fun i : I => X i
    have hc (Y : I → Bits n) (_ : Y ∈ univ) :
        ((U I).filter fun X => F X = Y).card ≤ 2^(4*r*Fintype.card ι) := by
      let S := univ.image Y
      have hs : S.card ≤ m := card_image_le.trans (by simpa using hi')
      have hS := closure_small hr (hs.trans hm)
      let B := (U I).filter fun X => F X = Y
      have hh (X : B) (i) : X.val i ∈ closure S := by
        obtain ⟨hu,he⟩ := mem_filter.mp X.property
        have heq : I.image X.val = S := by
          unfold S
          rw [← he]
          ext x
          simp [F]
        rw [← heq]
        exact (mem_filter.mp hu).2 i
      let f := fun X : B => fun i : ι => (⟨X.val i, hh X i⟩ : closure S)
      have hf : Function.Injective f := by
        intro X Z he
        exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
      have hb := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_coe,Fintype.card_fun] at hb
      rw [pow_mul 2 (4*r)]
      exact hb.trans (Nat.pow_le_pow_left hS _)
    apply (card_le_mul_card_image_of_maps_to (f := F) (t := univ)
      (fun _ _ => mem_univ _) _ hc).trans
    apply Nat.mul_le_mul_left
    simp only [card_univ,Fintype.card_fun,Fintype.card_coe,Bits,Fintype.card_fin,Fintype.card_bool,
      ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hi')
  have ht : T.card ≤ 2^Fintype.card ι := (card_filter_le _ _).trans (by simp)
  have hsub : (univ.filter fun X : ι → Bits n => Low (m) X) ⊆ T.biUnion U := by
    intro X hx
    obtain ⟨I,hi,he⟩ := basis_rows (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun I h => hI I h)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ht

theorem column_same {X Y : ι → Bits (n+1)} (eq : character X = character Y)
    {I : Finset ι} (hs : Shattered (cut X) I)
    (hc : cut X = cut Y) (h : ∀ i ∉ I, X i 0 = Y i 0) : X = Y := by
  funext i
  apply funext
  intro j
  cases j using Fin.cases with
  | succ j => exact congrFun (congrFun hc i) j
  | zero =>
    by_cases hi : i ∈ I
    swap
    · exact h i hi
    obtain ⟨q,hq,he⟩ := hs (fun j => decide (j = i))
    have ha := quadratic_on hq (L := fun x : Bits (n+1) => Fin.tail x) (fun _ _ _ => rfl)
    have hh : ∏ i, phase (q (cut X i) && X i 0) = ∏ i, phase (q (cut Y i) && Y i 0) :=
      congrFun eq ⟨_,cubic_product ha (l := fun x => x 0) (fun _ _ _ => rfl)⟩
    rw [← hc] at hh
    have hh' : ∏ j, (phase (q (cut X j) && X j 0) * phase (q (cut X j) && Y j 0)) = 1 := by
      rw [prod_mul_distrib,← hh,← prod_mul_distrib]
      apply prod_eq_one
      intro j _
      cases q (cut X j) && X j 0 <;> simp [phase,sign]
    rw [prod_eq_single i] at hh'
    · simp only [he i hi,decide_true,Bool.true_and] at hh'
      revert hh'
      cases X i 0 <;> cases Y i 0 <;> norm_num [phase,sign]
    · intro j _ hji
      by_cases hj : j ∈ I
      · simp [he j hj,hji,phase,sign]
      · rw [h j hj]
        cases q (cut X j) && Y j 0 <;> simp [phase,sign]
    · simp

theorem by_image {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) {a b : ℕ}
    (ha : (S.image f).card ≤ a)
    (hb : ∀ y ∈ S.image f, (S.filter fun x => f x = y).card ≤ b) :
    S.card ≤ b*a :=
  (card_le_mul_card_image_of_maps_to (f := f) (fun _ h => mem_image_of_mem f h) _ hb).trans
    (Nat.mul_le_mul_left _ ha)

theorem by_cases_count {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P] {a b : ℕ}
    (ha : (S.filter P).card ≤ a) (hb : (S.filter fun x => ¬ P x).card ≤ b) :
    S.card ≤ a+b := by
  exact (card_filter_add_card_filter_not (s := S) P).symm.le.trans (Nat.add_le_add ha hb)

theorem next_same (S : Finset (ι → Bits (n+1)))
    (hs : ∀ X ∈ S, ∀ Y ∈ S, character X = character Y) (X : ι → Bits n)
    (ht : Fintype.card ι ≤ qr X + m) :
    (S.filter fun Y => cut Y = X).card ≤ 2^m := by
  obtain ⟨I,hi,he⟩ := qr_shatter X
  let f := fun Y : ι → Bits (n+1) => fun i : (Iᶜ : Finset ι) => Y i 0
  apply le_trans (card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) ?_)
  · simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_compl]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro Y hY Z hZ h
    obtain ⟨hy,hy'⟩ := mem_filter.mp hY
    obtain ⟨hz,hz'⟩ := mem_filter.mp hZ
    exact column_same (hs _ hy _ hz) (hy'.symm ▸ hi) (hy'.trans hz'.symm)
      fun i hi => congrFun h ⟨i,mem_compl.mpr hi⟩

theorem low_image (S : Finset (ι → Bits n)) (hl : ∀ X ∈ S, qr X ≤ m)
    (hr : 0 < r) (hm : m ≤ r^2) :
    S.card ≤ 2^(Fintype.card ι + 4*r*Fintype.card ι + n*m) := by
  rw [add_assoc,pow_add,pow_add]
  apply le_trans _ (low_general n hr hm)
  apply card_le_card
  intro X hx
  exact mem_filter.mpr ⟨mem_univ _,fun I hi => (low_qr X I hi).trans (hl X hx)⟩

theorem same_bound (S : Finset (ι → Bits n))
    (hs : ∀ X ∈ S, ∀ Y ∈ S, character X = character Y)
    (ht : Fintype.card ι ≤ 2*m) (hr : 0 < r) (hm : m ≤ r^2) :
    S.card ≤ 2^(n*m+4*m+8*r*m+n) := by
  induction n with
  | zero =>
    have h : S.card ≤ 1 := (card_le_univ S).trans (by simp [Bits])
    exact h.trans (Nat.one_le_pow _ _ (by decide))
  | succ n ih =>
    let b := n*m+4*m+8*r*m+n+m
    suffices S.card ≤ 2^b + 2^b by
      rw [← two_mul,← pow_succ'] at this
      convert this using 2
      unfold b
      ring
    apply by_cases_count S (fun X => qr (cut X) ≤ m)
    · let L := S.filter fun X => qr (cut X) ≤ m
      have h : ∀ X ∈ L.image cut, qr X ≤ m := by
        intro X hx
        obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hy).2
      apply le_trans (by_image L cut (low_image _ h hr hm)
        (fun X _ => (card_le_card (filter_subset_filter _ (subset_univ L))).trans (cut_card X)))
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold b
      nlinarith
    · let H := S.filter fun X => ¬ qr (cut X) ≤ m
      have h : ∀ X ∈ H.image cut, ∀ Y ∈ H.image cut, character X = character Y := by
        intro X hx Y hy
        obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
        obtain ⟨V,hv,rfl⟩ := mem_image.mp hy
        funext f
        exact congrFun (hs U (mem_filter.mp hu).1 V (mem_filter.mp hv).1)
          ⟨_,cubic_comp (L := fun x : Bits (n+1) => Fin.tail x) (fun _ _ _ => rfl) f.2⟩
      have he : b = m + (n*m+4*m+8*r*m+n) := Nat.add_comm _ _
      rw [he,pow_add]
      apply by_image H cut (ih _ h)
      intro X hx
      obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
      apply next_same H (fun _ a _ b => hs _ (mem_filter.mp a).1 _ (mem_filter.mp b).1)
      have hh := (mem_filter.mp hu).2
      omega
end ExtentGap
