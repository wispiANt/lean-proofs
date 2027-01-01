module
public import ExtentGap.Code

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
namespace Coll
variable {k j m D r : ℕ} {ι : Type} [Fintype ι]

abbrev Edge (g : Bits k → Bits j) := {u : Bits k × Bits k // g u.1 = g u.2}

variable {g : Bits k → Bits j}

def labels (U : ι → Edge g) (i : ι) := g (U i).1.1

def reads (U : ι → Edge g) (f : PolynomialSample k) :=
  ∏ i, phase (f.1 (U i).1.1) * phase (f.1 (U i).1.2)

def Good (U : ι → Edge g) := ∀ f, reads U f = 1

theorem basis (X : ι → Bits j) :
    ∃ I : Finset ι, Shattered X I ∧ ∀ i, X i ∈ closure (I.image X) := by
  let T := univ.filter (Shattered X)
  have he : ∅ ∈ T := mem_filter.mpr ⟨mem_univ _,fun _ =>
    ⟨fun _ => false,fun _ _ _ _ => rfl,by simp⟩⟩
  obtain ⟨I,hI,hi⟩ := exists_max_image T card ⟨_,he⟩
  have hs := (mem_filter.mp hI).2
  refine ⟨I,hs,?_⟩
  intro i
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro q hq hz
  by_contra h
  have hn : i ∉ I := fun h' => h (hz _ (mem_image_of_mem X h'))
  have hq' : q (X i) = true := Bool.eq_true_of_not_eq_false h
  have hp : Shattered X (insert i I) := by
    intro g
    obtain ⟨p,hp,he⟩ := hs g
    by_cases hpi : p (X i) = g i
    · exact ⟨p,hp,fun j hj => (mem_insert.mp hj).elim (fun h => h.symm ▸ hpi) (he j)⟩
    refine ⟨_,quadratic_xor hp hq,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hji
    · unfold xorF
      rw [hq']
      revert hpi
      cases p (X j) <;> cases g j <;> decide
    · simp [xorF,hz _ (mem_image_of_mem X hji),he j hji]
  have hm := hi _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
  rw [card_insert_of_notMem hn] at hm
  omega

theorem determined (hg : AffineMap g) {U V : ι → Edge g} (hu : Good U) (hv : Good V)
    {I : Finset ι} (hs : Shattered (labels U) I)
    (ha : ∀ i, (U i).1.1 = (V i).1.1) (hb : ∀ i ∉ I, U i = V i) : U = V := by
  funext i
  by_cases hi : i ∈ I
  swap
  · exact hb i hi
  refine Subtype.ext (Prod.ext (ha i) ?_)
  funext a
  obtain ⟨q,hq,he⟩ := hs (fun b => decide (b = i))
  let f : PolynomialSample k :=
    ⟨_,cubic_product (quadratic_on hq hg) (l := fun x => x a) (fun _ _ _ => rfl)⟩
  have H := (hu f).trans (hv f).symm
  unfold reads at H
  rw [prod_mul_distrib, prod_mul_distrib] at H
  simp_rw [ha] at H
  have hn : (∏ b, phase (f.1 (V b).1.1)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro b _
    cases f.1 (V b).1.1 <;> norm_num [phase, sign]
  have K := mul_left_cancel₀ hn H
  have Z : ∏ b, (phase (f.1 (U b).1.2) * phase (f.1 (V b).1.2)) = 1 := by
    rw [prod_mul_distrib, K, ← prod_mul_distrib]
    apply prod_eq_one
    intro b _
    cases f.1 (V b).1.2 <;> simp [phase, sign]
  have E (b) (h : b ∈ I) :
      f.1 (U b).1.2 = (decide (b = i) && (U b).1.2 a) ∧
      f.1 (V b).1.2 = (decide (b = i) && (V b).1.2 a) := by
    have e : q (g (U b).1.1) = decide (b = i) := he b h
    simp only [f, Function.comp_apply, ← (U b).property, ← (V b).property, ← ha b, e, and_self]
  rw [prod_eq_single i] at Z
  · rw [(E i hi).1,(E i hi).2] at Z
    revert Z
    cases (U i).1.2 a <;> cases (V i).1.2 a <;> norm_num [phase,sign]
  · intro b _ hbi
    by_cases h : b ∈ I
    · simp [(E b h).1, (E b h).2, hbi, phase, sign]
    · rw [hb b h]
      cases f.1 (V b).1.2 <;> simp [phase,sign]
  · simp

def possible (g : Bits k → Bits j) (S : Finset (Bits j)) :=
  univ.filter fun u : Edge g => g u.1.1 ∈ closure S

theorem possible_card (hf : ∀ y, (univ.filter fun x => g x = y).card ≤ 2^D)
    (hr : 0 < r) (hk : 2*D + 4*r ≤ k) {S : Finset (Bits j)} (hs : S.card ≤ r^2) :
    (possible g S).card ≤ 2^k := by
  let A := univ.filter fun x => g x ∈ closure S
  have hA : A.card ≤ 2^D * (closure S).card := by
    apply card_le_mul_card_image_of_maps_to (f := g)
    · exact fun _ h => (mem_filter.mp h).2
    · intro y _
      exact (card_le_card (filter_subset_filter _ (subset_univ A))).trans (hf y)
  have h : (possible g S).card ≤ 2^D * A.card := by
    apply card_le_mul_card_image_of_maps_to (f := fun u => u.1.1)
    · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · intro x _
      apply le_trans _ (hf (g x))
      apply card_le_card_of_injOn (fun u => u.1.2)
      · intro u hu
        exact mem_filter.mpr ⟨mem_univ _,u.property.symm.trans (congrArg g (mem_filter.mp hu).2)⟩
      · intro u hu v hv he
        exact Subtype.ext (Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he)
  apply (h.trans (Nat.mul_le_mul_left _ (hA.trans (Nat.mul_le_mul_left _ (closure_small hr hs))))).trans
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Store the first endpoint on a basis, and both endpoints elsewhere. -/
theorem pair_count (hg : AffineMap g) (hf : ∀ y, (univ.filter fun x => g x = y).card ≤ 2^D)
    (hr : 0 < r) (hm : m ≤ r^2) (hk : 2*D + 4*r ≤ k) :
    (univ.filter (Good (ι := Fin m) (g := g))).card ≤ 2^((k+1)*m) := by
  let T := fun I : Finset (Fin m) => univ.filter fun U : Fin m → Edge g =>
    Good U ∧ Shattered (labels U) I ∧ ∀ i, labels U i ∈ closure (I.image (labels U))
  have hsub : (univ.filter (Good (ι := Fin m) (g := g))) ⊆ univ.biUnion T := by
    intro U hU
    obtain ⟨I,hi,he⟩ := basis (labels U)
    exact mem_biUnion.mpr ⟨I,mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hU).2,hi,he⟩⟩
  have hI (I : Finset (Fin m)) : (T I).card ≤ 2^(k*m) := by
    let F := fun U : Fin m → Edge g => fun i : I => (U i).1.1
    have hc (Y : I → Bits k) (_ : Y ∈ univ) :
        ((T I).filter fun U => F U = Y).card ≤ (2^k)^Iᶜ.card := by
      let S := univ.image (g ∘ Y)
      have hs : S.card ≤ r^2 := card_image_le.trans (by
        simpa using (card_le_univ I).trans (by simpa using hm : Fintype.card (Fin m) ≤ r^2))
      let B := (T I).filter fun U => F U = Y
      have hB (U : B) : Good U.val ∧ Shattered (labels U.val) I ∧
          ∀ i, labels U.val i ∈ closure (I.image (labels U.val)) :=
        (mem_filter.mp (mem_filter.mp U.property).1).2
      have hh (U : B) (i) : U.val i ∈ possible g S := by
        have heq : I.image (labels U.val) = S := by
          unfold S
          rw [← (mem_filter.mp U.property).2]
          ext x
          simp [F, labels]
        rw [← heq]
        exact mem_filter.mpr ⟨mem_univ _,(hB U).2.2 i⟩
      let f := fun U : B => fun i : (Iᶜ : Finset (Fin m)) => (⟨U.val i, hh U i⟩ : possible g S)
      have hi : Function.Injective f := by
        intro U V he
        have ha := (mem_filter.mp U.property).2.trans (mem_filter.mp V.property).2.symm
        have hb (i) (h : i ∉ I) : U.val i = V.val i :=
          congrArg Subtype.val (congrFun he ⟨i,mem_compl.mpr h⟩)
        refine Subtype.ext (determined hg (hB U).1 (hB V).1 (hB U).2.1 ?_ hb)
        intro i
        by_cases h : i ∈ I
        · exact congrFun ha ⟨i,h⟩
        · rw [hb i h]
      have h := Fintype.card_le_of_injective f hi
      simp only [Fintype.card_coe,Fintype.card_fun] at h
      exact h.trans (Nat.pow_le_pow_left (possible_card hf hr hk hs) _)
    apply (card_le_mul_card_image_of_maps_to (f := F) (t := univ)
      (fun _ _ => mem_univ _) _ hc).trans
    simp only [card_univ,Fintype.card_fun,Fintype.card_coe,Bits,Fintype.card_fin,Fintype.card_bool,
      ← pow_add,← pow_mul, card_compl]
    have := card_le_univ I
    rw [Fintype.card_fin] at this
    rw [← mul_add,Nat.sub_add_cancel this]
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun I _ => hI I)).trans
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by rw [add_mul,one_mul,add_comm])

end Coll
end ExtentGap
