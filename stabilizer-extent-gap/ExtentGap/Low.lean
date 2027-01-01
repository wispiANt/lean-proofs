module
public import ExtentGap.Closure

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {ι : Type} [Fintype ι] {n r : ℕ}

def Shattered (X : ι → Bits n) (I : Finset ι) :=
  ∀ g : ι → Bool, ∃ q, Quadratic q ∧ ∀ i ∈ I, q (X i) = g i

def Low (m : ℕ) (X : ι → Bits n) := ∀ I, Shattered X I → I.card ≤ m

theorem basis_rows {m : ℕ} {X : ι → Bits n} (hl : Low m X) :
    ∃ I : Finset ι, I.card ≤ m ∧ ∀ i, X i ∈ closure (I.image X) := by
  let T := univ.filter (Shattered X)
  have he : ∅ ∈ T := mem_filter.mpr ⟨mem_univ _,fun _ =>
    ⟨fun _ => false,fun _ _ _ _ => rfl,by simp⟩⟩
  obtain ⟨I,hI,hi⟩ := exists_max_image T card ⟨_,he⟩
  have hs := (mem_filter.mp hI).2
  refine ⟨I,hl I hs,?_⟩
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

theorem low_count (n : ℕ) (hr : 0 < r) :
    (univ.filter (fun X : ι → Bits n => Low (r^2) X)).card ≤
      2^(Fintype.card ι) * (2^(4*r*Fintype.card ι) * 2^(n*r^2)) := by
  let T := univ.filter (fun I : Finset ι => I.card ≤ r^2)
  let U := fun I : Finset ι => univ.filter (fun X : ι → Bits n =>
    ∀ i, X i ∈ closure (I.image X))
  have hI (I : Finset ι) (hi : I ∈ T) :
      (U I).card ≤ 2^(4*r*Fintype.card ι) * 2^(n*r^2) := by
    have hi' := (mem_filter.mp hi).2
    let F := fun X : ι → Bits n => fun i : I => X i
    have hc (Y : I → Bits n) (_ : Y ∈ univ) :
        ((U I).filter fun X => F X = Y).card ≤ 2^(4*r*Fintype.card ι) := by
      let S := univ.image Y
      have hs : S.card ≤ r^2 := card_image_le.trans (by simpa using hi')
      have hS := closure_small hr hs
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
  have hsub : (univ.filter fun X : ι → Bits n => Low (r^2) X) ⊆ T.biUnion U := by
    intro X hx
    obtain ⟨I,hi,he⟩ := basis_rows (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun I h => hI I h)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ht

end ExtentGap
