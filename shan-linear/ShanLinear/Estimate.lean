module

public import ShanLinear.Switch

@[expose] public section
namespace ShanLinear
open Finset
noncomputable section

variable {X I P V : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  [Fintype I] [DecidableEq P]

/-- The remaining requirements may depend arbitrarily on the shifted
placement. The tuple encoded with it must cover those points. -/
theorem resampling (S : Finset I) (L : S → Finset X) (emb : I → X ↪ P)
    (nx : Fintype.card X = 307) (sz : ∀ i, (L i).card = 18)
    (U : (I → Equiv.Perm X) → Finset P)
    (lo : ∀ w, 18 * S.card ≤ (U w).card + 647)
    (E : Finset (I → Equiv.Perm X))
    (cov : ∀ w ∈ E, ∀ D : S → Finset X, ∀ x ∈ U (shift S L w D),
      ∃ i, x ∈ observed S L emb w i) :
    E.card * 2^(21*S.card) ≤ Fintype.card (I → Equiv.Perm X) * 2^3882 := by
  classical
  let H := fun i : S => univ.map (emb i.val)
  let A := univ.image (observed S L emb)
  let G := fun w => A.filter fun g => ∀ x ∈ U w, ∃ i, x ∈ g i
  have inj : (E ×ˢ choices (X := X) S).card ≤ (univ.sigma G).card := by
    apply card_le_card_of_injOn _ _ (shift_encoding S L emb sz E)
    rintro ⟨w,D⟩ h
    exact mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_univ _),cov w (mem_product.mp h).1 D⟩⟩
  have each (w : I → Equiv.Perm X) :
      (G w).card * 2^(21*S.card) ≤ (Nat.choose 307 18)^S.card * 2^3882 := by
    have valid : ∀ g ∈ G w, ∀ i, g i ⊆ H i ∧ (g i).card = 18 := by
      intro g hg i
      obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp hg).1
      exact ⟨map_subset_map.mpr (subset_univ _),by rw [observed,card_map,card_map,sz]⟩
    have h := tuple_bound H (U w) (G w) (fun i => by simp [H,nx]) valid
      (fun _ h => (mem_filter.mp h).2) (by simpa using lo w)
    simpa only [Fintype.card_coe] using h
  rw [card_product, choices, Fintype.card_piFinset, prod_const, card_univ,
    Fintype.card_coe, card_powersetCard, card_univ, nx, card_sigma] at inj
  have h := Nat.mul_le_mul_right (2^(21*S.card)) inj
  rw [sum_mul] at h
  have r := h.trans (sum_le_sum (fun w _ => each w))
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at r
  have pos : 0 < (Nat.choose 307 18)^S.card := Nat.pow_pos (Nat.choose_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = E.card * (Nat.choose 307 18)^S.card * 2^(21*S.card) := by
      rw [← Nat.mul_assoc,Nat.mul_comm _ E.card]
    _ ≤ _ := r
    _ = _ := Nat.mul_left_comm _ _ _

variable [DecidableEq V]

omit [Fintype I] in
theorem split_names (host : V → I) (T : Finset V) :
    ∃ (v : singles host T → V) (R : Finset V),
      (∀ i, host (v i) = i.val) ∧
      R.card + (singles host T).card = T.card ∧
      (∀ u ∈ R, host u ∉ singles host T) ∧
      (∀ u ∈ T, u ∈ R ∨ ∃ i, v i = u) := by
  let S := singles host T
  have ex (i : S) : ∃ v, (T.filter fun u => host u = i.val) = {v} :=
    card_eq_one.mp (mem_filter.mp i.property).2
  choose v hv using ex
  have mem (i : S) : v i ∈ T ∧ host (v i) = i.val :=
    mem_filter.mp ((hv i).symm ▸ mem_singleton_self (v i) :
      v i ∈ T.filter fun u => host u = i.val)
  have vi : Function.Injective v := by
    intro i j e
    exact Subtype.ext ((mem i).2.symm.trans ((congrArg host e).trans (mem j).2))
  let A := univ.image v
  have sub : A ⊆ T := by
    intro u h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (mem i).1
  have ac : A.card = S.card := by rw [show A = univ.image v from rfl,
    card_image_of_injective _ vi,card_univ,Fintype.card_coe]
  refine ⟨v,T \ A,fun i => (mem i).2, ?_, ?_, ?_⟩
  · exact ac ▸ card_sdiff_add_card_eq_card sub
  · intro u hu hi
    let i : S := ⟨host u,hi⟩
    have hx : u ∈ T.filter fun z => host z = i.val :=
      mem_filter.mpr ⟨(mem_sdiff.mp hu).1,rfl⟩
    rw [hv,mem_singleton] at hx
    exact (mem_sdiff.mp hu).2 (mem_image.mpr ⟨i,mem_univ _,hx.symm⟩)
  · intro u hu
    by_cases h : u ∈ A
    · obtain ⟨i,_,e⟩ := mem_image.mp h
      exact Or.inr ⟨i,e⟩
    · exact Or.inl (mem_sdiff.mpr ⟨hu,h⟩)


def placed (host : V → I) (emb : I → X ↪ P) (line : V → Finset X)
    (w : I → Equiv.Perm X) (v : V) : Finset P :=
  ((line v).map (w (host v)).toEmbedding).map (emb (host v))

variable [Fintype P]

theorem estimate (host : V → I) (emb : I → X ↪ P) (line : V → Finset X)
    (nx : Fintype.card X = 307) (np : Fintype.card P = 94249)
    (sz : ∀ v, (line v).card = 18)
    (T : Finset V) (ht : T.card = 5272)
    (E : Finset (I → Equiv.Perm X))
    (h : ∀ w ∈ E, Covers (placed host emb line w) T) :
    E.card * 2^(21 * (singles host T).card) ≤ Fintype.card (I → Equiv.Perm X) * 2^3882 := by
  obtain ⟨v,R,hv,hr,off,split⟩ := split_names host T
  let S := singles host T
  let L := fun i => line (v i)
  let U := fun w => univ \ R.biUnion (placed host emb line w)
  apply resampling S L emb nx (fun i => sz (v i)) U _ E
  · intro w hw D x hx
    obtain ⟨u,hu,hx'⟩ := h w hw x
    rcases split u hu with r | ⟨i,rfl⟩
    · exfalso
      apply (mem_sdiff.mp hx).2
      refine mem_biUnion.mpr ⟨u,r,?_⟩
      have same : shift S L w D (host u) = w (host u) := by
        rw [shift,move,dite_eq_right (off u r)]
        rfl
      rw [placed,same]
      exact hx'
    · refine ⟨i,?_⟩
      rw [placed,hv] at hx'
      exact hx'
  · intro w
    have upper : (R.biUnion (placed host emb line w)).card ≤ R.card * 18 := by
      apply card_biUnion_le.trans
      simp only [placed,card_map,sz,sum_const,nsmul_eq_mul,Nat.cast_id,le_refl]
    unfold U S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,np]
    omega

end
end ShanLinear
