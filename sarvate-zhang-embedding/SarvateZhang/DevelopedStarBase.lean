module

public import SarvateZhang.HoleStarLayers
public import SarvateZhang.StarCutOrbits

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

variable {A I : Type*} [CommRing A] [Fintype A] [DecidableEq A] [Fintype I]

/-- Split a cyclic near matching into its two unused vertices and its
ordered edge endpoints. -/
theorem exists_completionEmbedding (B : I × Bool ↪ A)
    (hcard : Fintype.card A = 2 * Fintype.card I + 2) :
    ∃ e : Bool ⊕ (I × Bool) ≃ A, ∀ u, e (.inr u) = B u := by
  let C := {a : A // a ∉ Set.range B}
  let R := {a : A // a ∈ Set.range B}
  let er : (I × Bool) ≃ R := Equiv.ofInjective B B.injective
  have hc : Fintype.card C = 2 := by
    change Fintype.card {a : A // ¬ a ∈ Set.range B} = 2
    rw [Fintype.card_subtype_compl]
    have he := Fintype.card_congr er
    rw [Fintype.card_prod, Fintype.card_bool] at he
    rw [← he]
    omega
  let ec : Bool ≃ C := Fintype.equivOfCardEq (by simp [hc])
  let f : Bool ⊕ (I × Bool) → A := Sum.elim (fun b => (ec b).val) B
  have hinj : Function.Injective f := by
    rintro (b|u) (b'|u') h
    · exact congrArg Sum.inl (ec.injective (Subtype.ext h))
    · exact ((ec b).property ⟨u',h.symm⟩).elim
    · exact ((ec b').property ⟨u,h⟩).elim
    · exact congrArg Sum.inr (B.injective h)
  have hsurj : Function.Surjective f := by
    intro a
    by_cases ha : a ∈ Set.range B
    · obtain ⟨u,rfl⟩ := ha
      exact ⟨.inr u,rfl⟩
    · exact ⟨.inl (ec.symm ⟨a,ha⟩), by simp [f]⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩, fun _ => rfl⟩

/-- Develop a two-hole pairing over all translations, adding a three-star
at the first uncovered vertex and one edge at the second. -/
theorem exists_developedStarBase {s : ℕ} (hs : s % 2 = 0) (hs4 : 4 ≤ s)
    (e : A ⊕ Fin 4 ≃ Fin s) (B : I × Bool ↪ A)
    (hcard : Fintype.card A = 2 * Fintype.card I + 2) :
    ∃ M : A → Alloc s, (∀ c, (M c).shape = .star ∧ (M c).Valid) ∧
      (∀ {x y : A}, x ≠ y → (∑ c, (M c).mult (e (.inl x)) (e (.inl y))) =
        ∑ i : I, diffCount (B (i,true)-B (i,false)) x y) ∧
      (∀ x (i : Fin 4), (∑ c, (M c).mult (e (.inl x)) (e (.inr i))) = 1) ∧
      ∀ i j : Fin 4, (∑ c, (M c).mult (e (.inr i)) (e (.inr j))) = 0 := by
  obtain ⟨f,hf⟩ := exists_completionEmbedding B hcard
  let E (t : A) := Equiv.sumCongr (Equiv.addLeft t) (Equiv.refl (Fin 4))
  let g₀ : Fin Shape.star.start → A ⊕ Fin 4 := fun i =>
    if h : i.val = 0 then .inl (f (.inl false)) else .inr ⟨i.val-1, by have := i.isLt; change i.val < 4 at this; omega⟩
  let H : Fin Shape.star.start ↪ Fin s := ⟨e ∘ g₀, by
    intro i j h
    have hh := e.injective h
    have hi := i.isLt
    have hj := j.isLt
    change i.val < 4 at hi
    change j.val < 4 at hj
    apply Fin.ext
    dsimp [g₀] at hh
    split_ifs at hh with hi₀ hj₀ hi₀ hj₀ <;> simp_all only [reduceCtorEq, Sum.inr.injEq, Fin.ext_iff] <;> omega⟩
  let z : Fin Shape.star.start := ⟨0, by decide⟩
  let J (i : Fin 4) (hi : i.val < 3) : Fin Shape.star.start := ⟨i.val+1,by change i.val+1<4; omega⟩
  have hH0 : H z = e (.inl (f (.inl false))) := rfl
  have hHJ (i : Fin 4) (hi : i.val < 3) : H (J i hi) = e (.inr i) := by
    change e (g₀ (J i hi)) = _
    simp [g₀,J]
  -- The last hole is matched to the remaining finite vertex by the partner map.
  let partner (v : A ⊕ Fin 4) : A ⊕ Fin 4 :=
    match v with
    | .inl x =>
      match f.symm x with
      | .inl false => .inl x
      | .inl true => .inr 3
      | .inr (i,b) => .inl (f (.inr (i,!b)))
    | .inr i => if i.val = 3 then .inl (f (.inl true)) else .inr i
  have hr (v : A ⊕ Fin 4) : e v ∈ Set.range H ↔
      v = .inl (f (.inl false)) ∨ ∃ i : Fin 4, i.val < 3 ∧ v = .inr i := by
    constructor
    · rintro ⟨i,hi⟩
      have h := e.injective hi
      have hi' := i.isLt
      change i.val < 4 at hi'
      by_cases hz : i.val = 0
      · exact Or.inl (by simpa [H,g₀,hz] using h.symm)
      · exact Or.inr ⟨⟨i.val-1,by omega⟩, (by change i.val-1 < 3; omega), by simpa [H,g₀,hz] using h.symm⟩
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact ⟨z,hH0⟩
      · exact ⟨J i hi, hHJ i hi⟩
  have hp (v : A ⊕ Fin 4) (hv : e v ∉ Set.range H) :
      e (partner v) ∉ Set.range H ∧ partner v ≠ v ∧ partner (partner v) = v := by
    simp only [hr, not_or, not_exists, not_and] at hv
    rcases v with v | v
    · obtain ⟨d,rfl⟩ := f.surjective v
      rcases d with b | ⟨i,b⟩
      · cases b
        · exact (hv.1 rfl).elim
        · simp [partner, hr]
      · cases b <;> simp [partner, hr]
    · have hv' : v = 3 := Fin.ext (by have := v.isLt; have := hv.2 v; simp at this; omega)
      subst v
      simp [partner, hr]
  let P (x : Fin s) := e (partner (e.symm x))
  obtain ⟨M,hshape,hM,hhead,htail⟩ := Alloc.exists_of_partner .star ⟨hs,hs4⟩ H P (by
    intro x hx
    obtain ⟨v,rfl⟩ := e.surjective x
    simpa [P] using hp v hx)
  have hnTail (v : A ⊕ Fin 4) (hv : e v ∉ Set.range H) (w : A ⊕ Fin 4) :
      M.mult (e v) (e w) = if partner v = w then 1 else 0 := by simp [htail _ hv, P]
  let σ (t : A) := (e.symm.trans (E t)).trans e
  refine ⟨fun t => M.relabel (σ t), fun t => ⟨hshape,hM.relabel _⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    have ht (t : A) : (M.relabel (σ t)).mult (e (.inl x)) (e (.inl y)) =
        ∑ i : I, MG.edge (some (t+B (i,false))) (some (t+B (i,true))) (some x) (some y) := by
      rw [Alloc.relabel_mult]
      have hx (x : A) : (σ t).symm (e (.inl x)) = e (.inl (x-t)) := by simp [σ,E,sub_eq_add_neg,add_comm]
      rw [hx,hx]
      let u := f.symm (x-t)
      let v := f.symm (y-t)
      have hu : x = t+f u := by simp [u,sub_eq_add_neg,add_comm,add_left_comm]
      have hv : y = t+f v := by simp [v,sub_eq_add_neg,add_comm,add_left_comm]
      have huv : u ≠ v := fun h => hxy (by rw [hu,hv,h])
      rw [hu,hv,add_sub_cancel_left,add_sub_cancel_left]
      rcases u with b | ⟨i,b⟩
      · have hzero : M.mult (e (.inl (f (.inl b)))) (e (.inl (f v))) = 0 := by
          cases b
          · rw [Alloc.mult_comm]
            rcases v with b | ⟨i,b⟩
            · cases b
              · exact (huv rfl).elim
              · rw [hnTail _ (by simp [hr])]
                simp [partner]
            · rw [hnTail _ (by simp [hr])]
              cases b <;> simp [partner]
          · rw [hnTail _ (by simp [hr])]
            simp [partner]
        rw [hzero]
        symm
        apply Finset.sum_eq_zero
        intro i _
        simp [MG.edge,MG.arc,add_left_cancel_iff,← hf,f.injective.eq_iff]
      · rw [hnTail _ (by simp [hr])]
        simp only [partner,Equiv.symm_apply_apply,Sum.inl.injEq,f.injective.eq_iff]
        have he (j : I) : MG.edge (some (t+B (j,false))) (some (t+B (j,true)))
            (some (t+f (.inr (i,b)))) (some (t+f v)) =
              if j = i ∧ v = .inr (i,!b) then 1 else 0 := by
          by_cases hji : j = i
          · subst j
            cases b <;> simp [MG.edge,MG.arc,add_left_cancel_iff,← hf,f.injective.eq_iff]
          · cases b <;> simp [MG.edge,MG.arc,add_left_cancel_iff,← hf,f.injective.eq_iff,hji,Ne.symm hji]
        simp [he,ite_and,eq_comm (a := v)]
    simp only [ht]
    rw [Finset.sum_comm]
    simp only [sum_finiteEdge]
  · intro x i
    have ht (t : A) : (M.relabel (σ t)).mult (e (.inl x)) (e (.inr i)) =
        if x = t + f (.inl (decide (i.val = 3))) then 1 else 0 := by
      rw [Alloc.relabel_mult]
      have hx : (σ t).symm (e (.inl x)) = e (.inl (x-t)) := by simp [σ,E,sub_eq_add_neg,add_comm]
      have hi : (σ t).symm (e (.inr i)) = e (.inr i) := by simp [σ,E]
      rw [hx,hi]
      have hsub (b : Bool) : x = t+f (.inl b) ↔ x-t = f (.inl b) := by
        constructor <;> intro h <;> linear_combination h
      by_cases h3 : i.val = 3
      · rw [Alloc.mult_comm, hnTail _ (by simp [hr,h3])]
        simp only [partner, h3, ite_true, decide_true, Sum.inl.injEq, hsub]
        simp only [eq_comm (a := f (Sum.inl true))]
      · have hi3 : i.val < 3 := by have := i.isLt; omega
        by_cases h0 : x-t = f (.inl false)
        · rw [h0]
          have hh := hhead z (J i hi3)
          rw [hH0,hHJ i hi3] at hh
          have hstar : Shape.star.mult z.val (J i hi3).val = 1 := by
            change Shape.star.mult 0 (i.val+1) = 1
            rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with hi | hi | hi <;>
              simp [Shape.mult,Shape.head,Shape.start,hi]
          rw [hstar] at hh
          simpa [h3,hsub,h0] using hh
        · rw [hnTail _ (by simp [hr,h0])]
          have hnone : partner (.inl (x-t)) ≠ .inr i := by
            simp only [partner]
            split
            · simp
            · exact fun he => h3 (by simpa [eq_comm] using congrArg Fin.val (Sum.inr.inj he))
            · simp
          simp [hnone,h3,hsub,h0]
    simp only [ht, show ∀ t : A, x = t + f (.inl (decide (i.val = 3))) ↔
      t = x-f (.inl (decide (i.val = 3))) by intro t; constructor <;> intro hh <;> linear_combination -hh,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro i j
    have hzero : M.mult (e (.inr i)) (e (.inr j)) = 0 := by
      by_cases hi : i.val = 3
      · rw [hnTail _ (by simp [hr,hi])]
        simp [partner,hi]
      · by_cases hj : j.val = 3
        · rw [Alloc.mult_comm,hnTail _ (by simp [hr,hj])]
          simp [partner,hj]
        · have hi' : i.val < 3 := by have := i.isLt; omega
          have hj' : j.val < 3 := by have := j.isLt; omega
          rw [← hHJ i hi', ← hHJ j hj', hhead]
          have hi4 : ¬4 ≤ i.val+1 := by omega
          simp [Shape.mult,Shape.head,Shape.start,J,hi4]
    simp [Alloc.relabel_mult,σ,E,hzero]

end SarvateZhang
