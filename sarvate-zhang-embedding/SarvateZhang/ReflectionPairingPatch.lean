module

public import SarvateZhang.NearStarPairing

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

theorem reflectionEnd_fixed_not_mem {m : ℕ} (hm : 3 ≤ m) {x : ZMod (2*m)}
    (hx : x+x=0) {u : (ℕ × Bool) × Bool} (hu : u.1 ∈ reflectionLabels m 0) :
    reflectionEnd (m := m) 0 u.1 u.2 ≠ x := by
  have h := reflectionEnd_total (m := m) (p := 0) (by decide) hu
  have hd := reflectionEnd_diff (m := m) (p := 0) u.1
  have hD := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1
  have hn : (u.1.1 : ZMod (2*m)) ≠ 0 := zmod_natCast_ne_zero hD.1 (by omega)
  intro he
  apply hn
  cases hb : u.2
  · rw [hb] at he
    linear_combination -hd+h-2*he-hx
  · rw [hb] at he
    linear_combination -hd-h+2*he+hx

theorem reflectionEnd_zero_not_mem {m : ℕ} (hm : 3 ≤ m)
    {u : (ℕ × Bool) × Bool} (hu : u.1 ∈ reflectionLabels m 0) :
    reflectionEnd (m := m) 0 u.1 u.2 ≠ 0 := reflectionEnd_fixed_not_mem hm (by simp) hu

/-- Patch a reflection by dropping some pair labels and inserting a short
list of edges with distinct endpoints outside the retained pairs. -/
theorem nearStarPairing_reflection_patch {m p : ℕ} (hm : 3 ≤ m) (hp : p < 2)
    (P : Finset (ℕ × Bool)) (hP : P ⊆ reflectionLabels m p)
    {k : ℕ} (C : Fin k × Bool ↪ ZMod (2*m))
    (hsep : ∀ (j : Fin k × Bool) (u : (ℕ × Bool) × Bool), u.1 ∈ reflectionLabels m p \ P → C j ≠ reflectionEnd p u.1 u.2)
    (hcard : (reflectionLabels m p).card - P.card + k = m-1) :
    ∃ B : NearStarPairing m, ∀ f,
      pairingSum B f + (∑ d ∈ P, f (d.1 : ZMod (2*m))) =
        (∑ d ∈ reflectionLabels m p, f (d.1 : ZMod (2*m))) +
          (∑ j : Fin k, f (C (j,true)-C (j,false))) := by
  let D := reflectionLabels m p \ P
  let I := D ⊕ Fin k
  let e (v : I × Bool) : ZMod (2*m) :=
    match v.1 with
    | .inl d => reflectionEnd p d.val v.2
    | .inr j => C (j,v.2)
  have hI : Fintype.card I = m-1 := by
    change Fintype.card (D ⊕ Fin k) = _
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,Finset.card_sdiff_of_subset hP]
    exact hcard
  have hinj : Function.Injective e := by
    rintro ⟨d|j,b⟩ ⟨d'|j',b'⟩ h
    · have hD (d : D) : d.val ∈ reflectionLabels m p := (Finset.mem_sdiff.mp d.property).1
      have he := reflectionEnd_injective hm hp (a₁ := (⟨d.val,hD d⟩,b))
        (a₂ := (⟨d'.val,hD d'⟩,b')) h
      exact Prod.ext (congrArg Sum.inl (Subtype.ext (congrArg (fun w : reflectionLabels m p × Bool => w.1.val) he)))
        (congrArg (fun w : reflectionLabels m p × Bool => w.2) he)
    · exact (hsep (j',b') (d.val,b) d.property h.symm).elim
    · exact (hsep (j,b) (d'.val,b') d'.property h).elim
    · exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst (C.injective h))) (congrArg (fun w : Fin k × Bool => w.2) (C.injective h))
  let E : I × Bool ↪ ZMod (2*m) := ⟨e,hinj⟩
  obtain ⟨B,hB⟩ := exists_nearStarPairing_of_card E hI
  refine ⟨B,fun f => ?_⟩
  rw [hB]
  change (∑ j : D ⊕ Fin k, f (E (j,true)-E (j,false))) + _ = _
  rw [Fintype.sum_sum_type]
  have hL : (∑ d : D, f (E (.inl d,true)-E (.inl d,false))) =
      ∑ d ∈ D, f (d.1 : ZMod (2*m)) := by
    simp only [E,Function.Embedding.coeFn_mk,e,reflectionEnd_diff]
    exact Finset.sum_attach D (fun d : ℕ × Bool => f (d.1 : ZMod (2*m)))
  rw [hL]
  have hD := Finset.sum_sdiff hP (f := fun d => f (d.1 : ZMod (2*m)))
  change (∑ d ∈ D, _) + _ = _ at hD
  change (_ + (∑ j : Fin k, f (C (j,true)-C (j,false)))) + _ = _
  omega

/-- Split all reflection labels by difference parity. -/
theorem reflectionLabels_sum_both (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℕ) :
    (∑ d ∈ reflectionLabels m 0, f d.1) + (∑ d ∈ reflectionLabels m 1, f d.1) =
      2*(∑ d ∈ Finset.Icc 1 (m-1), f d) + f m := by
  let D := ((Finset.Icc 1 m) ×ˢ (Finset.univ : Finset Bool)).filter
    fun z => z.1 = m → z.2 = false
  have hU : reflectionLabels m 0 ∪ reflectionLabels m 1 = D := by
    ext z
    simp only [reflectionLabels,D,Finset.mem_filter,Finset.mem_union]
    have he : z.1%2=0 ∨ z.1%2=1 := by omega
    tauto
  have hdisj : Disjoint (reflectionLabels m 0) (reflectionLabels m 1) := by
    rw [Finset.disjoint_left]
    intro d h0 h1
    have h₀ := (Finset.mem_filter.mp h0).2.1
    have h₁ := (Finset.mem_filter.mp h1).2.1
    omega
  rw [← Finset.sum_union hdisj, hU, Finset.sum_filter, Finset.sum_product]
  have hB (d : ℕ) : (∑ b : Bool, if d = m → b = false then f d else 0) =
      f d + if d=m then 0 else f d := by
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
    by_cases hd : d=m <;> simp [hd,two_mul]
  simp only [hB]
  have hD : Finset.Icc 1 m = insert m (Finset.Icc 1 (m-1)) := by
    ext d
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  have hmem : m ∉ Finset.Icc 1 (m-1) := by simp [Finset.mem_Icc]; omega
  rw [hD,Finset.sum_insert hmem]
  have hrest : (∑ d ∈ Finset.Icc 1 (m-1), (f d + if d=m then 0 else f d)) =
      (∑ d ∈ Finset.Icc 1 (m-1), (f d + f d)) := by
    apply Finset.sum_congr rfl
    intro d hd
    have h := (Finset.mem_Icc.mp hd).2
    simp [show d ≠ m by omega]
  simp only [if_pos rfl,add_zero,hrest,Finset.sum_add_distrib,two_mul]
  ac_rfl


/-- The reflection with midpoint zero omits its two fixed points. -/
theorem reflectionLabels_cards (m : ℕ) (hm : 3 ≤ m) :
    (reflectionLabels m 0).card = m-1 ∧ (reflectionLabels m 1).card = m := by
  letI : NeZero (2*m) := ⟨by omega⟩
  have hsum := reflectionLabels_sum_both m (by omega) (fun _ => 1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at hsum
  let P := ((Finset.univ : Finset (ZMod (2*m))).erase 0).erase (m : ZMod (2*m))
  have h0 : (m : ZMod (2*m)) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
  have hz : (m : ZMod (2*m))+(m : ZMod (2*m))=0 := by
    have h := ZMod.natCast_self (2*m)
    push_cast at h
    linear_combination h
  have hP : P.card = 2*m-2 := by
    rw [show P = _ from rfl,Finset.card_erase_of_mem (by simp [h0]),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
    omega
  let f := reflectionEmbedding (p := 0) hm (by decide)
  let g := reflectionEmbedding (p := 1) hm (by decide)
  let f' (x : reflectionLabels m 0 × Bool) : P :=
    ⟨f x, by
      simp only [P,Finset.mem_erase,Finset.mem_univ,and_true]
      exact ⟨reflectionEnd_fixed_not_mem hm hz (u := (x.1.val,x.2)) x.1.property,
        reflectionEnd_zero_not_mem hm (u := (x.1.val,x.2)) x.1.property⟩⟩
  have hL := Fintype.card_le_of_injective f' (fun _ _ h => f.injective (congrArg Subtype.val h))
  have hR := Fintype.card_le_of_injective g g.injective
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,ZMod.card,hP] at hL hR
  omega

end SarvateZhang
