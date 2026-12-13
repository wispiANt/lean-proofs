module

public import SarvateZhang.ReflectionPairingPatch

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

private theorem reflectionLabel_simple {m p d : ℕ} (h₁ : 1 ≤ d) (h₂ : d ≤ m) (h₃ : d%2=p) :
    (d,false) ∈ reflectionLabels m p := by
  simp [reflectionLabels,h₁,h₂,h₃]

private def onePair {A : Type*} (x y : A) (h : x ≠ y) : Fin 1 × Bool ↪ A :=
  ⟨fun z => if z.2 then y else x, by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have hij : i=j := Subsingleton.elim _ _
    subst j
    cases b <;> cases c <;> simp_all⟩

private def twoPairs {A : Type*} (a b c d : A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Fin 2 × Bool ↪ A :=
  ⟨fun z => if z.1=0 then if z.2 then b else a else if z.2 then d else c, by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    fin_cases i <;> fin_cases j <;> cases u <;> cases v <;>
      simp_all [hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]⟩

private theorem evenReflection_left {m y : ℕ} :
    reflectionEnd (m := m) 0 (2*y,false) false = -(y : ZMod (2*m)) := by
  have h : (0+2*y)/2 = y := by omega
  simp [reflectionEnd,h,Nat.mul_div_cancel_left]
  ring

private theorem evenReflection_right {m y : ℕ} :
    reflectionEnd (m := m) 0 (2*y,false) true = (y : ZMod (2*m)) := by
  have h : (0+2*y)/2 = y := by omega
  simp [reflectionEnd,h,Nat.mul_div_cancel_left]

private theorem excludedEndpoint {m p : ℕ} (hm : 3 ≤ m) (hp : p < 2)
    {P : Finset (ℕ × Bool)} {v u : (ℕ × Bool) × Bool} (hv : v.1 ∈ P)
    (hv' : v.1 ∈ reflectionLabels m p) (hu : u.1 ∈ reflectionLabels m p \ P) :
    reflectionEnd (m := m) p v.1 v.2 ≠ reflectionEnd p u.1 u.2 := by
  intro h
  have he := reflectionEnd_injective hm hp
    (a₁ := (⟨v.1,hv'⟩,v.2)) (a₂ := (⟨u.1,(Finset.mem_sdiff.mp hu).1⟩,u.2)) h
  have he' := congrArg (fun w : reflectionLabels m p × Bool => w.1.val) he
  change v.1 = u.1 at he'
  exact (Finset.mem_sdiff.mp hu).2 (he' ▸ hv)

private theorem cast_ne_zero {m t : ℕ} (ht : 1 ≤ t) (ht' : t < 2*m) :
    (t : ZMod (2*m)) ≠ 0 := zmod_natCast_ne_zero ht ht'

set_option maxHeartbeats 700000 in
theorem exists_nearStarPairings_reflection_odd {r : ℕ} (hr : 4 ≤ r) (ho : r%2=1) :
    ∃ A B : NearStarPairing (3*r), NearStarPairingBalance r A B := by
  let m := 3*r
  let P0 : Finset (ℕ × Bool) := {(2*r,false)}
  let P1 : Finset (ℕ × Bool) := {(r,false)}
  have h0 : (2*r,false) ∈ reflectionLabels m 0 := reflectionLabel_simple (by omega) (by omega) (by omega)
  have h1 : (r,false) ∈ reflectionLabels m 1 := reflectionLabel_simple (by omega) (by omega) ho
  have hcards := reflectionLabels_cards m (by omega)
  let L : Fin 1 × Bool ↪ ZMod (2*m) := onePair 0 (r : ZMod (2*m)) (Ne.symm (cast_ne_zero (by omega) (by omega)))
  let U : Fin 0 × Bool ↪ ZMod (2*m) := ⟨fun z => z.1.elim0,fun z => z.1.elim0⟩
  obtain ⟨A,hA⟩ := nearStarPairing_reflection_patch (by omega) (by decide) P0
    (Finset.singleton_subset_iff.mpr h0) L (by
      rintro ⟨j,b⟩ u hu
      cases b
      · change 0 ≠ _
        exact (reflectionEnd_zero_not_mem (by omega) (Finset.mem_sdiff.mp hu).1).symm
      · change (r : ZMod (2*m)) ≠ _
        rw [← evenReflection_right (m := m) (y := r)]
        exact excludedEndpoint (m := m) (p := 0) (by omega) (by decide)
          (v := ((2*r,false),true)) (u := u) (Finset.mem_singleton_self _) h0 hu)
    (by simp [P0,hcards.1]; omega)
  obtain ⟨B,hB⟩ := nearStarPairing_reflection_patch (by omega) (by decide) P1
    (Finset.singleton_subset_iff.mpr h1) U (fun j => j.1.elim0)
    (by simp [P1,hcards.2])
  refine ⟨A,B,fun f => ?_⟩
  have ha := hA f
  have hb := hB f
  have hL : (∑ j : Fin 1, f (L (j,true)-L (j,false))) = f (r : ZMod (2*m)) := by
    rw [Fintype.sum_unique]
    change f ((r : ZMod (2*m))-0) = f (r : ZMod (2*m))
    rw [sub_zero]
  rw [hL] at ha
  simp only [P0,P1,Finset.sum_singleton,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at ha hb
  have hab := reflectionLabels_sum_both m (by omega) (fun d => f (d : ZMod (2*m)))
  change _ = 2*(∑ d ∈ Finset.Icc 1 (m-1), f (d : ZMod (2*m))) + f (m : ℕ)
  omega

theorem exists_nearStarPairings_reflection_even {r y : ℕ} (hr : 4 ≤ r)
    (hy : y%2=1) (hrel : r=2*y ∨ r=4*y) :
    ∃ A B : NearStarPairing (3*r), NearStarPairingBalance r A B := by
  let m := 3*r
  have hy0 : 1 ≤ y := by omega
  have hyr : y < r := by omega
  let P0 : Finset (ℕ × Bool) := {(2*r,false),(2*y,false)}
  let P1 : Finset (ℕ × Bool) := {(y,false),(r+y,false)}
  have h0r : (2*r,false) ∈ reflectionLabels m 0 := reflectionLabel_simple (by omega) (by omega) (by omega)
  have h0y : (2*y,false) ∈ reflectionLabels m 0 := reflectionLabel_simple (by omega) (by omega) (by omega)
  have h1y : (y,false) ∈ reflectionLabels m 1 := reflectionLabel_simple hy0 (by omega) hy
  have h1r : (r+y,false) ∈ reflectionLabels m 1 := reflectionLabel_simple (by omega) (by omega) (by omega)
  have hD0 : (2*r,false) ≠ (2*y,false) := by simp; omega
  have hD1 : (y,false) ≠ (r+y,false) := by simp; omega
  have hp0 : P0 ⊆ reflectionLabels m 0 := Finset.insert_subset_iff.mpr ⟨h0r,Finset.singleton_subset_iff.mpr h0y⟩
  have hp1 : P1 ⊆ reflectionLabels m 1 := Finset.insert_subset_iff.mpr ⟨h1y,Finset.singleton_subset_iff.mpr h1r⟩
  have hcards := reflectionLabels_cards m (by omega)
  have sep0r (v u : Bool) : reflectionEnd (m := m) 0 (2*r,false) v ≠ reflectionEnd 0 (2*y,false) u := by
    intro h
    exact hD0 (congrArg (fun w : reflectionLabels m 0 × Bool => w.1.val)
      (reflectionEnd_injective (by omega) (by decide) (a₁ := (⟨_,h0r⟩,v)) (a₂ := (⟨_,h0y⟩,u)) h))
  have hY0 : (y : ZMod (2*m)) ≠ 0 := cast_ne_zero hy0 (by omega)
  have hR0 : (r : ZMod (2*m)) ≠ 0 := cast_ne_zero (by omega) (by omega)
  have hYneg : (y : ZMod (2*m)) ≠ -(y : ZMod (2*m)) := by
    intro h
    exact cast_ne_zero (m := m) (t := 2*y) (by omega) (by omega) (by push_cast; linear_combination h)
  have hYR : (y : ZMod (2*m)) ≠ (r : ZMod (2*m)) := by
    simpa only [evenReflection_right] using (sep0r true true).symm
  have hYnR : -(y : ZMod (2*m)) ≠ (r : ZMod (2*m)) := by
    simpa only [evenReflection_right,evenReflection_left] using (sep0r true false).symm
  let L : Fin 2 × Bool ↪ ZMod (2*m) :=
    twoPairs 0 (y : ZMod (2*m)) (-(y : ZMod (2*m))) (r : ZMod (2*m))
      hY0.symm (fun h => hY0 (neg_eq_zero.mp h.symm)) hR0.symm hYneg hYR hYnR
  let t : Bool := decide (r=4*y)
  let a := reflectionEnd (m := m) 1 (y,false) t
  let b := reflectionEnd (m := m) 1 (r+y,false) true
  have hab : a ≠ b := by
    intro h
    exact hD1 (congrArg (fun w : reflectionLabels m 1 × Bool => w.1.val)
      (reflectionEnd_injective (by omega) (by decide) (a₁ := (⟨_,h1y⟩,t)) (a₂ := (⟨_,h1r⟩,true)) h))
  let U : Fin 1 × Bool ↪ ZMod (2*m) := onePair a b hab
  have hd : b-a = (2*y : ℕ) := by
    rcases hrel with h|h
    · have ht : r ≠ 4*y := by omega
      simp only [a,b,t,ht,decide_false,reflectionEnd,Bool.false_eq_true,ite_false,ite_true,add_zero,sub_zero]
      have he : (1+(r+y))/2 + y = (1+y)/2 + 2*y := by omega
      have hc := congrArg (fun k : ℕ => (k : ZMod (2*m))) he
      push_cast at hc ⊢
      linear_combination hc
    · simp only [a,b,t,h,decide_true,reflectionEnd,Bool.false_eq_true,ite_false,ite_true,add_zero,sub_zero]
      have he : (1+(4*y+y))/2 = (1+y)/2 + 2*y := by omega
      have hc := congrArg (fun k : ℕ => (k : ZMod (2*m))) he
      push_cast at hc ⊢
      linear_combination hc
  obtain ⟨A,hA⟩ := nearStarPairing_reflection_patch (by omega) (by decide) P0 hp0 L (by
      rintro ⟨j,b⟩ u hu
      fin_cases j <;> cases b
      · change 0 ≠ _
        exact (reflectionEnd_zero_not_mem (by omega) (Finset.mem_sdiff.mp hu).1).symm
      · change (y : ZMod (2*m)) ≠ _
        rw [← evenReflection_right (m := m) (y := y)]
        exact excludedEndpoint (m := m) (p := 0) (by omega) (by decide)
          (v := ((2*y,false),true)) (u := u) (by simp [P0]) h0y hu
      · change -(y : ZMod (2*m)) ≠ _
        rw [← evenReflection_left (m := m) (y := y)]
        exact excludedEndpoint (m := m) (p := 0) (by omega) (by decide)
          (v := ((2*y,false),false)) (u := u) (by simp [P0]) h0y hu
      · change (r : ZMod (2*m)) ≠ _
        rw [← evenReflection_right (m := m) (y := r)]
        exact excludedEndpoint (m := m) (p := 0) (by omega) (by decide)
          (v := ((2*r,false),true)) (u := u) (by simp [P0]) h0r hu)
    (by simp [P0,Finset.card_insert_of_notMem,hD0,hcards.1]; omega)
  obtain ⟨B,hB⟩ := nearStarPairing_reflection_patch (by omega) (by decide) P1 hp1 U (by
      rintro ⟨j,v⟩ u hu
      cases v
      · exact excludedEndpoint (m := m) (p := 1) (by omega) (by decide) (v := ((y,false),t)) (u := u) (by simp [P1]) h1y hu
      · exact excludedEndpoint (m := m) (p := 1) (by omega) (by decide) (v := ((r+y,false),true)) (u := u) (by simp [P1]) h1r hu)
    (by simp [P1,Finset.card_insert_of_notMem,hD1,hcards.2]; omega)
  refine ⟨A,B,fun f => ?_⟩
  have ha := hA f
  have hb := hB f
  rw [show (∑ j : Fin 2, f (L (j,true)-L (j,false))) = f (y : ZMod (2*m)) + f (r+y : ℕ) by
    rw [Fin.sum_univ_two]
    change f ((y : ZMod (2*m))-0) + f ((r : ZMod (2*m))-(-(y : ZMod (2*m)))) = _
    rw [sub_zero,sub_neg_eq_add,Nat.cast_add]] at ha
  rw [show (∑ j : Fin 1, f (U (j,true)-U (j,false))) = f (2*y : ℕ) by
    rw [Fintype.sum_unique]
    change f (b-a) = _
    rw [hd]] at hb
  simp only [P0,P1,Finset.sum_insert (show (2*r,false) ∉ ({(2*y,false)} : Finset (ℕ × Bool)) by simpa using hD0),
    Finset.sum_insert (show (y,false) ∉ ({(r+y,false)} : Finset (ℕ × Bool)) by simpa using hD1),
    Finset.sum_singleton] at ha hb
  have he := reflectionLabels_sum_both m (by omega) (fun d => f (d : ZMod (2*m)))
  change _ = 2*(∑ d ∈ Finset.Icc 1 (m-1), f (d : ZMod (2*m))) + f (m : ℕ)
  omega

theorem exists_nearStarPairings {r : ℕ} (hr : 4 ≤ r) :
    ∃ A B : NearStarPairing (3*r), NearStarPairingBalance r A B := by
  by_cases h : r%2=1
  · exact exists_nearStarPairings_reflection_odd hr h
  · by_cases h2 : r%4=2
    · exact exists_nearStarPairings_reflection_even hr (y := r/2) (by omega) (Or.inl (by omega))
    · by_cases h4 : r%8=4
      · exact exists_nearStarPairings_reflection_even hr (y := r/4) (by omega) (Or.inr (by omega))
      · exact exists_nearStarPairings_skolem hr (by omega)

#print axioms exists_nearStarPairings

end SarvateZhang
