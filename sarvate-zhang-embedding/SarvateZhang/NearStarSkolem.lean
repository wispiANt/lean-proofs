module

public import SarvateZhang.DevelopedStarBase
public import SarvateZhang.Skolem

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

def evenOddEnd (m d : ℕ) (b : Bool) : ℕ :=
  if d % 2 = 0 then if b then d/2 else 2*m-d/2
  else if b then m+d/2 else m-1-d/2

private theorem evenOddEnd_lt {m d : ℕ} (hd : 1 ≤ d ∧ d < m) (b : Bool) :
    evenOddEnd m d b < 2*m := by
  cases b <;> simp [evenOddEnd] <;> split_ifs <;> omega

private theorem evenOddEnd_injective {m : ℕ} :
    Function.Injective (fun v : Finset.Icc 1 (m-1) × Bool => evenOddEnd m v.1.val v.2) := by
  rintro ⟨⟨d,hd⟩,b⟩ ⟨⟨d',hd'⟩,b'⟩ h
  have hd := Finset.mem_Icc.mp hd
  have hd' := Finset.mem_Icc.mp hd'
  change 1 ≤ d ∧ d ≤ m-1 at hd
  change 1 ≤ d' ∧ d' ≤ m-1 at hd'
  change evenOddEnd m d b = evenOddEnd m d' b' at h
  cases b <;> cases b' <;> simp only [evenOddEnd, Bool.false_eq_true, ite_false, ite_true] at h
  all_goals split_ifs at h
  all_goals first | exact Prod.ext (Subtype.ext (show d=d' by omega)) rfl | omega

/-- An even/odd starter with the nonantipodal differences once each. -/
def evenOddEmbedding (m : ℕ) : Finset.Icc 1 (m-1) × Bool ↪ ZMod (2*m) :=
  ⟨fun v => (evenOddEnd m v.1.val v.2 : ZMod (2*m)), by
    intro v w h
    have hv := Finset.mem_Icc.mp v.1.property
    have hw := Finset.mem_Icc.mp w.1.property
    apply evenOddEnd_injective
    change (evenOddEnd m v.1.val v.2 : ZMod (2*m)) = (evenOddEnd m w.1.val w.2 : ZMod (2*m)) at h
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (evenOddEnd_lt (by omega) v.2),
      Nat.mod_eq_of_lt (evenOddEnd_lt (by omega) w.2)] at h⟩

theorem evenOddEmbedding_diff {m : ℕ} (d : Finset.Icc 1 (m-1)) :
    evenOddEmbedding m (d,true) - evenOddEmbedding m (d,false) = (d.val : ZMod (2*m)) := by
  have hd := Finset.mem_Icc.mp d.property
  have hz := ZMod.natCast_self (2*m)
  change (evenOddEnd m d.val true : ZMod (2*m)) - (evenOddEnd m d.val false : ZMod (2*m)) = _
  by_cases h : d.val % 2 = 0
  · simp only [evenOddEnd,h,ite_true,Bool.false_eq_true,ite_false]
    rw [Nat.cast_sub (by omega)]
    push_cast at hz ⊢
    have hh : d.val/2+d.val/2=d.val := by omega
    have he := congrArg (fun k : ℕ => (k : ZMod (2*m))) hh
    push_cast at he
    linear_combination he-hz
  · simp only [evenOddEnd,h,ite_false,ite_true,Bool.false_eq_true]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have hh : d.val/2+d.val/2+1=d.val := by omega
    have he := congrArg (fun k : ℕ => (k : ZMod (2*m))) hh
    push_cast at he
    linear_combination he

/-- An ordinary Skolem sequence gives a cyclic matching at all differences
through the antipodal one. Any selected labels can be retained. -/
theorem exists_skolemStarEmbedding {m : ℕ} (hm : m % 4 = 0 ∨ m % 4 = 1)
    (D : Finset ℕ) (hD : D ⊆ Finset.Icc 1 m) :
    ∃ B : D × Bool ↪ ZMod (2*m), ∀ d : D, B (d,true)-B (d,false) = (d.val : ZMod (2*m)) := by
  obtain ⟨a,ha⟩ := skolem_exists m hm
  let v (z : D × Bool) := a z.1.val + if z.2 then z.1.val else 0
  have hRange (z : D × Bool) : 1 ≤ v z ∧ v z ≤ 2*m := by
    obtain ⟨hd,hm'⟩ := Finset.mem_Icc.mp (hD z.1.property)
    have h := ha.1 z.1.val hd hm'
    cases hb : z.2 <;> simp only [v,hb,Bool.false_eq_true,ite_false,ite_true,add_zero] <;> omega
  have hInjective : Function.Injective v := by
    rintro ⟨d,b⟩ ⟨e,c⟩ h
    obtain ⟨hd,hd'⟩ := Finset.mem_Icc.mp (hD d.property)
    obtain ⟨he,he'⟩ := Finset.mem_Icc.mp (hD e.property)
    cases b <;> cases c <;> simp only [v,Bool.false_eq_true,ite_false,ite_true,add_zero] at h
    · exact Prod.ext (Subtype.ext (ha.2.1 d e hd hd' he he' h)) rfl
    · exact (ha.2.2.2.1 d e hd hd' he he' h).elim
    · exact (ha.2.2.2.1 e d he he' hd hd' h.symm).elim
    · exact Prod.ext (Subtype.ext (ha.2.2.1 d e hd hd' he he' h)) rfl
  let B : D × Bool ↪ ZMod (2*m) := ⟨fun z => (v z : ZMod (2*m)), by
    intro x y hxy
    apply hInjective
    have hh : (v x : ZMod (2*m)) = (v y : ZMod (2*m)) := hxy
    rw [ZMod.natCast_eq_natCast_iff'] at hh
    obtain ⟨hx₁,hx₂⟩ := hRange x
    obtain ⟨hy₁,hy₂⟩ := hRange y
    by_cases hx : v x = 2*m <;> by_cases hy : v y = 2*m
    · exact hx.trans hy.symm
    · rw [hx,Nat.mod_self,Nat.mod_eq_of_lt (by omega : v y < 2*m)] at hh
      omega
    · rw [hy,Nat.mod_self,Nat.mod_eq_of_lt (by omega : v x < 2*m)] at hh
      omega
    · rwa [Nat.mod_eq_of_lt (by omega : v x < 2*m),Nat.mod_eq_of_lt (by omega : v y < 2*m)] at hh⟩
  refine ⟨B,fun d => ?_⟩
  change ((a d.val + d.val : ℕ) : ZMod (2*m)) - (a d.val : ZMod (2*m)) = _
  push_cast
  ring

#print axioms exists_skolemStarEmbedding

end SarvateZhang
