module

public import SarvateZhang.DevelopedStarBase

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- Except at the antipodal distance, a reflection contains each distance
of its own parity twice. -/
def reflectionLabels (m p : ℕ) : Finset (ℕ × Bool) :=
  ((Finset.Icc 1 m) ×ˢ Finset.univ).filter fun z =>
    z.1 % 2 = p ∧ (z.1 = m → z.2 = false)

def reflectionEnd {m : ℕ} (p : ℕ) (z : ℕ × Bool) (b : Bool) : ZMod (2*m) :=
  (((p + z.1) / 2 : ℕ) : ZMod (2*m)) +
    (if z.2 then (m : ZMod (2*m)) else 0) -
    (if b then 0 else (z.1 : ZMod (2*m)))

theorem reflectionEnd_diff {m p : ℕ} (z : ℕ × Bool) :
    reflectionEnd (m := m) p z true - reflectionEnd p z false = (z.1 : ZMod (2*m)) := by
  simp [reflectionEnd]

theorem reflectionEnd_total {m p : ℕ} (hp : p < 2) {z : ℕ × Bool}
    (hz : z ∈ reflectionLabels m p) :
    reflectionEnd (m := m) p z false + reflectionEnd p z true = (p : ZMod (2*m)) := by
  have hpar := (Finset.mem_filter.mp hz).2.1
  have hhalf : (p+z.1)/2 + (p+z.1)/2 = p+z.1 := by omega
  have hmod : (m : ZMod (2*m)) + m = 0 := by
    have h := ZMod.natCast_self (2*m)
    push_cast at h
    linear_combination h
  have hcast := congrArg (fun k : ℕ => (k : ZMod (2*m))) hhalf
  push_cast at hcast
  cases hb : z.2 <;> simp only [reflectionEnd, hb, Bool.false_eq_true, ite_false, ite_true, sub_zero, add_zero]
  · linear_combination hcast
  · linear_combination hcast + hmod

private theorem cast_small_eq {m a b : ℕ} (ha : a < 2*m) (hb : b < 2*m)
    (h : (a : ZMod (2*m)) = (b : ZMod (2*m))) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem reflectionEnd_injective {m p : ℕ} (hm : 3 ≤ m) (hp : p < 2) :
    Function.Injective (fun z : reflectionLabels m p × Bool => reflectionEnd (m := m) p z.1.val z.2) := by
  rintro ⟨⟨⟨a,s⟩,ha⟩,u⟩ ⟨⟨⟨b,t⟩,hb⟩,v⟩ h
  have ha' := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
  have hb' := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
  have ht₁ := reflectionEnd_total hp ha
  have ht₂ := reflectionEnd_total hp hb
  have hd₁ := reflectionEnd_diff (m := m) (p := p) (a,s)
  have hd₂ := reflectionEnd_diff (m := m) (p := p) (b,t)
  change reflectionEnd p (a,s) u = reflectionEnd p (b,t) v at h
  have hae : a < 2*m := by omega
  have hbe : b < 2*m := by omega
  have antipode (hz : ((a+b : ℕ) : ZMod (2*m)) = 0) : a+b = 2*m := by
    obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hk₁ : k ≠ 0 := by intro h; simp [h] at hk; omega
    have hk₂ : k < 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left (2*m) hn
      omega
    have : k = 1 := by omega
    simpa [this] using hk
  have hab : a = b := by
    cases u <;> cases v
    · exact cast_small_eq hae hbe (by linear_combination -hd₁+hd₂+ht₁-ht₂-2*h)
    · have hh := antipode (by push_cast; linear_combination -hd₁-hd₂+ht₁-ht₂-2*h)
      omega
    · have hh := antipode (by push_cast; linear_combination -hd₁-hd₂-ht₁+ht₂+2*h)
      omega
    · exact cast_small_eq hae hbe (by linear_combination -hd₁+hd₂-ht₁+ht₂+2*h)
  subst b
  have hmz : (m : ZMod (2*m)) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
  by_cases ham : a = m
  · subst a
    have hs := (Finset.mem_filter.mp ha).2.2 rfl
    have ht := (Finset.mem_filter.mp hb).2.2 rfl
    change s = false at hs
    change t = false at ht
    subst s
    subst t
    have huv : u = v := by
      cases u <;> cases v
      · rfl
      · exact (hmz (by simpa [h] using hd₁.symm)).elim
      · exact (hmz (by simpa [h] using hd₁.symm)).elim
      · rfl
    subst v
    rfl
  · have huv : u = v := by
      cases u <;> cases v <;> try rfl
      all_goals exfalso
      all_goals
        have hh : ((a+a : ℕ) : ZMod (2*m)) = 0 := by
          push_cast
          first | linear_combination -hd₁-hd₂+ht₁-ht₂-2*h |
            linear_combination -hd₁-hd₂-ht₁+ht₂+2*h
        have hv : a+a < 2*m := by omega
        have he := cast_small_eq hv (by omega : 0 < 2*m) (by simpa using hh)
        omega
    subst v
    have hst : s = t := by
      cases s <;> cases t <;> try rfl
      all_goals exfalso
      all_goals
        apply hmz
        cases u <;> simp [reflectionEnd] at h <;>
          first | linear_combination h | linear_combination -h
    subst t
    rfl

def reflectionEmbedding {m p : ℕ} (hm : 3 ≤ m) (hp : p < 2) :
    reflectionLabels m p × Bool ↪ ZMod (2*m) :=
  ⟨fun z => reflectionEnd p z.1.val z.2, reflectionEnd_injective hm hp⟩

#print axioms reflectionEnd_injective

end SarvateZhang
