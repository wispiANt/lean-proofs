module

public import Green24.Digits

@[expose] public section

namespace Green24

def allowance (m u : Nat) := H m - H (m-u)

theorem bound_internal {C : List Int} {L : List Copy} (st : StrengthenedBelow C.length)
    (nc : C.Nodup) (pos : 0 < C.length) (nl : L.Nodup)
    (ok : ∀ q ∈ L, q.1 ∈ C ∧ q.2 ∈ C ∧ ∃ z ∈ C, weight q = 3*z) :
    L.length ≤ K C.length := by
  have d : Data C [1] [] L :=
    ⟨nc,by decide,by decide,by decide,by simp,pos,by decide,nl,
      fun q h => ⟨(ok q h).1,(ok q h).2.1,.inl (ok q h).2.2⟩⟩
  have i := d.internal st
  have e : Slice L 0 = L := by
    apply List.filter_eq_self.mpr
    intro q h
    obtain ⟨z,_,hz⟩ := (ok q h).2.2
    exact decide_eq_true (by omega)
  unfold cnt at i
  rw [e] at i
  exact i

theorem allowance_bound {m u v t : Nat} (h : Budget m u v t) :
    t ≤ K m + allowance m u + allowance m v := by
  have := remSq m
  unfold Budget bonus at h
  unfold K allowance
  split at h
  · rename_i e
    obtain ⟨rfl,_⟩ := e
    have : H 6 = 12 := rfl
    omega
  · omega

/-- The smaller-size hypothesis also bounds a selected subset of
the outside targets. The empty selection uses the internal theorem. -/
theorem selected {C U V : List Int} {L : List Copy}
    (st : StrengthenedBelow (C.length+1)) (nc : C.Nodup) (pos : 0 < C.length)
    (nu : U.Nodup) (nv : V.Nodup) (ru : ∀ w ∈ U, w%3 = 1) (rv : ∀ w ∈ V, w%3 = 2)
    (nl : L.Nodup) (ok : ∀ q ∈ L, Fits C U V q) :
    L.length ≤ K C.length + allowance C.length U.length + allowance C.length V.length := by
  by_cases h : 0 < U.length + V.length
  · exact allowance_bound (st C U V nc nu nv ru rv (by omega) pos h L nl ok)
  · have u := List.eq_nil_of_length_eq_zero (show U.length = 0 by omega)
    have v := List.eq_nil_of_length_eq_zero (show V.length = 0 by omega)
    subst U V
    simp only [Fits,List.not_mem_nil,or_false] at ok
    exact Nat.le_trans (bound_internal (shorter (by omega) st) nc pos nl ok) (by omega)

structure External (C W : List Int) (e : Int) (L : List Copy) : Prop where
  nw : W.Nodup
  nl : L.Nodup
  residue : ∀ w ∈ W, w%3 = e
  ok : ∀ q ∈ L, q.1 ∈ C ∧ q.2 ∈ C ∧ weight q ∈ W

variable {C U V : List Int} {L M N : List Copy}

theorem join_external (nl : L.Nodup)
    (t : ∀ q ∈ L, q.1 ∈ C ∧ q.2 ∈ C ∧ ∃ z ∈ C, weight q = 3*z)
    (a : External C U 1 M) (b : External C V 2 N) :
    (L++M++N).Nodup ∧ (∀ q ∈ L++M++N, Fits C U V q) := by
  have r₀ (q : Copy) (h : q ∈ L) : weight q % 3 = 0 := by
    obtain ⟨z,_,e⟩ := (t _ h).2.2
    omega
  have r₁ (q : Copy) (h : q ∈ M) := a.residue _ (a.ok q h).2.2
  have r₂ (q : Copy) (h : q ∈ N) := b.residue _ (b.ok q h).2.2
  have nd : (L++M++N).Nodup := by
    simp only [List.nodup_append]
    refine ⟨⟨nl,a.nl,?_⟩,b.nl,?_⟩
    · rintro x hx _ hy rfl
      have := r₀ _ hx
      have := r₁ _ hy
      omega
    · rintro x hx _ hy rfl
      have := r₂ _ hy
      rcases List.mem_append.mp hx with h|h
      · have := r₀ _ h; omega
      · have := r₁ _ h; omega
  have good : ∀ q ∈ L++M++N, Fits C U V q := by
    intro q h
    simp only [List.mem_append] at h
    rcases h with (h|h)|h
    · exact ⟨(t _ h).1,(t _ h).2.1,.inl (t _ h).2.2⟩
    · exact ⟨(a.ok _ h).1,(a.ok _ h).2.1,.inr (.inl (a.ok _ h).2.2)⟩
    · exact ⟨(b.ok _ h).1,(b.ok _ h).2.1,.inr (.inr (b.ok _ h).2.2)⟩
  exact ⟨nd,good⟩

theorem combine_external (st : StrengthenedBelow (C.length+1))
    (nc : C.Nodup) (pos : 0 < C.length) (nl : L.Nodup)
    (t : ∀ q ∈ L, q.1 ∈ C ∧ q.2 ∈ C ∧ ∃ z ∈ C, weight q = 3*z)
    (a : External C U 1 M) (b : External C V 2 N) :
    L.length+M.length+N.length ≤ K C.length + allowance C.length U.length +
      allowance C.length V.length := by
  obtain ⟨nd,good⟩ := join_external nl t a b
  simpa only [List.length_append] using
    selected st nc pos a.nw b.nw a.residue b.residue nd good

theorem External.empty (C : List Int) (e : Int) : External C [] e [] :=
  ⟨by simp,by simp,by simp,by simp⟩

/-- The four subset bounds give the two positive parts simultaneously.
This is the branch gain of INTEGER-CHECKS §3.2. -/
theorem branch_gain (st : StrengthenedBelow (C.length+1))
    (nc : C.Nodup) (pos : 0 < C.length) (nl : L.Nodup)
    (t : ∀ q ∈ L, q.1 ∈ C ∧ q.2 ∈ C ∧ ∃ z ∈ C, weight q = 3*z)
    (a : External C U 1 M) (b : External C V 2 N) :
    L.length + (M.length-allowance C.length U.length) +
      (N.length-allowance C.length V.length) ≤ K C.length := by
  have ab := combine_external st nc pos nl t a b
  have x := combine_external st nc pos nl t a (External.empty C 2)
  have y := combine_external st nc pos nl t (External.empty C 1) b
  have z := bound_internal (shorter (by omega) st) nc pos nl t
  have e : allowance C.length 0 = 0 := by simp [allowance]
  simp only [List.length_nil,e] at x y
  omega

/-- Integer form of the weighted internal estimate. The two weights
may be chosen independently with any common positive denominator. -/
theorem weighted (st : StrengthenedBelow (C.length+1))
    (nc : C.Nodup) (pos : 0 < C.length) (nl : L.Nodup)
    (t : ∀ q ∈ L, q.1 ∈ C ∧ q.2 ∈ C ∧ ∃ z ∈ C, weight q = 3*z)
    (a : External C U 1 M) (b : External C V 2 N)
    (l₁ l₂ r : Nat) (u : l₁ ≤ r) (v : l₂ ≤ r) :
    r*L.length + l₁*M.length + l₂*N.length ≤
      r*K C.length + l₁*allowance C.length U.length + l₂*allowance C.length V.length := by
  have cap (w i j : Nat) (hw : w ≤ r) : w*i ≤ r*(i-j) + w*j := by
    have := Nat.mul_le_mul_right (i-j) hw
    rw [Nat.mul_sub] at this
    omega
  have h := Nat.mul_le_mul_left r (branch_gain st nc pos nl t a b)
  simp only [Nat.mul_add] at h
  have := cap l₁ M.length (allowance C.length U.length) u
  have := cap l₂ N.length (allowance C.length V.length) v
  omega

end Green24
