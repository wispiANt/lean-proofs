module

public import SarvateZhang.NearMatchingOrbits
public import SarvateZhang.Cyclic

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- On the patch, reflect positive and negative labels separately.
Outside it, pair opposite labels. The half-length set P is closed under
the reflection, which can be instantiated with either ordinary patch. -/
theorem exists_nearMatchings_patched {n h k m : ℕ} [NeZero n] (hn : n % 2 = 1)
    (hk : k % 2 = 1) (hh : h ≤ k) (hkn : 2 * h + k ≤ n) (hkm : k + 2 * m ≤ n)
    (P S : Finset ℕ) (hP : P ⊆ Finset.Icc 1 ((n - 1) / 2)) (hS : S ⊆ P)
    (hSm : ∀ d ∈ S, d ≤ m) (hclose : ∀ d ∈ P, d < k ∧ k - d ∈ P) :
    ∃ F : Fin h → Equiv.Perm (ZMod n),
      (∀ i, Function.Involutive (F i)) ∧
      (∀ i x, F i x = x ↔ x = (i.val : ZMod n)) ∧
      (∀ i j x, F i x = F j x → i = j) ∧
      (∀ i x d, F i x ≠ x → d ∈ S →
        F i x - x ≠ (d : ZMod n) + d ∧ F i x - x ≠ -((d : ZMod n) + d)) := by
  classical
  let D := Finset.Icc 1 ((n - 1) / 2)
  let V := Option (D × Bool)
  let sgn : V → ZMod n
    | none => 0
    | some (a, false) => (a.val : ZMod n)
    | some (a, true) => -(a.val : ZMod n)
  have hr (x : D) : 1 ≤ x.val ∧ x.val ≤ (n - 1) / 2 := Finset.mem_Icc.mp x.property
  have hn0 (x : D) : (x.val : ZMod n) ≠ 0 := zmod_natCast_ne_zero (hr x).1 (by have := hr x; omega)
  have hv (x : D) : (x.val : ZMod n).val = x.val := ZMod.val_natCast_of_lt (by have := hr x; omega)
  have hv' (x : D) : (-(x.val : ZMod n)).val = n - x.val := by
    rw [zmod_val_neg_of_ne _ (hn0 x), hv]
  have hi : Function.Injective sgn := by
    intro x y he
    rcases x with _ | ⟨a, sa⟩ <;> rcases y with _ | ⟨b, sb⟩
    · rfl
    · cases sb <;> simp [sgn, hn0 b, Ne.symm (hn0 b)] at he
    · cases sa <;> simp [sgn, hn0 a] at he
    · have hvEq := congrArg ZMod.val he
      have ha := hr a
      have hb := hr b
      cases sa <;> cases sb <;> simp only [sgn, hv, hv'] at hvEq
      · rw [show a = b from Subtype.ext hvEq]
      · omega
      · omega
      · rw [show a = b from Subtype.ext (by omega)]
  have hcard : Fintype.card V = Fintype.card (ZMod n) := by
    simp [V, D, Nat.card_Icc, Fintype.card_prod, ZMod.card]
    omega
  let e : V ≃ ZMod n := Equiv.ofBijective sgn
    ((Fintype.bijective_iff_injective_and_card sgn).mpr ⟨hi, hcard⟩)
  let mate (x : D) (hx : x.val ∈ P) : D := ⟨k - x.val, hP (hclose x.val hx).2⟩
  have hmem (x : D) (hx : x.val ∈ P) : (mate x hx).val ∈ P := (hclose x.val hx).2
  have hmate (x : D) (hx : x.val ∈ P) : mate (mate x hx) (hmem x hx) = x := by
    apply Subtype.ext
    have hl := (hclose x.val hx).1
    change k - (k - x.val) = x.val
    omega
  let p : V → V
    | none => none
    | some (x, t) => if hx : x.val ∈ P then some (mate x hx, t) else some (x, !t)
  have hp : Function.Involutive p := by
    intro x
    rcases x with _ | ⟨a, t⟩
    · rfl
    · by_cases ha : a.val ∈ P
      · simp [p, ha, hmem a ha, hmate a ha]
      · simp [p, ha]
  have hfix (x : V) : p x = x ↔ x = none := by
    rcases x with _ | ⟨a, t⟩
    · rfl
    · by_cases ha : a.val ∈ P
      · have hne : mate a ha ≠ a := by
          intro he
          have hh := congrArg Subtype.val he
          change k - a.val = a.val at hh
          have hle := (hclose a.val ha).1
          omega
        simp only [p, ha, dite_true, reduceCtorEq, iff_false]
        exact fun he => hne (congrArg Prod.fst (Option.some.inj he))
      · cases t <;> simp only [p, ha, dite_false, Bool.not_false, Bool.not_true, reduceCtorEq, iff_false] <;>
          intro he <;> exact Bool.noConfusion (congrArg Prod.snd (Option.some.inj he))
  let base (x : ZMod n) := e (p (e.symm x))
  have hbase : Function.Involutive base := by
    intro x
    rw [show base (base x) = e (p (p (e.symm x))) by simp [base], hp (e.symm x), Equiv.apply_symm_apply]
  have he0 : e none = 0 := rfl
  have hbfix (x : ZMod n) : base x = x ↔ x = 0 := by
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [← he0]
    simp [base, hfix]
  have hbcenter (x : ZMod n) :
      base x + x = 0 ∨ base x + x = (k : ZMod n) ∨ base x + x = -(k : ZMod n) := by
    obtain ⟨x, rfl⟩ := e.surjective x
    simp only [base, Equiv.symm_apply_apply]
    change sgn (p x) + sgn x = 0 ∨ sgn (p x) + sgn x = (k : ZMod n) ∨
      sgn (p x) + sgn x = -(k : ZMod n)
    rcases x with _ | ⟨a, t⟩
    · simp [p, sgn]
    · by_cases ha : a.val ∈ P
      · have hsum : ((mate a ha).val : ZMod n) + (a.val : ZMod n) = k := by
          simp [mate, Nat.cast_sub (hclose a.val ha).1.le]
        cases t <;> simp [p, ha, sgn, hsum, ← neg_add]
      · cases t <;> simp [p, ha, sgn]
  refine exists_nearMatchings_from_base hn hk hh hkn base hbase hbfix hbcenter S ?_
  intro x d hx hd
  obtain ⟨x, rfl⟩ := e.surjective x
  rcases x with _ | ⟨a, t⟩
  · exact (hx he0).elim
  simp only [base, Equiv.symm_apply_apply]
  change sgn (p (some (a, t))) - sgn (some (a, t)) ≠ (d : ZMod n) + d ∧
    sgn (p (some (a, t))) - sgn (some (a, t)) ≠ -((d : ZMod n) + d)
  by_cases ha : a.val ∈ P
  · let z := mate a ha
    have hkEq : z.val + a.val = k := by
      change k - a.val + a.val = k
      have hl := (hclose a.val ha).1
      omega
    have ha0 := (hr a).1
    have hz0 := (hr z).1
    let A := max a.val z.val - min a.val z.val
    have hAlt : A < k ∧ A % 2 = 1 := by dsimp [A]; omega
    have hgood := oddDifference_avoids_doubledHalfLength hkm hAlt.1 hAlt.2 (hSm d hd)
    have hdiff : (z.val : ZMod n) - (a.val : ZMod n) = (A : ZMod n) ∨
        (z.val : ZMod n) - (a.val : ZMod n) = -(A : ZMod n) := by
      by_cases he : a.val ≤ z.val
      · left
        simp [A, max_eq_right he, min_eq_left he, Nat.cast_sub he]
      · have hc : z.val ≤ a.val := by omega
        right
        simp [A, max_eq_left hc, min_eq_right hc, Nat.cast_sub hc]
    have hnegGood : (-(A : ZMod n)) ≠ (d : ZMod n) + d ∧
        (-(A : ZMod n)) ≠ -((d : ZMod n) + d) := by
      exact ⟨fun h => hgood.2 (by linear_combination -h), fun h => hgood.1 (neg_inj.mp h)⟩
    cases t
    · change sgn (p (some (a, false))) - sgn (some (a, false)) ≠ _ ∧ _
      simp only [p, ha, dite_true, sgn]
      change (z.val : ZMod n) - (a.val : ZMod n) ≠ _ ∧ _
      rcases hdiff with h | h <;> rw [h]
      · exact hgood
      · exact hnegGood
    · change sgn (p (some (a, true))) - sgn (some (a, true)) ≠ _ ∧ _
      simp only [p, ha, dite_true, sgn]
      change -(z.val : ZMod n) - -(a.val : ZMod n) ≠ _ ∧ _
      rw [show -(z.val : ZMod n) - -(a.val : ZMod n) = -((z.val : ZMod n) - a.val) by abel]
      rcases hdiff with h | h <;> rw [h]
      · exact hnegGood
      · simpa using hgood
  · let b : D := ⟨d, hP (hS hd)⟩
    have hneq : a ≠ b := fun he => ha (he.symm ▸ hS hd)
    have hvalid (sa sb : Bool) : sgn (some (a, sa)) ≠ sgn (some (b, sb)) :=
      fun he => hneq (congrArg Prod.fst (Option.some.inj (hi he)))
    have hcast : (a.val : ZMod n) ≠ (d : ZMod n) := hvalid false false
    have hcast' : (a.val : ZMod n) ≠ -(d : ZMod n) := hvalid false true
    have dbl := (zmod_double_bijective (n := n) (by rw [Nat.odd_iff]; exact hn)).1
    have hneg : -(a.val : ZMod n) ≠ (d : ZMod n) := fun he => hcast' (by linear_combination -he)
    have hpos (x : ZMod n) (h : x ≠ (d : ZMod n)) (h' : x ≠ -(d : ZMod n)) :
        x + x ≠ (d : ZMod n) + d ∧ x + x ≠ -((d : ZMod n) + d) :=
      ⟨fun he => h (dbl he), fun he => h' (dbl (by
        change x + x = -(d : ZMod n) + -(d : ZMod n)
        rw [← neg_add]
        exact he))⟩
    cases t
    · simp only [p, ha, dite_false, Bool.not_false, sgn]
      rw [show -(a.val : ZMod n) - a.val = -(a.val : ZMod n) + -(a.val : ZMod n) by abel]
      exact hpos _ hneg (fun h => hcast (neg_inj.mp h))
    · simp only [p, ha, dite_false, Bool.not_true, sgn]
      rw [sub_neg_eq_add]
      exact hpos _ hcast hcast'

#print axioms exists_nearMatchings_patched

end SarvateZhang
