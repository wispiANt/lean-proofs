module

public import SarvateZhang.RestrictedCopies

@[expose] public section

namespace SarvateZhang

variable {n : ℕ} [NeZero n]

/-- Starts left in the first and second difference classes after removing
the consecutive core triples. -/
def consecutiveStarts (n : ℕ) [NeZero n] (d : Fin 2) : Finset (ZMod n) :=
  Finset.univ.filter fun x =>
    if d = 0 then x.val % 3 = 2 else x.val % 3 ≠ 0

def consecutiveResidual {W : Type*} [DecidableEq W] (n : ℕ) [NeZero n] (u : W) :
    Blocks (ZMod n ⊕ W) :=
  restrictedCopy u 1 (consecutiveStarts n 0) +
    restrictedCopy u 2 (consecutiveStarts n 1)

private theorem val_sub_small (x : ZMod n) {d : ℕ} (hd : d < n) :
    (x - (d : ZMod n)).val = if d ≤ x.val then x.val - d else n + x.val - d := by
  have hcast := ZMod.val_natCast_of_lt hd
  by_cases hx : d ≤ x.val
  · rw [ite_eq_left hx, ZMod.val_sub (hcast.symm ▸ hx), hcast]
  · rw [ite_eq_right hx]
    have hmod : (n + x.val - d) % n = n + x.val - d := by
      exact Nat.mod_eq_of_lt (by omega)
    have he : (x - (d : ZMod n)) = ((n + x.val - d : ℕ) : ZMod n) := by
      have h : (((n + x.val - d : ℕ) : ZMod n)) + d = (n : ZMod n) + x := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : d ≤ n + x.val),
          Nat.cast_add, ZMod.natCast_zmod_val]
      rw [ZMod.natCast_self, zero_add] at h
      exact (sub_eq_iff_eq_add.mpr h.symm)
    rw [he, ZMod.val_natCast, hmod]

private theorem one_ne_zero_core (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  simpa only [Nat.cast_one] using zmod_natCast_ne_zero (n := n) (d := 1) (by decide) (by omega)

private theorem two_ne_zero_core (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  exact zmod_natCast_ne_zero (n := n) (d := 2) (by decide) (by omega)

theorem isTripleSystem_consecutiveResidual {W : Type*} [DecidableEq W]
    (hn : 3 ≤ n) (u : W) : IsTripleSystem (consecutiveResidual n u) := by
  unfold consecutiveResidual
  exact (isTripleSystem_restrictedCopy u (one_ne_zero_core hn) (consecutiveStarts n 0)).add
    (isTripleSystem_restrictedCopy u (two_ne_zero_core hn) (consecutiveStarts n 1))

theorem pairMultiplicity_consecutiveResidual_mixed {W : Type*} [DecidableEq W]
    (hn : 3 ≤ n) (hn5 : n % 6 = 5) (u v : W) (x : ZMod n) :
    pairMultiplicity (consecutiveResidual n u) (.inl x) (.inr v) =
      if v = u ∧ x ≠ 0 then 2 else 0 := by
  rw [consecutiveResidual, pairMultiplicity_add,
    pairMultiplicity_restrictedCopy_mixed u (one_ne_zero_core hn) (consecutiveStarts n 0) x v,
    pairMultiplicity_restrictedCopy_mixed u (two_ne_zero_core hn) (consecutiveStarts n 1) x v]
  by_cases hv : v = u
  · simp only [hv, true_and, ite_true, consecutiveStarts, Finset.mem_filter, Finset.mem_univ,
      Fin.zero_eta, Fin.isValue, reduceCtorEq, ↓reduceIte]
    have h0 : x = 0 ↔ x.val = 0 := (ZMod.val_eq_zero x).symm
    have hx := ZMod.val_lt x
    have h1 := val_sub_small x (d := 1) (by omega)
    simp only [Nat.cast_one] at h1
    have h2 := val_sub_small x (d := 2) (by omega)
    simp only [Nat.cast_ofNat] at h2
    rw [h1, h2]
    simp only [ne_eq, h0]
    split_ifs <;> omega
  · simp [hv]

theorem pairMultiplicity_consecutiveResidual_new {W : Type*} [DecidableEq W]
    (u : W) {x y : W} (hxy : x ≠ y) :
    pairMultiplicity (consecutiveResidual n u) (.inr x) (.inr y) = 0 := by
  simp [consecutiveResidual, pairMultiplicity_add, pairMultiplicity_restrictedCopy_new, hxy]

/-- Consecutive triples beginning at old positions congruent to zero modulo
three, including the last triple which wraps through the old hub zero. -/
def consecutiveTriangles (n : ℕ) [NeZero n] : Blocks (ZMod n) :=
  restrictedDevelopment {0, 1, 2} (Finset.univ.filter fun x : ZMod n => x.val % 3 = 0)

private theorem one_ne_two_core (hn : 3 ≤ n) : (1 : ZMod n) ≠ 2 := by
  intro h
  have h' : (1 : ZMod n) = 0 := by linear_combination -h
  exact one_ne_zero_core hn h'

theorem isTripleSystem_consecutiveTriangles (hn : 5 ≤ n) :
    IsTripleSystem (consecutiveTriangles n) := by
  apply isTripleSystem_restrictedDevelopment
  simp [Finset.card_insert_of_notMem, one_ne_zero_core (n := n) (by omega : 3 ≤ n),
    two_ne_zero_core (n := n) (by omega : 3 ≤ n), one_ne_two_core (by omega : 3 ≤ n),
    Ne.symm (one_ne_zero_core (n := n) (by omega : 3 ≤ n)),
    Ne.symm (two_ne_zero_core (n := n) (by omega : 3 ≤ n))]

private theorem consecutiveTriangles_count (hn : 5 ≤ n) (x y : ZMod n) :
    pairMultiplicity (consecutiveTriangles n) x y =
      (if x.val % 3 = 0 ∧ y - x ∈ ({0, 1, 2} : Finset (ZMod n)) then 1 else 0) +
      (if (x - 1).val % 3 = 0 ∧ y - x + 1 ∈ ({0, 1, 2} : Finset (ZMod n)) then 1 else 0) +
      (if (x - 2).val % 3 = 0 ∧ y - x + 2 ∈ ({0, 1, 2} : Finset (ZMod n)) then 1 else 0) := by
  rw [consecutiveTriangles, pairMultiplicity_restrictedDevelopment,
    Finset.sum_insert (show (0 : ZMod n) ∉ ({1, 2} : Finset (ZMod n)) by
      simp [Ne.symm (one_ne_zero_core (n := n) (by omega : 3 ≤ n)),
        Ne.symm (two_ne_zero_core (n := n) (by omega : 3 ≤ n))]),
    Finset.sum_insert (show (1 : ZMod n) ∉ ({2} : Finset (ZMod n)) by
      simp [one_ne_two_core (by omega : 3 ≤ n)]), Finset.sum_singleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, add_assoc]
  rw [show y - (x - 1) = y - x + 1 by abel, show y - (x - 2) = y - x + 2 by abel]

private theorem consecutiveTriangles_forward_one (hn : 5 ≤ n) (hn5 : n % 6 = 5)
    (x : ZMod n) :
    pairMultiplicity (consecutiveTriangles n) x (x + 1) =
      if x.val % 3 ≠ 2 then 1 else 0 := by
  have hn3 : (3 : ZMod n) ≠ 0 :=
    zmod_natCast_ne_zero (n := n) (d := 3) (by decide) (by omega)
  have h31 : (3 : ZMod n) ≠ 1 := fun h => two_ne_zero_core (n := n) (by omega) (by linear_combination h)
  have h32 : (3 : ZMod n) ≠ 2 := fun h => one_ne_zero_core (n := n) (by omega) (by linear_combination h)
  have hshift : (x - 1).val % 3 = 0 ↔ x.val % 3 = 1 := by
    have h1 := val_sub_small x (d := 1) (by omega)
    simp only [Nat.cast_one] at h1
    rw [h1]
    have hx := x.val_lt
    split_ifs <;> omega
  rw [consecutiveTriangles_count hn]
  simp only [add_sub_cancel_left, show (1 : ZMod n) + 1 = 2 by ring,
    show (1 : ZMod n) + 2 = 3 by ring, Finset.mem_insert, Finset.mem_singleton, hshift]
  simp only [or_true, true_or, and_true, hn3, h31, h32, or_false, and_false, ite_false, add_zero]
  split_ifs <;> omega

private theorem consecutiveTriangles_forward_two (hn : 5 ≤ n) (x : ZMod n) :
    pairMultiplicity (consecutiveTriangles n) x (x + 2) =
      if x.val % 3 = 0 then 1 else 0 := by
  have h3 : (3 : ZMod n) ≠ 0 :=
    zmod_natCast_ne_zero (n := n) (d := 3) (by decide) (by omega)
  have h4 : (4 : ZMod n) ≠ 0 :=
    zmod_natCast_ne_zero (n := n) (d := 4) (by decide) (by omega)
  have h31 : (3 : ZMod n) ≠ 1 := fun h => two_ne_zero_core (n := n) (by omega) (by linear_combination h)
  have h32 : (3 : ZMod n) ≠ 2 := fun h => one_ne_zero_core (n := n) (by omega) (by linear_combination h)
  have h41 : (4 : ZMod n) ≠ 1 := fun h => h3 (by linear_combination h)
  have h42 : (4 : ZMod n) ≠ 2 := fun h => two_ne_zero_core (n := n) (by omega) (by linear_combination h)
  rw [consecutiveTriangles_count hn]
  simp only [add_sub_cancel_left, show (2 : ZMod n) + 1 = 3 by ring,
    show (2 : ZMod n) + 2 = 4 by ring, Finset.mem_insert, Finset.mem_singleton]
  simp [h3, h31, h32, h4, h41, h42]

private theorem consecutiveTriangles_off_core (hn : 5 ≤ n) {x y : ZMod n} (hne : x ≠ y)
    (hf1 : y ≠ x + 1) (hf2 : y ≠ x + 2) (hb1 : x ≠ y + 1) (hb2 : x ≠ y + 2) :
    pairMultiplicity (consecutiveTriangles n) x y = 0 := by
  rw [consecutiveTriangles_count hn]
  have h0 : y - x ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
  have h1 : y - x ≠ 1 := fun h => hf1 (by rw [sub_eq_iff_eq_add] at h; simpa [add_comm] using h)
  have h2 : y - x ≠ 2 := fun h => hf2 (by rw [sub_eq_iff_eq_add] at h; simpa [add_comm] using h)
  have hm1 : y - x + 1 ≠ 0 := fun h => hb1 (by linear_combination -h)
  have hm2 : y - x + 2 ≠ 0 := fun h => hb2 (by linear_combination -h)
  have h11 : y - x + 1 ≠ 1 := fun h => h0 (by linear_combination h)
  have h12 : y - x + 1 ≠ 2 := fun h => h1 (by linear_combination h)
  have h21 : y - x + 2 ≠ 1 := fun h => hm1 (by linear_combination h)
  have h22 : y - x + 2 ≠ 2 := fun h => h0 (by linear_combination h)
  simp [h0, h1, h2, hm1, hm2, h11, h12, h21, h22]

/-- The core triples and routed residual cover exactly the first two
difference classes on old points. -/
theorem consecutiveCore_old {W : Type*} [DecidableEq W] (hn : 5 ≤ n) (hn5 : n % 6 = 5)
    (u : W) {x y : ZMod n} (hne : x ≠ y) :
    pairMultiplicity (consecutiveTriangles n) x y +
      pairMultiplicity (consecutiveResidual n u) (.inl x) (.inl y) =
    diffCount 1 x y + diffCount 2 x y := by
  have z2 : (2 : ZMod n) ≠ 0 := two_ne_zero_core (n := n) (by omega)
  have z3 : (3 : ZMod n) ≠ 0 :=
    zmod_natCast_ne_zero (n := n) (d := 3) (by decide) (by omega)
  have z4 : (4 : ZMod n) ≠ 0 :=
    zmod_natCast_ne_zero (n := n) (d := 4) (by decide) (by omega)
  have hz12 : (1 : ZMod n) ≠ 2 := one_ne_two_core (by omega)
  have hroute (a b : ZMod n) (hab : a ≠ b) :
      pairMultiplicity (consecutiveResidual n u) (.inl a) (.inl b) =
        (if a.val % 3 = 2 ∧ b = a + 1 then 1 else 0) +
        (if b.val % 3 = 2 ∧ a = b + 1 then 1 else 0) +
        ((if a.val % 3 ≠ 0 ∧ b = a + 2 then 1 else 0) +
         (if b.val % 3 ≠ 0 ∧ a = b + 2 then 1 else 0)) := by
    rw [consecutiveResidual, pairMultiplicity_add,
      pairMultiplicity_restrictedCopy_old u 1 (consecutiveStarts n 0) hab,
      pairMultiplicity_restrictedCopy_old u 2 (consecutiveStarts n 1) hab]
    simp [consecutiveStarts]
  suffices hforward : ∀ a b : ZMod n, a ≠ b → a ≠ b + 1 → a ≠ b + 2 →
      pairMultiplicity (consecutiveTriangles n) a b +
        pairMultiplicity (consecutiveResidual n u) (.inl a) (.inl b) =
      diffCount 1 a b + diffCount 2 a b by
    by_cases hb1 : x = y + 1
    · rw [pairMultiplicity_comm (consecutiveTriangles n) x,
        pairMultiplicity_comm (consecutiveResidual n u) (Sum.inl x),
        diffCount_comm 1 x, diffCount_comm 2 x]
      exact hforward y x hne.symm (fun h => z2 (by linear_combination -h - hb1))
        (fun h => z3 (by linear_combination -h - hb1))
    · by_cases hb2 : x = y + 2
      · rw [pairMultiplicity_comm (consecutiveTriangles n) x,
          pairMultiplicity_comm (consecutiveResidual n u) (Sum.inl x),
          diffCount_comm 1 x, diffCount_comm 2 x]
        exact hforward y x hne.symm (fun h => z3 (by linear_combination -h - hb2))
          (fun h => z4 (by linear_combination -h - hb2))
      · exact hforward x y hne hb1 hb2
  intro a b hab hb1 hb2
  rw [hroute a b hab]
  have hg1 : (1 : ZMod n) ≠ a - b := fun h => hb1 (by linear_combination -h)
  have hg2 : (2 : ZMod n) ≠ a - b := fun h => hb2 (by linear_combination -h)
  simp only [hb1, hb2, and_false, ite_false, add_zero, diffCount, hg1, hg2]
  by_cases hf1 : b = a + 1
  · subst b
    rw [consecutiveTriangles_forward_one hn hn5]
    have h12 : a + 1 ≠ a + 2 := fun h => hz12 (add_left_cancel h)
    simp [h12, Ne.symm hz12]
    split_ifs <;> omega
  · by_cases hf2 : b = a + 2
    · subst b
      rw [consecutiveTriangles_forward_two hn]
      have h21 : a + 2 ≠ a + 1 := fun h => hz12 (add_left_cancel h).symm
      simp [h21, hz12]
      split_ifs <;> omega
    · rw [consecutiveTriangles_off_core hn hab hf1 hf2 hb1 hb2]
      have hf1' : (1 : ZMod n) ≠ b - a := fun h => hf1 (by linear_combination -h)
      have hf2' : (2 : ZMod n) ≠ b - a := fun h => hf2 (by linear_combination -h)
      simp [hf1, hf2, hf1', hf2']

#print axioms pairMultiplicity_consecutiveResidual_mixed

end SarvateZhang
