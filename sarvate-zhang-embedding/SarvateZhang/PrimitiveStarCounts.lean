module

public import SarvateZhang.PrimitiveStarBalance
import all SarvateZhang.SaturatedStar

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

theorem card_residueShifts {q : ℕ} [NeZero q] (hq : 3 ∣ q) :
    (residueShifts (ZMod.castHom hq (ZMod 3)).toAddMonoidHom).card = q/3 := by
  let p := ZMod.castHom hq (ZMod 3)
  have hz (a : ZMod q) : p a = 0 ↔ 3 ∣ a.val := by
    have h := map_natCast p a.val
    rw [ZMod.natCast_zmod_val] at h
    exact (congrArg (· = 0) h).to_iff.trans (ZMod.natCast_eq_zero_iff _ _)
  rw [← Finset.card_range (q/3)]
  apply Finset.card_nbij' (fun x => x.val/3) (fun k => (3*k : ℕ) : ℕ → ZMod q)
  · intro x hx
    have hv := ZMod.val_lt x
    rw [Finset.mem_coe, Finset.mem_range]
    change x.val/3 < q/3
    have hdiv : q%3=0 := Nat.mod_eq_zero_of_dvd hq
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
    have hlt : 3*k < q := by omega
    apply Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    change p ((3*k : ℕ) : ZMod q) = 0
    exact (hz _).mpr (by rw [ZMod.val_natCast_of_lt hlt]; omega)
  · intro x hx
    have hx' : 3 ∣ x.val := (hz x).mp ((Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
    change ((3*(x.val/3) : ℕ) : ZMod q) = x
    rw [show 3*(x.val/3) = x.val by omega, ZMod.natCast_zmod_val]
  · intro k hk
    have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
    change (((3*k : ℕ) : ZMod q)).val/3 = k
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega

theorem card_regularStar_multipleOfThree (r : ℕ) :
    ((Finset.Icc 1 (3*r+1)).filter fun a => 3 ∣ a).card = r := by
  calc
    _ = (Finset.Icc 1 r).card := by
      apply Finset.card_nbij' (fun a => a/3) (fun i => 3*i)
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
        change 1 ≤ a/3 ∧ a/3 ≤ r
        omega
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
        change (1 ≤ 3*a ∧ 3*a ≤ 3*r+1) ∧ 3 ∣ 3*a
        omega
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter] at ha
        change 3*(a/3)=a
        omega
      · intro a _
        change 3*a/3=a
        omega
    _ = r := by simp [Nat.card_Icc]

private theorem regularStar_midpointCount (m a : ZMod 3) :
    (∑ b : Bool, (if m = midpointTag a b then 1 else 0 : ℕ)) =
    if a = 0 then 2*(if m = 0 then 1 else 0) else if m = 0 then 0 else 1 := by
  revert m a
  decide

private theorem regularStar_doubleMidpointCount (m a : ZMod 3) :
    (∑ b : Bool, (if m = midpointTag a b + midpointTag a b then 1 else 0 : ℕ)) =
    if a = 0 then 2*(if m = 0 then 1 else 0) else if m = 0 then 0 else 1 := by
  revert m a
  decide

private theorem regularStar_tagSum (r : ℕ) (m : ZMod 3) :
    (∑ a ∈ Finset.Icc 1 (3*r+1),
      if (a : ZMod 3) = 0 then 2*(if m=0 then 1 else 0) else if m=0 then 0 else 1) =
      2*r + if m=0 then 0 else 1 := by
  have hcast (a : ℕ) : (a : ZMod 3) = 0 ↔ 3 ∣ a := ZMod.natCast_eq_zero_iff _ _
  simp only [hcast]
  let S := Finset.Icc 1 (3*r+1)
  let H := S.filter fun a => 3 ∣ a
  have hH : H.card = r := card_regularStar_multipleOfThree r
  have hS : S.card = 3*r+1 := by simp [S, Nat.card_Icc]
  by_cases hm : m=0
  · simp only [hm, ite_true, mul_one, Nat.add_zero]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    change H.card * 2 = 2*r
    omega
  · simp only [hm, ite_false, Nat.mul_zero]
    have he : (∑ a ∈ S, if 3 ∣ a then (0 : ℕ) else 1) =
        ∑ a ∈ S, if ¬3 ∣ a then (1 : ℕ) else 0 := by
      exact Finset.sum_congr rfl fun a _ => by by_cases h : 3 ∣ a <;> simp [h]
    rw [he, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hd : (S.filter (fun a => ¬3 ∣ a)).card + H.card = S.card := by
      rw [Nat.add_comm]
      exact Finset.card_filter_add_card_filter_not _
    omega

/-- Base look-up counts with and without doubling the midpoint label.
For nonzero residue classes doubling interchanges one and two. -/
theorem regularStar_baseCounts (r : ℕ) (m : ZMod 3) :
    let q := 6*r+3
    let p := (ZMod.castHom (by omega : 3 ∣ q) (ZMod 3)).toAddMonoidHom
    let i (a : ℕ) (b : Bool) := regularStarMidpoint p (a : ZMod q) b
    (∑ a ∈ Finset.Icc 1 ((q-1)/2), ∑ b : Bool, (if m = p (i a b) then 1 else 0 : ℕ)) =
      2*r + (if m=0 then 0 else 1) ∧
    (∑ a ∈ Finset.Icc 1 ((q-1)/2), ∑ b : Bool, (if m = p (i a b+i a b) then 1 else 0 : ℕ)) =
      2*r + (if m=0 then 0 else 1) := by
  dsimp only
  let q := 6*r+3
  let φ := ZMod.castHom (by omega : 3 ∣ q) (ZMod 3)
  let p := φ.toAddMonoidHom
  let i (a : ℕ) (b : Bool) := regularStarMidpoint p (a : ZMod q) b
  have hp (a : ℕ) (b : Bool) : p (i a b) = midpointTag (a : ZMod 3) b :=
    (regularStarMidpoint_tag (by omega : 3 ∣ q) _ b).trans (congrArg (fun d => midpointTag d b) (map_natCast φ a))
  have hq : (q-1)/2 = 3*r+1 := by omega
  change (∑ a ∈ Finset.Icc 1 ((q-1)/2), ∑ b : Bool, (if m = p (i a b) then 1 else 0 : ℕ)) = _ ∧
    (∑ a ∈ Finset.Icc 1 ((q-1)/2), ∑ b : Bool, (if m = p (i a b+i a b) then 1 else 0 : ℕ)) = _
  rw [hq]
  simp only [p.map_add, hp, regularStar_midpointCount, regularStar_doubleMidpointCount]
  exact ⟨regularStar_tagSum r m, regularStar_tagSum r m⟩

/-- Replace two contributions in a sum while keeping a positive equality. -/
theorem sum_two_changed {J : Type*} [Fintype J] [DecidableEq J] (a b : J) (hab : a ≠ b)
    (f g : J → ℕ) (h : ∀ j, j ≠ a → j ≠ b → f j = g j) :
    (∑ j, f j) + g a + g b = (∑ j, g j) + f a + f b := by
  let F := Finset.univ.erase a
  have hb : b ∈ F := by simp [F, Ne.symm hab]
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset J) f (Finset.mem_univ a)
  have h₂ := Finset.sum_erase_add (Finset.univ : Finset J) g (Finset.mem_univ a)
  have h₃ := Finset.sum_erase_add F f hb
  have h₄ := Finset.sum_erase_add F g hb
  have he : (∑ j ∈ F.erase b, f j) = ∑ j ∈ F.erase b, g j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact h j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  change (∑ j ∈ F, f j) + f a = ∑ j, f j at h₁
  change (∑ j ∈ F, g j) + g a = ∑ j, g j at h₂
  omega

end SarvateZhang
