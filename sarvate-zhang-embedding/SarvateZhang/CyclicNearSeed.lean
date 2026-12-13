module

public import SarvateZhang.MatchingSeed
public import SarvateZhang.RoundRobin
public import SarvateZhang.Alloc

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical
open Alloc

private def pairIndex {s : ℕ} (hs : s % 2 = 0) (y : Fin s) : Fin (s / 2) :=
  ⟨y.val / 2, by have := y.isLt; omega⟩

private theorem pairIndex_flip {s : ℕ} (hs : s % 2 = 0) (y : Fin s) :
    pairIndex hs (flipFin hs y) = pairIndex hs y := by
  apply Fin.ext
  simp only [pairIndex, flipFin]
  split_ifs <;> omega

private theorem sum_pairIndex {s : ℕ} (hs : s % 2 = 0) (f : Fin (s / 2) → ℕ) :
    (∑ y : Fin s, f (pairIndex hs y)) = 2 * ∑ a : Fin (s / 2), f a := by
  let e : Fin s ≃ (Fin (s / 2) × Fin 2) :=
    { toFun := fun y => (pairIndex hs y, ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩)
      invFun := fun a => ⟨2 * a.1.val + a.2.val, by have := a.1.isLt; have := a.2.isLt; omega⟩
      left_inv := fun y => Fin.ext (by dsimp [pairIndex]; omega)
      right_inv := fun a => Prod.ext (Fin.ext (by dsimp [pairIndex]; have := a.2.isLt; omega))
        (Fin.ext (by dsimp; have := a.2.isLt; omega)) }
  change (∑ y : Fin s, f (e y).1) = _
  rw [Equiv.sum_comp e (fun a : Fin (s / 2) × Fin 2 => f a.1), Fintype.sum_prod_type, Finset.mul_sum]
  simp [Finset.sum_const, smul_eq_mul]

private theorem matchingQuota_eq_flip {s : ℕ} (hs : s % 2 = 0) (x y : Fin s) :
    Shape.matching.mult x.val y.val = if flipFin hs x = y then 1 else 0 := by
  have h := x.isLt
  have h' := y.isLt
  simp only [Shape.mult, Shape.head, List.countP_nil, zero_add, Shape.start, zero_le,
    true_and, ← Fin.val_inj, flipFin]
  split_ifs <;> omega

/-- In the initial cyclic range, neither of the first two old layers
needs old-only blocks. Reflections through arbitrary distinct hubs then
supply the near-matchings. -/
theorem localMatchingThree_of_reflection_seed {n s : ℕ} [NeZero n]
    (hnOdd : n % 2 = 1) (hs : s % 2 = 0)
    (hubs : Fin (s / 2) ↪ Fin n) (T : Blocks (Fin n)) (hT : IsTripleSystem T)
    (hpack : ∀ {x y : Fin n}, x ≠ y → pairMultiplicity T x y ≤ 1)
    (hdegree : ∀ x : Fin n,
      (∑ y : Fin n, if x = y then 0 else pairMultiplicity T x y) + 3 * s =
        3 * (n - 1) + (if x ∈ Set.range hubs then 2 else 0)) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 3 (fun x y => Shape.matching.mult x.val y.val) B := by
  classical
  let p : Equiv.Perm (Fin s) := Function.Involutive.toPerm _ (flipFin_flipFin hs)
  let hub (y : Fin s) := hubs (pairIndex hs y)
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  let c (y : Fin s) := e (hub y)
  let F (y : Fin s) : Equiv.Perm (Fin n) :=
    Function.Involutive.toPerm (fun x => e.symm (c y + c y - e x)) (by
      intro x
      simp only [Equiv.apply_symm_apply, show c y + c y - (c y + c y - e x) = e x by abel,
        Equiv.symm_apply_apply])
  have hinv (y : Fin s) : Function.Involutive (F y) := by
    intro x
    exact (F y).left_inv x
  have hp : Function.Involutive p := flipFin_flipFin hs
  have hpfix (y : Fin s) : p y ≠ y := flipFin_ne hs y
  have hhub (y : Fin s) : hub (p y) = hub y := by
    change hubs (pairIndex hs (flipFin hs y)) = _
    rw [pairIndex_flip]
  have dbl := zmod_double_bijective (n := n) (by rw [Nat.odd_iff]; exact hnOdd)
  have hf (y : Fin s) (x z : Fin n) : F y x = z ↔ c y + c y = e x + e z := by
    change e.symm (c y + c y - e x) = z ↔ _
    rw [Equiv.symm_apply_eq, sub_eq_iff_eq_add, add_comm (e z)]
  have hFfix (y : Fin s) (x : Fin n) : F y x = x ↔ x = hub y := by
    rw [hf]
    exact ⟨fun h => e.injective (dbl.1 h).symm, fun h => by simp [c, h]⟩
  obtain ⟨B, hB⟩ := localMatchingThree_of_old_seed T hT p hp hpfix hub hhub F hinv hFfix
    (by
      intro x z hne
      have hb := hpack hne
      obtain ⟨a, ha⟩ := dbl.2 (e x + e z)
      have ht (w : Fin s) : F w x = z ↔ e (hubs (pairIndex hs w)) = a := by
        rw [hf]
        exact ⟨fun h => dbl.1 (h.trans ha.symm), fun h => by simpa [c, hub, h] using ha⟩
      simp only [ht]
      rw [sum_pairIndex hs (fun i => if e (hubs i) = a then 1 else 0)]
      have hc : (∑ i : Fin (s/2), (if e (hubs i) = a then 1 else 0 : ℕ)) ≤ 1 := by
        by_cases hv : ∃ i, e (hubs i) = a
        · obtain ⟨i, hi⟩ := hv
          have hkey (j : Fin (s/2)) : e (hubs j) = a ↔ j = i :=
            ⟨fun h => hubs.injective (e.injective (h.trans hi.symm)), fun h => h.symm ▸ hi⟩
          simp [hkey]
        · simp [show ∀ i, e (hubs i) ≠ a from fun i hi => hv ⟨i, hi⟩]
      omega) (by
      intro x
      change (∑ y : Fin n, if x = y then 0 else pairMultiplicity T x y) +
        (∑ w : Fin s, (if x = hubs (pairIndex hs w) then 0 else 1)) + 2 * s = _
      rw [sum_pairIndex hs (fun i => if x = hubs i then 0 else 1)]
      have hd := hdegree x
      by_cases hx : x ∈ Set.range hubs
      · obtain ⟨i, rfl⟩ := hx
        have hh (j : Fin (s/2)) : hubs i = hubs j ↔ i = j := hubs.injective.eq_iff
        have he : (∑ j : Fin (s/2), (if i = j then 0 else 1 : ℕ)) = s / 2 - 1 := by
          have ht : (∑ j : Fin (s/2), (if i = j then 0 else 1 : ℕ)) +
              (∑ j : Fin (s/2), (if i = j then 1 else 0 : ℕ)) = s / 2 := by
            rw [← Finset.sum_add_distrib]
            have hu : ∀ j : Fin (s/2), ((if i = j then 0 else 1 : ℕ) +
                (if i = j then 1 else 0)) = 1 := by intro j; split_ifs <;> decide
            simp [hu]
          have hh : (∑ j : Fin (s/2), (if i = j then 1 else 0 : ℕ)) = 1 := by simp
          omega
        simp only [hh, he]
        rw [ite_eq_left (Set.mem_range_self i)] at hd
        have hi := i.isLt
        omega
      · have he (i : Fin (s/2)) : x ≠ hubs i := fun h => hx ⟨i, h.symm⟩
        simp [he]
        rw [ite_eq_right hx] at hd
        omega)
  have hpq : (fun x y => if p x = y then 1 else 0 : Fin s → Fin s → ℕ) =
      fun x y : Fin s => Shape.matching.mult x.val y.val := by
    funext x y
    exact (matchingQuota_eq_flip hs x y).symm
  rw [hpq] at hB
  exact ⟨B, hB⟩

/-- Attach one near-perfect matching to each edge of the new matching.
The prefill uses a near-matching twice, once through each of its two new
endpoints. -/
theorem localMatchingThree_of_nearFamilies {n s : ℕ}
    (hs : s % 2 = 0) (hub : Fin (s / 2) ↪ Fin n)
    (F : Fin (s / 2) → Equiv.Perm (Fin n))
    (hF : ∀ i, Function.Involutive (F i))
    (hfix : ∀ i x, F i x = x ↔ x = hub i)
    (T : Blocks (Fin n)) (hT : IsTripleSystem T)
    (hpack : ∀ {x y : Fin n}, x ≠ y → pairMultiplicity T x y +
      2 * (∑ i, if F i x = y then 1 else 0) ≤ 3)
    (hdegree : ∀ x : Fin n,
      (∑ y : Fin n, if x = y then 0 else pairMultiplicity T x y) + 3 * s =
        3 * (n - 1) + (if x ∈ Set.range hub then 2 else 0)) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 3 (fun x y => Shape.matching.mult x.val y.val) B := by
  classical
  let p : Equiv.Perm (Fin s) := Function.Involutive.toPerm _ (flipFin_flipFin hs)
  let w (y : Fin s) := hub (pairIndex hs y)
  let P (y : Fin s) := F (pairIndex hs y)
  have hp : Function.Involutive p := flipFin_flipFin hs
  have hpfix (y : Fin s) : p y ≠ y := flipFin_ne hs y
  have hPw (y : Fin s) : w (p y) = w y := by
    change hub (pairIndex hs (flipFin hs y)) = _
    rw [pairIndex_flip]
  obtain ⟨B, hB⟩ := localMatchingThree_of_old_seed T hT p hp hpfix w hPw P
    (fun y => hF _) (fun y x => hfix _ x) (by
      intro x y hxy
      change pairMultiplicity T x y + (∑ w, if F (pairIndex hs w) x = y then 1 else 0) ≤ 3
      rw [sum_pairIndex hs (fun i => if F i x = y then 1 else 0)]
      exact hpack hxy) (by
      intro x
      change (∑ y : Fin n, if x = y then 0 else pairMultiplicity T x y) +
        (∑ w : Fin s, (if x = hub (pairIndex hs w) then 0 else 1)) + 2 * s = _
      rw [sum_pairIndex hs (fun i => if x = hub i then 0 else 1)]
      have hd := hdegree x
      by_cases hx : x ∈ Set.range hub
      · obtain ⟨i, rfl⟩ := hx
        have hh (j : Fin (s/2)) : hub i = hub j ↔ i = j := hub.injective.eq_iff
        have ht : (∑ j : Fin (s/2), (if i = j then 0 else 1 : ℕ)) +
            (∑ j : Fin (s/2), (if i = j then 1 else 0 : ℕ)) = s / 2 := by
          rw [← Finset.sum_add_distrib]
          have hu : ∀ j : Fin (s/2), ((if i = j then 0 else 1 : ℕ) +
              (if i = j then 1 else 0)) = 1 := by intro j; split_ifs <;> decide
          simp [hu]
        have hm : (∑ j : Fin (s/2), (if i = j then 1 else 0 : ℕ)) = 1 := by simp
        simp only [hh]
        rw [ite_eq_left (Set.mem_range_self i)] at hd
        omega
      · have he (i : Fin (s/2)) : x ≠ hub i := fun h => hx ⟨i, h.symm⟩
        simp [he]
        rw [ite_eq_right hx] at hd
        omega)
  have hpq : (fun x y => if p x = y then 1 else 0 : Fin s → Fin s → ℕ) =
      fun x y : Fin s => Shape.matching.mult x.val y.val := by
    funext x y
    exact (matchingQuota_eq_flip hs x y).symm
  rw [hpq] at hB
  exact ⟨B, hB⟩

/-- The canonical local matching fill relabels to every fixed-point-free
matching on the new points. -/
theorem localMatchingThree_relabel {n s : ℕ} (hs : s % 2 = 0)
    (hbase : ∃ B : Blocks (Fin n ⊕ Fin s),
      IsLocalFill 3 (fun x y : Fin s => Shape.matching.mult x.val y.val) B)
    (p : Fin s → Fin s) (hp : Function.Involutive p) (hfix : ∀ x, p x ≠ x) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 3 (fun x y => if p x = y then 1 else 0) B := by
  let H : Fin Shape.matching.start ↪ Fin s := ⟨fun x => x.elim0, fun x => x.elim0⟩
  have hr (x : Fin s) : x ∉ Set.range H := fun ⟨y, _⟩ => y.elim0
  obtain ⟨A, hshape, hA, _, hcount⟩ := Alloc.exists_of_partner .matching ⟨hs, Nat.zero_le _⟩ H p
    (fun x _ => ⟨hr (p x), hfix x, hp x⟩)
  obtain ⟨B, hB⟩ := hbase
  obtain ⟨C, hC⟩ := Alloc.isLocalFill_of_shape hA (by simpa only [hshape] using hB)
  have hq : A.mult = (fun x y => if p x = y then 1 else 0) := funext fun x =>
    funext fun y => hcount x (hr x) y
  rw [hq] at hC
  exact ⟨C, hC⟩

#print axioms localMatchingThree_of_reflection_seed
#print axioms localMatchingThree_of_nearFamilies


end SarvateZhang
