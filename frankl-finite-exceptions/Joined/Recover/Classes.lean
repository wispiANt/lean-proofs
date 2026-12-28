module

public import Joined.LargeK.Prefix
public import Joined.Window.Basic

@[expose] public section

open Finset

namespace Window.Recover

/-- LR 2.1 in Window notation. The transfer is adapted from earlier work on this problem. -/
theorem prefix_witness (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (X : Fin a.r → Row a.n) (hX : ∀ i, X i ∈ D) :
    ∃ y ≤ a.n, a.t + ∑ i, prefixCount y (X i) ≤ y := by
  have hRight : LargeK.Right D := by
    intro A hA x hx y hxy hy
    exact hShift A x y hA hx hy hxy
  have hUnion : LargeK.UnionBound (a.n - a.t) (fun _ : Fin a.r => D) := by
    intro Y hY
    have ht := hAdm.2 Y hY
    have hcompl : (univ.filter fun x => ∀ i, x ∉ Y i) = (univ.biUnion Y)ᶜ := by
      ext x
      simp
    rw [hcompl, card_compl, Fintype.card_fin] at ht
    have hcard : (univ.biUnion Y).card ≤ a.n := by
      simpa using card_le_univ (univ.biUnion Y)
    omega
  obtain ⟨h, _, hcost⟩ := LargeK.prefix_of_right (fun _ => hRight) hUnion X hX
  have heq (i : Fin a.r) :
      X i \ LargeK.suffix a.n h = (X i) ∩ initialSegment a.n (a.n - h) := by
    ext j
    simp only [mem_sdiff, mem_inter, LargeK.mem_suffix, mem_initialSegment]
    constructor <;> rintro ⟨hj, hp⟩ <;> exact ⟨hj, by omega⟩
  simp only [heq] at hcost
  have ht : a.t ≤ a.n := by
    have hin := hAdm.2 X hX
    have hc := card_le_univ (univ.filter fun x => ∀ i, x ∉ X i)
    rw [Fintype.card_fin] at hc
    exact hin.trans hc
  exact ⟨a.n - h, Nat.sub_le _ _, by unfold prefixCount; omega⟩

/-- Start of §10, in the shared notation. In particular the first such
width exists even when a row has more than one zero. -/
theorem class_exists (a : Parameters) (D : Family a.n) (ht : 0 < a.t)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (X : Row a.n) (hX : X ∈ D) :
    ∃ j : ℕ, width a j ≤ a.n ∧ prefixCount (width a j) X = j ∧
      ∀ k < j, prefixCount (width a k) X ≠ k := by
  obtain ⟨v, hv, hsum⟩ := prefix_witness a D hShift hAdm (fun _ => X) (fun _ => hX)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  let P (u : ℕ) := a.t + a.r * prefixCount u X ≤ u
  have he : ∃ u, P u := ⟨v, hsum⟩
  let u := Nat.find he
  have hu : P u := Nat.find_spec he
  have hu_le : u ≤ v := Nat.find_min' he hsum
  have hu_pos : 0 < u := by
    dsimp [P] at hu
    omega
  have hmin : ¬ P (u - 1) := Nat.find_min he (show u - 1 < u by omega)
  have hmono {y z : ℕ} (hyz : y ≤ z) : prefixCount y X ≤ prefixCount z X := by
    apply card_le_card
    intro x hx
    rw [mem_inter, mem_initialSegment] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le hyz⟩
  have hmul := Nat.mul_le_mul_left a.r (hmono (Nat.sub_le u 1))
  have hu_eq : u = width a (prefixCount u X) := by
    dsimp [P] at hu hmin
    unfold width
    omega
  refine ⟨prefixCount u X, hu_eq ▸ hu_le.trans hv, ?_, ?_⟩
  · rw [← hu_eq]
  · intro k hk hpk
    have hwidth : width a k ≤ u := by
      calc
        _ ≤ width a (prefixCount u X) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hk.le) _
        _ = _ := hu_eq.symm
    have hP : P (width a k) := by
      dsimp only [P]
      rw [hpk]
      exact le_rfl
    have hEq := Nat.le_antisymm hwidth (Nat.find_min' he hP)
    rw [hEq] at hpk
    omega

end Window.Recover
