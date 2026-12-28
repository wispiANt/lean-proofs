module

public import Joined.RankStatements

@[expose] public section

open Finset Window

namespace WindowRanks

def insideLabel {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) :
    Fin b.m ↪ Fin a.n :=
  ⟨fun x => ⟨x.val, x.isLt.trans_le hm⟩, fun _ _ hh => Fin.ext (congrArg (Fin.val : Fin a.n → ℕ) hh)⟩

def outsideLabel {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) :
    Fin b.N ↪ Fin a.n :=
  ⟨fun x => ⟨b.m + x.val, by
    have hx := x.isLt
    change x.val < a.n - b.m at hx
    omega⟩, fun x y hh => by
      apply Fin.ext
      have he : b.m + x.val = b.m + y.val := congrArg Fin.val hh
      omega⟩

theorem prefix_permutation_card {n k : ℕ} (e : Equiv.Perm (Fin n))
    (hk : k ≤ n) :
    (univ.filter fun x : Fin n => (e.symm x).val < k).card = k := by
  classical
  let f : Fin k ↪ Fin n := ⟨fun y => e ⟨y.val, y.isLt.trans_le hk⟩, by
    intro x y he
    have hxy := e.injective he
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hxy)⟩
  have h : (univ.filter fun x : Fin n => (e.symm x).val < k) =
      (univ : Finset (Fin k)).map f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hx
      refine ⟨⟨(e.symm x).val, hx⟩, ?_⟩
      change e ⟨(e.symm x).val, _⟩ = x
      exact e.apply_symm_apply x
    · rintro ⟨y, rfl⟩
      change (e.symm (e ⟨y.val, _⟩)).val < k
      rw [e.symm_apply_apply]
      exact y.isLt
  rw [h, card_map, card_univ, Fintype.card_fin]

/-- A feasible chain rank is a row of size d, including at the artificial
bottom and at either boundary of a part. -/
theorem chain_row_mem_slice {a : Parameters} {b : Split a} (o : Chain b)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (j : ℤ)
    (hk₀ : 0 ≤ (b.K : ℤ) + j) (hk₁ : (b.K : ℤ) + j ≤ b.m)
    (hg₀ : 0 ≤ (b.g : ℤ) - j) (hg₁ : (b.g : ℤ) - j ≤ b.N) :
    o.row j ∈ slice a.n a.d := by
  classical
  let k := ((b.K : ℤ) + j).toNat
  let g := ((b.g : ℤ) - j).toNat
  have hk : (k : ℤ) = (b.K : ℤ) + j := Int.toNat_of_nonneg hk₀
  have hg : (g : ℤ) = (b.g : ℤ) - j := Int.toNat_of_nonneg hg₀
  let A := (univ.filter fun x : Fin b.m => (o.inside.symm x).val < k).map (insideLabel hm)
  let B := (univ.filter fun x : Fin b.N => (o.outside.symm x).val < g).map (outsideLabel hm)
  have hA (x : Fin a.n) : x ∈ A ↔
      ∃ hx : x.val < b.m, ((o.inside.symm ⟨x.val, hx⟩).val : ℤ) < (b.K : ℤ) + j := by
    simp only [A, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.isLt, by rw [← hk]; exact_mod_cast hy⟩
    · rintro ⟨hx, ht⟩
      refine ⟨⟨x.val, hx⟩, ?_, Fin.ext rfl⟩
      rw [← hk] at ht
      exact_mod_cast ht
  have hB (x : Fin a.n) : x ∈ B ↔
      ∃ hxm : b.m ≤ x.val, ∃ hx : x.val - b.m < b.N,
        ((o.outside.symm ⟨x.val - b.m, hx⟩).val : ℤ) < (b.g : ℤ) - j := by
    simp only [B, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hys : (outsideLabel hm y : Fin a.n).val - b.m = y.val := by
        change b.m + y.val - b.m = y.val
        omega
      refine ⟨Nat.le_add_right _ _, by rw [hys]; exact y.isLt, ?_⟩
      have he : (⟨(outsideLabel hm y : Fin a.n).val - b.m, by rw [hys]; exact y.isLt⟩ :
          Fin b.N) = y := Fin.ext hys
      rw [he, ← hg]
      exact_mod_cast hy
    · rintro ⟨hxm, hx, ht⟩
      refine ⟨⟨x.val - b.m, hx⟩, ?_, Fin.ext (by
        change b.m + (x.val - b.m) = x.val
        omega)⟩
      rw [← hg] at ht
      exact_mod_cast ht
  have hrow : o.row j = A ∪ B := by
    ext x
    simp only [Chain.row, mem_filter, mem_univ, true_and, mem_union, hA, hB]
    by_cases hxm : x.val < b.m
    · simp [hxm, not_le.mpr hxm]
    · simp [hxm, Nat.le_of_not_gt hxm]
  have hd : Disjoint A B := disjoint_left.mpr fun x hx hy =>
    not_le_of_gt ((hA x).mp hx).choose ((hB x).mp hy).choose
  have hk' : k ≤ b.m := by omega
  have hg' : g ≤ b.N := by omega
  have hcards : (A ∪ B).card = k + g := by
    rw [card_union_of_disjoint hd]
    dsimp only [A, B]
    rw [card_map, card_map, prefix_permutation_card _ hk', prefix_permutation_card _ hg']
  have hsum : k + g = a.d := by
    have hdef : b.g = a.d - b.K := rfl
    omega
  simp [slice, mem_powersetCard, hrow, hcards, hsum]

end WindowRanks
