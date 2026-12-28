module

public import Joined.PrefixWitness

@[expose] public section

open Finset Window

namespace WindowRanks

def prefixTotal {n q : ℕ} (B : Fin q → Row n) (v : ℕ) : ℝ :=
  ∑ i, (prefixCount v (B i) : ℝ)

/-- The deterministic witness step in §22.3(3). The partner envelope
forces one of the two signed crossings in the accepted extra row. -/
theorem witness_forces_rank_crossing {a : Parameters} (b : Split a)
    (D : Family a.n) (hD : Shifted D) (hAdm : Admissible a D)
    {q shift s' : ℕ} (hq : q + 1 = a.r) (hsplit : b.m = width a b.K + shift)
    (j : ℤ) (A : Row a.n) (B : Fin q → Row a.n)
    (hA : A ∈ b.rank j) (hB : ∀ i, B i ∈ b.rank (-(s' : ℤ)))
    (ha : A ∈ D) (hb : ∀ i, B i ∈ D) (slope error : ℝ)
    (hα : slope + slope ≤ b.α) (hβ : slope + slope ≤ b.β)
    (hleft : ∀ y ≤ b.m,
      prefixTotal B b.m - prefixTotal B (b.m - y) - (q : ℝ) * b.a * y ≤ error + slope * y)
    (hright : ∀ y ≤ b.N,
      -(error + slope * y) ≤
        prefixTotal B (b.m + y) - prefixTotal B b.m - (q : ℝ) * b.e * y) :
    let threshold := (j : ℝ) - shift - q * s' - error
    (∃ y ≤ b.m, threshold + slope * y ≤
      (prefixCount b.m A : ℝ) - prefixCount (b.m - y) A - b.a * y) ∨
    (∃ y ≤ b.N, threshold + slope * y ≤
      b.e * y - ((prefixCount (b.m + y) A : ℝ) - prefixCount b.m A)) := by
  let x (v : ℕ) := (prefixCount v A : ℝ)
  let P (v : ℕ) := prefixTotal B v
  let E (v : ℕ) := (a.t : ℝ) + x v + P v - v
  let rows (i : Fin (q + 1)) : Row a.n := Fin.cases (motive := fun _ => Row a.n) A B i
  have hRows (i : Fin (q + 1)) : rows i ∈ D := Fin.cases ha hb i
  obtain ⟨v, hv, hvw⟩ :=
    prefix_witness a D hD hAdm (fun i => rows (Fin.cast hq.symm i)) (fun i => hRows _)
  have hsum : (∑ i : Fin a.r, prefixCount v (rows (Fin.cast hq.symm i))) =
      prefixCount v A + ∑ i : Fin q, prefixCount v (B i) := by
    calc
      _ = ∑ i : Fin (q + 1), prefixCount v (rows i) := by
        exact Fintype.sum_equiv (Fin.castOrderIso hq.symm).toEquiv _ _ fun _ => rfl
      _ = _ := by simp [rows, Fin.sum_univ_succ]
  have hEv : E v ≤ 0 := by
    rw [hsum] at hvw
    have h : (a.t : ℝ) + ((prefixCount v A : ℝ) +
        ∑ i : Fin q, (prefixCount v (B i) : ℝ)) ≤ v := by exact_mod_cast hvw
    unfold E x P prefixTotal; linarith only [h]
  have hxc : x b.m = (b.K : ℝ) + j := by
    have hx := (mem_filter.mp hA).2
    change (prefixCount b.m A : ℤ) - b.K = j at hx
    have h : (prefixCount b.m A : ℝ) - b.K = j := by exact_mod_cast hx
    unfold x
    linarith
  have hPc : P b.m = (q : ℝ) * ((b.K : ℝ) - s') := by
    unfold P prefixTotal
    calc
      _ = ∑ _ : Fin q, ((b.K : ℝ) - s') := by
        apply sum_congr rfl
        intro i _
        have hh := (mem_filter.mp (hB i)).2
        change (prefixCount b.m (B i) : ℤ) - b.K = -(s' : ℤ) at hh
        have h : (prefixCount b.m (B i) : ℝ) - b.K = -(s' : ℝ) := by exact_mod_cast hh
        linarith
      _ = _ := by simp; ring
  have hq' : (a.r : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hq.symm
  have hm' : (b.m : ℝ) = (a.t : ℝ) + (a.r : ℝ) * b.K + shift := by
    unfold width at hsplit
    exact_mod_cast hsplit
  have hEm : E b.m = (j : ℝ) - shift - q * s' := by
    unfold E
    rw [hxc, hPc, hm', hq']
    ring
  by_cases hl : v ≤ b.m
  · let y := b.m - v
    have hy : y ≤ b.m := Nat.sub_le ..
    have hyv : b.m - y = v := by dsimp [y]; omega
    have hyv' : (b.m : ℝ) - y = v := by
      rw [← Nat.cast_sub hy, hyv]
    left
    refine ⟨y, hy, ?_⟩
    have hh := hleft y hy
    rw [hyv] at hh ⊢
    have hid : E v = E b.m + b.α * y -
        (P b.m - P v - (q : ℝ) * b.a * y) -
        (x b.m - x v - b.a * y) := by
      unfold E Split.α
      rw [hq']
      linarith only [hyv']
    have hrate := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℝ) y)
    change P b.m - P v - (q : ℝ) * b.a * y ≤ error + slope * y at hh
    change (j : ℝ) - shift - q * s' - error + slope * y ≤ x b.m - x v - b.a * y
    linarith only [hEv, hEm, hid, hrate, hh]
  · let y := v - b.m
    have hy : y ≤ b.N := by unfold y Split.N; omega
    have hyv : b.m + y = v := by dsimp [y]; omega
    have hyv' : (b.m : ℝ) + y = v := by exact_mod_cast hyv
    right
    refine ⟨y, hy, ?_⟩
    have hh := hright y hy
    rw [hyv] at hh ⊢
    have hid : E v = E b.m + b.β * y +
        (P v - P b.m - (q : ℝ) * b.e * y) -
        (b.e * y - (x v - x b.m)) := by
      unfold E Split.β
      rw [hq']
      linarith only [hyv']
    have hrate := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) y)
    change -(error + slope * y) ≤ P v - P b.m - (q : ℝ) * b.e * y at hh
    change (j : ℝ) - shift - q * s' - error + slope * y ≤ b.e * y - (x v - x b.m)
    linarith only [hEv, hEm, hid, hrate, hh]

end WindowRanks
