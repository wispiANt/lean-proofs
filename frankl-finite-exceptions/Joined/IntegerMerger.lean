module

public import Joined.ClippedCutoff
public import Joined.MergerIdentity

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem integer_interval_as_range (lo hi : ℤ) (f : ℤ → ℝ) :
    ∑ j ∈ Icc lo hi, f j = ∑ i ∈ range (hi+1-lo).toNat, f (lo+(i : ℤ)) := by
  classical
  symm
  apply sum_bij (fun (i : ℕ) _ => lo+(i : ℤ))
  · intro i hi'
    have hi₀ : (i : ℤ) < hi+1-lo := Int.lt_toNat.mp (mem_range.mp hi')
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    obtain ⟨h₀,h₁⟩ := mem_Icc.mp hj
    refine ⟨(j-lo).toNat,mem_range.mpr (Int.lt_toNat.mpr ?_),?_⟩
    all_goals rw [Int.toNat_of_nonneg (by omega : 0 ≤ j-lo)]; omega
  · simp

/-- Shift the integer clips to zero, applying the finite merger
identity without changing either backward difference. -/
theorem integer_merger_difference {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (w : Ω → ℝ) (u : Λ → ℝ) (X : Ω → ℤ) (Y : ℤ → Ω → ℤ)
    (X' Z : Λ → ℤ) (lo hi low high : ℤ)
    (hlo : lo ≤ hi) (hlow : low ≤ high)
    (hX : ∀ ω, lo ≤ X ω ∧ X ω ≤ hi)
    (hY : ∀ i ω, low ≤ Y i ω ∧ Y i ω ≤ high)
    (hX' : ∀ ω, lo ≤ X' ω ∧ X' ω ≤ hi)
    (hZ : ∀ ω, low ≤ Z ω ∧ Z ω ≤ high)
    (sameFirst : ∀ f : ℤ → ℝ, (∑ ω, w ω * f (X ω)) = ∑ ω, u ω * f (X' ω))
    (hfirst : ∀ j ∈ Icc low high,
      (∑ ω, if j ≤ Y lo ω then w ω else 0) = ∑ ω, if j ≤ Z ω then u ω else 0)
    (φ : ℤ → ℝ) :
    let Δ (i : ℤ) := φ i-φ (i-1)
    let D (i j : ℤ) := ∑ ω, if i ≤ X ω ∧ j ≤ Y i ω then w ω else 0
    let O (i j : ℤ) := ∑ ω, if i ≤ X ω ∧ j ≤ Y (max lo (i-1)) ω then w ω else 0
    let Q (i j : ℤ) := ∑ ω, if i ≤ X' ω ∧ j ≤ Z ω then u ω else 0
    (∑ ω, w ω * φ (X ω + Y (X ω) ω)) - (∑ ω, u ω * φ (X' ω+Z ω)) =
      ∑ j ∈ Icc low high, ((∑ i ∈ Icc lo hi,
        (Δ (i+j)-Δ (i+j-1))*(D i j-Q i j)) +
        ∑ i ∈ Icc lo hi, Δ (i+j-1)*(D i j-O i j)) := by
  classical
  intro Δ D O Q
  let XN (ω : Ω) := (X ω-lo).toNat
  let YN (i : ℕ) (ω : Ω) := (Y (lo+i) ω-low).toNat
  let XN' (ω : Λ) := (X' ω-lo).toNat
  let ZN (ω : Λ) := (Z ω-low).toNat
  let N := (hi+1-lo).toNat
  let M := (high-low).toNat
  let ψ (i : ℕ) := φ (lo+low+i)
  have hNX (ω : Ω) : XN ω < N := by
    apply Int.lt_toNat.mpr
    dsimp [XN]
    rw [Int.toNat_of_nonneg (by have := (hX ω).1; omega)]
    have := (hX ω).2
    omega
  have hNX' (ω : Λ) : XN' ω < N := by
    apply Int.lt_toNat.mpr
    dsimp [XN']
    rw [Int.toNat_of_nonneg (by have := (hX' ω).1; omega)]
    have := (hX' ω).2
    omega
  have hNY (i : ℕ) (ω : Ω) : YN i ω ≤ M :=
    Int.toNat_le_toNat (by have := (hY (lo+i) ω).2; omega)
  have hNZ (ω : Λ) : ZN ω ≤ M :=
    Int.toNat_le_toNat (by have := (hZ ω).2; omega)
  have hFirstN (f : ℕ → ℝ) :
      (∑ ω, w ω * f (XN ω)) = ∑ ω, u ω * f (XN' ω) :=
    sameFirst (fun i => f (i-lo).toNat)
  have hD (i j : ℕ) : mergerJoint w XN YN i j = D (lo+i) (low+j+1) := by
    unfold mergerJoint D
    apply sum_congr rfl
    intro ω _
    have hXw := Int.toNat_of_nonneg (show 0 ≤ X ω-lo by have := (hX ω).1; omega)
    have hYw := Int.toNat_of_nonneg (show 0 ≤ Y (lo+i) ω-low by have := (hY (lo+i) ω).1; omega)
    congr 1
    apply propext
    change (i ≤ (X ω-lo).toNat ∧ j < (Y (lo+i) ω-low).toNat) ↔ _
    omega
  have hO (i j : ℕ) : mergerOverlap w XN YN i j = O (lo+i) (low+j+1) := by
    unfold mergerOverlap O
    have hpos : lo+((i-1 : ℕ) : ℤ) = max lo (lo+(i : ℤ)-1) := by omega
    apply sum_congr rfl
    intro ω _
    have hXw := Int.toNat_of_nonneg (show 0 ≤ X ω-lo by have := (hX ω).1; omega)
    have hYw := Int.toNat_of_nonneg (show 0 ≤ Y (lo+((i-1 : ℕ) : ℤ)) ω-low by
      have := (hY (lo+((i-1 : ℕ) : ℤ)) ω).1; omega)
    congr 1
    apply propext
    change (i ≤ (X ω-lo).toNat ∧ j < (Y (lo+((i-1 : ℕ) : ℤ)) ω-low).toNat) ↔ _
    rw [← hpos]
    omega
  have hQ (i j : ℕ) : mergerJoint u XN' (fun _ => ZN) i j = Q (lo+i) (low+j+1) := by
    unfold mergerJoint Q
    apply sum_congr rfl
    intro ω _
    have hXw := Int.toNat_of_nonneg (show 0 ≤ X' ω-lo by have := (hX' ω).1; omega)
    have hZw := Int.toNat_of_nonneg (show 0 ≤ Z ω-low by have := (hZ ω).1; omega)
    congr 1
    apply propext
    change (i ≤ (X' ω-lo).toNat ∧ j < (Z ω-low).toNat) ↔ _
    omega
  have hB (j : ℕ) (hj : j < M) : mergerOverlap w XN YN 0 j = mergerJoint u XN' (fun _ => ZN) 0 j := by
    rw [hO,hQ]
    simp only [Nat.cast_zero,add_zero,O,Q,max_eq_left (show lo-1 ≤ lo by omega),
      fun ω => (hX ω).1,fun ω => (hX' ω).1,true_and]
    exact hfirst _ (mem_Icc.mpr ⟨by omega,by
      have hh : (j : ℤ) < high-low := Int.lt_toNat.mp hj
      omega⟩)
  have H := merger_difference_identity w u XN YN XN' ZN N M hNX hNY hNX' hNZ hFirstN hB ψ
  have hLeft (ω : Ω) : ψ (XN ω+YN (XN ω) ω) = φ (X ω + Y (X ω) ω) := by
    dsimp [ψ]
    have hx : lo+(XN ω : ℤ) = X ω := by
      dsimp [XN]
      rw [Int.toNat_of_nonneg (by have := (hX ω).1; omega)]
      omega
    have hy : low+(YN (XN ω) ω : ℤ) = Y (X ω) ω := by
      dsimp [YN]
      rw [hx,Int.toNat_of_nonneg (by have := (hY (X ω) ω).1; omega)]
      omega
    push_cast
    congr 1
    omega
  have hRight (ω : Λ) : ψ (XN' ω+ZN ω) = φ (X' ω+Z ω) := by
    dsimp [ψ,XN',ZN]
    push_cast
    rw [Int.toNat_of_nonneg (by have := (hX' ω).1; omega),
      Int.toNat_of_nonneg (by have := (hZ ω).1; omega)]
    congr 1
    omega
  simp_rw [hLeft,hRight,hD,hO,hQ] at H
  rw [H]
  rw [integer_interval_as_range]
  have hM : (high+1-low).toNat = M+1 := by omega
  rw [hM,sum_range_succ']
  have hLowD (i : ℤ) : D i low = Q i low := by
    unfold D Q
    have H := sameFirst (fun x => if i ≤ x then 1 else 0)
    simp_rw [mul_ite,mul_one,mul_zero] at H
    simpa only [fun ω => (hY i ω).1,fun ω => (hZ ω).1,and_true] using H
  have hLowO (i : ℤ) : D i low = O i low := by
    simp only [D,O,fun ω => (hY i ω).1,fun ω => (hY (max lo (i-1)) ω).1,and_true]
  have hLowQ (i : ℤ) : Q i low = O i low := (hLowD i).symm.trans (hLowO i)
  simp only [Nat.cast_zero,add_zero,hLowD,hLowQ,sub_self,mul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro j hj
  simp_rw [integer_interval_as_range lo hi]
  have hφ₁ (i : ℕ) : ψ (i+j+1) - ψ (i+j) = Δ ((lo+i)+(low+(j+1 : ℕ))) := by
    dsimp only [ψ,Δ]
    push_cast
    congr 1 <;> congr 1 <;> ring
  have hφ₀ (i : ℕ) (h : 0 < i+j) : ψ (i+j) - ψ (i+j-1) = Δ ((lo+i)+(low+(j+1 : ℕ))-1) := by
    dsimp only [ψ,Δ]
    rw [Nat.cast_sub (show 1 ≤ i+j by omega)]
    push_cast
    congr 1 <;> congr 1 <;> ring
  have hJ : (low+(j+1 : ℕ) : ℤ) = low+j+1 := by push_cast; ring
  rw [hJ] at hφ₁ hφ₀
  have hBase : D lo (low+1) = Q lo (low+1) ∧ D lo (low+1) = O lo (low+1) := by
    have hb : (0 : ℕ) < M := Nat.zero_lt_of_lt (mem_range.mp hj)
    have H := hB 0 hb
    rw [hO,hQ] at H
    simp only [Nat.cast_zero,add_zero] at H
    have He : D lo (low+1) = O lo (low+1) := by
      simp only [D,O,max_eq_left (show lo-1 ≤ lo by omega)]
    exact ⟨He.trans H,He⟩
  congr 1
  · apply sum_congr rfl
    intro i hi'
    by_cases h : 0 < i+j
    · rw [hφ₁ i,hφ₀ i h]
      simp only [hJ]
    · have hi₀ : i = 0 := by omega
      have hj₀ : j = 0 := by omega
      simp only [hi₀,hj₀,Nat.zero_add,Nat.cast_zero,Nat.cast_one,add_zero,hBase.1,sub_self,mul_zero]
  · apply sum_congr rfl
    intro i hi'
    by_cases h : 0 < i+j
    · rw [hφ₀ i h]
      simp only [hJ]
    · have hi₀ : i = 0 := by omega
      have hj₀ : j = 0 := by omega
      simp only [hi₀,hj₀,Nat.zero_add,Nat.cast_zero,Nat.cast_one,add_zero,hBase.2,sub_self,mul_zero]

end WindowRanks
