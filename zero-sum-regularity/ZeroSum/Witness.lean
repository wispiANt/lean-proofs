module
public import ZeroSum.Profile
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Fin
public section
open Combinatorics
namespace ZeroSum

private def coeff (B : ℕ) : Fin (B+1) → ℤ :=
  Fin.cases (-(↑(B^2 : ℕ))) (fun _ => 1)

private theorem sol {B : ℕ} (x : Fin (B+1) → ℕ+) :
    x ∈ linearEqSolSet (coeff B) 0 ↔
    ∑ i : Fin B, (x i.succ).val = B^2 * (x 0).val := by
  rw [mem_linearEqSolSet_iff]
  rw [Fin.sum_univ_succ]
  simp only [coeff, Fin.cases_zero, Fin.cases_succ, one_mul, neg_mul, neg_add_eq_zero]
  exact_mod_cast eq_comm

private theorem twoAux (n : ℕ) (hn : 1 ≤ n) (f : ℕ → Fin 2) :
    ∃ (y : ℕ) (x : Fin (n+1) → ℕ), 0 < y ∧ (∀ i, 0 < x i) ∧
      ∑ i, x i = (n+1)^2*y ∧ ∀ i, f (x i) = f y := by
  let B := n+1
  let q := B^2
  have hB : 0 < B := Nat.succ_pos _
  have hq : 0 < q := pow_pos hB _
  obtain ⟨N,_,h⟩ := profile 2 q q n hq hn
  obtain ⟨a,d,ha,hd,_,_,hp⟩ := h f
  have ha' : 0 < q*a := Nat.mul_pos hq ha
  have hd' : 0 < q*d := Nat.mul_pos hq hd
  have adj (u : ℕ) (hu : 0 < u) (he : f (B*u*(q*a)) = f (u*(q*a))) :
      ∃ (y : ℕ) (x : Fin (n+1) → ℕ), 0 < y ∧ (∀ i, 0 < x i) ∧
        ∑ i, x i = (n+1)^2*y ∧ ∀ i, f (x i) = f y := by
    refine ⟨u*(q*a),fun _ => B*u*(q*a),Nat.mul_pos hu ha',
      fun _ => Nat.mul_pos (Nat.mul_pos hB hu) ha',?_,fun _ => he⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    unfold B
    ring
  by_cases h₁ : f (B*(q*a)) = f (q*a)
  · exact adj 1 (by decide) (by simpa using h₁)
  by_cases h₂ : f (B*B*(q*a)) = f (B*(q*a))
  · exact adj B hB h₂
  have he : f (q*(q*a)) = f (q*a) := by
    change f (B^2*(q*a)) = _
    rw [pow_two]
    omega
  have h₀ : f (q*a) = f (q*d) := by simpa using hp 1 hq 0 (Nat.zero_le _)
  have h₃ : f (q*a+n*d) = f (q*d) := by simpa using hp 1 hq n le_rfl
  refine ⟨q*a+n*d,Fin.cases (q*(q*a)) (fun _ => q*d),by omega,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases
    · exact Nat.mul_pos hq ha'
    · exact hd'
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]
    change q*(q*a)+n*(q*d) = q*(q*a+n*d)
    ring
  · intro i
    cases i using Fin.cases
    · exact he.trans (h₀.trans h₃.symm)
    · exact h₃.symm

private theorem two (n : ℕ) (hn : 1 ≤ n) :
    coeff (n+1) ∈ homogRegularFamily (n+2) 2 := by
  rw [mem_homogRegularFamily_iff_isColorRegular (by decide)]
  constructor
  · intro i
    cases i using Fin.cases <;> simp [coeff]
    omega
  rw [isColorRegular_iff]
  intro χ
  let f : ℕ → Fin 2 := fun m => if h : 0 < m then χ ⟨m,h⟩ else 0
  obtain ⟨y,x,hy,hx,he,hc⟩ := twoAux n hn f
  let z : Fin (n+2) → ℕ+ := Fin.cases ⟨y,hy⟩ (fun i => ⟨x i,hx i⟩)
  refine ⟨z,(sol z).mpr he,isMonoTuple_iff.mpr ⟨χ ⟨y,hy⟩,?_⟩⟩
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change χ ⟨x j,hx j⟩ = _
    simpa only [f,dite_eq_left (hx j),dite_eq_left hy] using hc j

private theorem block {B x y : ℕ} (hb : 1 < B) (hy : 0 < y)
    (hle : x ≤ B^2*y) (hc : Nat.log B x % 3 = Nat.log B y % 3) : x < B*y := by
  by_contra! hx
  have h := Nat.log_mono_right (b := B) hx
  have h' := Nat.log_mono_right (b := B) hle
  have hb' : 0 < B := by omega
  rw [mul_comm B y,Nat.log_mul_base hb hy.ne'] at h
  rw [mul_comm (B^2) y,pow_two,← mul_assoc,
      Nat.log_mul_base hb (Nat.mul_pos hy hb').ne',Nat.log_mul_base hb hy.ne'] at h'
  omega

private theorem three (B : ℕ) (hb : 1 < B) :
    coeff B ∉ homogRegularFamily (B+1) 3 := by
  intro h
  rw [mem_homogRegularFamily_iff_isColorRegular (by decide)] at h
  let χ : ℕ+ → Fin 3 := fun x => ⟨Nat.log B x.val % 3, by omega⟩
  obtain ⟨z,hz,hc⟩ := isColorRegular_iff.mp h.2 χ
  rw [isMonoTuple_iff] at hc
  obtain ⟨c,hc⟩ := hc
  rw [sol] at hz
  have : NeZero B := ⟨by omega⟩
  have hlt : ∑ i : Fin B, (z i.succ).val < ∑ _i : Fin B, B*(z 0).val := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i hi
    apply block (y := (z 0).val) hb (z 0).property
    · rw [← hz]
      exact Finset.single_le_sum (f := fun j : Fin B => (z j.succ).val)
        (fun _ _ => Nat.zero_le _) hi
    · exact congrArg Fin.val ((hc i.succ).trans (hc 0).symm)
  rw [hz,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    ← mul_assoc,pow_two] at hlt
  exact lt_irrefl _ hlt

theorem separation (k : ℕ) (hk : 3 ≤ k) :
    ¬ (homogRegularFamily k 2 ⊆ homogRegularFamily k 3) := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  exact fun h => three (n+1) (by omega) (h (two n (by omega)))

end ZeroSum
