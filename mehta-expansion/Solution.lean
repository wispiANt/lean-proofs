module

public import Chet
public import Spectral
public import Cut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Order.Interval.Finset.Fin

/-! Mehta, arXiv:2301.08181v1, Question 2 and Definition 4.1. -/
@[expose] public section

noncomputable section
namespace Mehta
open Finset Matrix Polynomial
open scoped Classical

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

/-- Doubly stochastic, with nonnegative real entries. -/
def Stochastic (A : Mat n) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

/-- Remove exactly one Perron root before taking the least real-part deficit. -/
def deficits (A : Mat n) : Finset ℝ :=
  ((A.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).toFinset.image (fun z => 1 - z.re)

def gap (A : Mat n) : ℝ := sInf (deficits A : Set ℝ)

def cuts (n : ℕ) := {S : Finset (Fin n) | 0 < S.card ∧ 2 * S.card ≤ n}

def ratio (A : Mat n) (S : Finset (Fin n)) :=
  (∑ i ∈ S, ∑ j ∈ Sᶜ, A i j) / (S.card : ℝ)

def expansion (A : Mat n) := sInf (ratio A '' cuts n)

def ratios (n : ℕ) : Set ℝ :=
  {x | ∃ A : Mat n, Stochastic A ∧ 0 < gap A ∧ expansion A / gap A = x}

/-- Definition 4.1 on the domain where the quotient is defined. -/
def Γ (n : ℕ) : ℝ := sInf (ratios n)

theorem ratio_nonneg {A : Mat n} (ha : Stochastic A) (S : Finset (Fin n)) :
    0 ≤ ratio A S :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ha.1 i j) (by positivity)

theorem exp_bdd {A : Mat n} (ha : Stochastic A) : BddBelow (ratio A '' cuts n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨S, _, rfl⟩
  exact ratio_nonneg ha S

theorem ratios_bdd : BddBelow (ratios n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, ha, hg, rfl⟩
  apply div_nonneg _ hg.le
  apply Real.sInf_nonneg
  rintro _ ⟨S, _, rfl⟩
  exact ratio_nonneg ha S

open Chet
variable {m : ℕ} {h : ℕ → ℝ}

theorem stochastic (hm : 0 < m) (hc : Construction m h) : Stochastic (matrix m h) := by
  have col := columns (m:=m) (row_sum_lt h)
  refine ⟨Chet.nonnegative hm hc, ?_, col⟩
  intro i
  exact (sum_congr rfl (fun j _ => reflected i j)).trans
    ((Equiv.sum_comp (Fin.revPerm (n:=m+1)) (fun j => matrix m h j i.rev)).trans (col i.rev))

/-- The first-row orbit is a basis. In this basis the transition advances
one position and fixes the last position. Compare Chet.trace_one. -/
theorem characteristic {M : Square m} {r c : ℝ}
    (b : Band M 1 r) (hr : 0 < r) (col : ∀ j, ∑ i, M i j = 1)
    (uniform : ∀ j, (M^m) 0 j = c) :
    M.charpoly = X^m * (X - 1) := by
  let P : Square m := Matrix.of fun i j => (M^i.val) 0 j
  have hp : P.IsLowerTriangular := by
    intro i j lt
    change i.val < j.val at lt
    exact ((b.pow i.val) 0 j).1 (by simp [lt])
  have hu : IsUnit P.det := by
    rw [det_of_isLowerTriangular P hp,isUnit_iff_ne_zero]
    apply prod_ne_zero_iff.mpr
    intro i _
    change (M^i.val) 0 i ≠ 0
    rw [((b.pow i.val) 0 i).2 (by simp)]
    exact pow_ne_zero _ hr.ne'
  let f (i : Fin (m+1)) : Fin (m+1) := ⟨min (i.val+1) m, by omega⟩
  let T : Square m := Matrix.of fun i j => if f i = j then 1 else 0
  have eq : P*M = T*P := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [P,T,Matrix.of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    rw [← Matrix.mul_apply,← pow_succ]
    dsimp [f]
    rcases lt_or_ge i.val m with hi|hi
    · rw [min_eq_left (by omega)]
    · rw [min_eq_right (by omega),show i.val = m by omega,pow_succ,Matrix.mul_apply]
      simp_rw [uniform]
      rw [← mul_sum, col,mul_one]
  have ht : T.IsUpperTriangular := by
    intro i j lt
    change j.val < i.val at lt
    have ne : f i ≠ j := fun e => by
      have := congrArg Fin.val e
      dsimp [f] at this
      omega
    simp [T,ne]
  calc
    M.charpoly = (P⁻¹ * (P*M)).charpoly := by rw [← Matrix.mul_assoc,nonsing_inv_mul P hu,one_mul]
    _ = T.charpoly := by rw [eq,Matrix.charpoly_mul_comm,Matrix.mul_assoc,mul_nonsing_inv P hu,mul_one]
    _ = _ := by
      rw [charpoly_of_isUpperTriangular T ht,Fin.prod_univ_castSucc]
      have diag (i : Fin m) : T i.castSucc i.castSucc = 0 := by
        have ne : f i.castSucc ≠ i.castSucc := fun e => by
          have := congrArg Fin.val e
          simp [f] at this
        simp [T,ne]
      have last : f (Fin.last m) = Fin.last m := by ext; simp [f]
      simp_rw [diag]
      simp [T,last]

theorem gap_one {M : Square m} (hm : 0 < m)
    (hc : M.charpoly = X^m * (X - 1)) : gap M = 1 := by
  have roots : (M.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1 =
      Multiset.replicate m 0 := by
    rw [hc,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_one,roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
        (by simpa using (X_sub_C_ne_zero (1 : ℂ)))),
      roots_X_pow,Multiset.nsmul_singleton,← C_1,roots_X_sub_C,
      Multiset.erase_add_right_pos _ (by simp)]
    simp
  have e : (deficits M : Set ℝ) = {1} := by
    ext x
    simp [deficits,roots,hm.ne']
  rw [gap,e,csInf_singleton]

theorem prefix_flow (k : Fin (m+1)) (hk : 0 < k.val) :
    (∑ i ∈ Iio k, ∑ j ∈ (Iio k)ᶜ, matrix m h i j) = h 0 := by
  let p : Fin (m+1) := ⟨k.val-1,by omega⟩
  have ep : p.val + 1 = k.val := by dsimp [p]; omega
  have b := band_matrix m h
  rw [sum_eq_single_of_mem p (mem_Iio.mpr (show p.val < k.val by omega))]
  · rw [sum_eq_single_of_mem k (by simp), (b p k).2 ep, pow_one]
    intro j hj ne
    have le : k ≤ j := by simpa using hj
    exact (b p j).1 (by rw [ep]; exact Fin.lt_def.mp (lt_of_le_of_ne le (Ne.symm ne)))
  intro i hi ne
  have lt : i.val < k.val := Fin.lt_def.mp (mem_Iio.mp hi)
  have ni : i.val ≠ p.val := fun e => ne (Fin.ext e)
  apply sum_eq_zero
  intro j hj
  have le : k.val ≤ j.val := Fin.le_def.mp (by simpa using hj : k ≤ j)
  exact (b i j).1 (by omega)

/-- Bernoulli gives a single bound for both parities. -/
theorem root_bound (hm : 0 < m) (hc : Construction m h) :
    h 0 * ((m:ℝ)+1) ≤ m := by
  have hn : 0 < (m:ℝ)+1 := by positivity
  have inv : ((m:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have bern := one_add_mul_le_pow (a := -((m:ℝ)+1)⁻¹) (by linarith) m
  have e : 1 + (m:ℝ) * -((m:ℝ)+1)⁻¹ = ((m:ℝ)+1)⁻¹ := by
    field_simp
    ring
  rw [e] at bern
  have bound := hc.2.1.le.trans bern
  have le : h 0 ≤ 1 + -((m:ℝ)+1)⁻¹ := by
    by_contra! gt
    exact (not_lt_of_ge bound) (pow_lt_pow_left₀ gt (by linarith) hm.ne')
  calc
    _ ≤ (1 + -((m:ℝ)+1)⁻¹) * ((m:ℝ)+1) := mul_le_mul_of_nonneg_right le hn.le
    _ = _ := by rw [add_mul,neg_mul,inv_mul_cancel₀ hn.ne']; ring

theorem small_expansion (hm : 0 < m) (hc : Construction m h) :
    expansion (matrix m h) ≤ 2 / ((m:ℝ)+1) := by
  let k : Fin (m+1) := ⟨(m+1)/2, by omega⟩
  have hk : 0 < k.val := by dsimp [k]; omega
  have hs : Iio k ∈ cuts (m+1) := by
    simp only [cuts,Set.mem_ofPred_eq,Fin.card_Iio]
    dsimp [k]
    omega
  refine (csInf_le (exp_bdd (stochastic hm hc)) (Set.mem_image_of_mem _ hs)).trans ?_
  rw [ratio,prefix_flow k hk,Fin.card_Iio,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (root_bound hm hc).trans ?_
  exact_mod_cast (show m ≤ 2 * k.val by dsimp [k]; omega)

theorem witness (hn : 2 ≤ n) :
    ∃ A : Mat n, Stochastic A ∧ gap A = 1 ∧ expansion A ≤ 2 / n := by
  obtain _|m := n
  · omega
  have hm : 0 < m := by omega
  obtain ⟨r,H,D,w⟩ : ∃ r H D, SeriesWitness m r H D := by
    rcases lt_or_ge m 128 with small|large
    · obtain ⟨h,hc⟩ := exists_parameters hm
      exact ⟨_,finite_bridge hm small hc.1 hc.2.1⟩
    · exact large_bridge large
  have hc := identifies hm w
  have ha := stochastic hm hc
  refine ⟨_,ha,gap_one hm (characteristic (band_matrix _ _) hc.1 ha.2.2 (uniform_first w)),?_⟩
  simpa using small_expansion hm hc

theorem gamma_upper (hn : 2 ≤ n) : Γ n ≤ 2 / n := by
  obtain ⟨A,ha,he,hb⟩ := witness hn
  have mem : expansion A / gap A ∈ ratios n := ⟨A,ha,by rw [he]; norm_num,rfl⟩
  exact (csInf_le ratios_bdd mem).trans (by rwa [he,div_one])

theorem gap_le {A : Mat n} {z : ℂ}
    (hz : z ∈ (A.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1) :
    gap A ≤ 1 - z.re := by
  apply csInf_le (deficits A).finite_toSet.bddBelow
  exact mem_image.mpr ⟨z,Multiset.mem_toFinset.mpr hz,rfl⟩

theorem expansion_lower (hn : 2 ≤ n) {A : Mat n} (ha : Stochastic A) (hg : 0 < gap A) :
    gap A / (4*n) ≤ expansion A := by
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let d := gap A / (4*n)
  obtain ⟨B,left,right,tr⟩ := resolvent A ha.2.1 hn (gap A) d hg
    (by unfold d; positivity) (fun _ hz => gap_le hz)
  have ne : (cuts n).Nonempty := ⟨{⟨0,by omega⟩},by simp [cuts,hn]⟩
  apply le_csInf (ne.image (ratio A))
  rintro _ ⟨S,hs,rfl⟩
  exact cut_lower A B ha.1 ha.2.1 ha.2.2 hn _ d hg rfl left right tr S hs.1 hs.2

theorem gamma_lower (hn : 2 ≤ n) : 1 / (4*n : ℝ) ≤ Γ n := by
  obtain ⟨A,ha,he,_⟩ := witness hn
  have ne : (ratios n).Nonempty := ⟨_,A,ha,by rw [he]; norm_num,rfl⟩
  apply le_csInf ne
  rintro _ ⟨M,hM,hg,rfl⟩
  rw [le_div_iff₀ hg,div_mul_eq_mul_div,one_mul]
  exact expansion_lower hn hM hg

/-- Direct existential form of Question 2. The gap is one in every dimension. -/
theorem separation (hn : 2 ≤ n) :
    ∃ A : Mat n, Stochastic A ∧ gap A = 1 ∧
      gap A / (4*n) ≤ expansion A ∧ expansion A ≤ 2 * gap A / n := by
  obtain ⟨A,ha,he,hb⟩ := witness hn
  exact ⟨A,ha,he,expansion_lower hn ha (by rw [he]; norm_num),by rwa [he,mul_one]⟩

/-- Mehta's Question 2, with the lower constant of Theorem 1.2. -/
theorem question_two (hn : 2 ≤ n) : 1 / (15*n : ℝ) ≤ Γ n ∧ Γ n ≤ 2 / n := by
  refine ⟨le_trans ?_ (gamma_lower hn), gamma_upper hn⟩
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Mehta
