module
public import Inducibility.Insertion
public import Inducibility.Tuples
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Finset
open scoped Classical
variable {α : Type} [Fintype α] (M : Model α) {n : ℕ}

theorem marginal_insert (i : Fin (n+1)) (f : (Fin (n+1) → α) → ℝ) :
    (∑ x, M.mass x * f x) =
      ∑ a, M.w a * ∑ x : Fin n → α, M.mass x * f (i.insertNth a x) := by
  rw [← (Fin.insertNthEquiv (fun _ => α) i).sum_comp (fun x => M.mass x * f x),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.insertNthEquiv_apply, mass]
  rw [Fin.prod_univ_succAbove _ i]
  simp [mul_assoc]

theorem marginal_one (i : Fin n) (f : α → ℝ) :
    (∑ x : Fin n → α, M.mass x * f (x i)) = ∑ a, M.w a * f a := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h : ∑ x : Fin n → α, M.mass x = 1 := by
      unfold mass
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ a => M.w a)]
      simp [M.total]
    rw [M.marginal_insert i (fun x => f (x i))]
    simp only [Fin.insertNth_apply_same, ← sum_mul, h, one_mul]

theorem marginal_two {i j : Fin n} (hij : i ≠ j) (f : α → α → ℝ) :
    (∑ x : Fin n → α, M.mass x * f (x i) (x j)) =
      ∑ a, M.w a * ∑ b, M.w b * f a b := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    rw [M.marginal_insert i (fun x => f (x i) (x (i.succAbove j)))]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, marginal_one]

theorem marginal_three {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : α → α → α → ℝ) :
    (∑ x : Fin n → α, M.mass x * f (x i) (x j) (x k)) =
      ∑ a, M.w a * ∑ b, M.w b * ∑ c, M.w c * f a b c := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hik.symm
    have hjk' : j ≠ k := fun h => hjk (congrArg i.succAbove h)
    rw [M.marginal_insert i (fun x => f (x i) (x (i.succAbove j)) (x (i.succAbove k)))]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, marginal_two M hjk']

private def missing (v a b c : α) : ℝ :=
  M.A v a * (M.A v b * M.A v c * (1 - M.A b c))

private theorem marginal_missing (v : α) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ x : Fin n → α, M.mass x * M.missing v (x i) (x j) (x k)) = M.d v * M.Dv v := by
  rw [M.marginal_three hij hik hjk (M.missing v)]
  unfold d Dv missing
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  ring

private theorem pair_mem_of_rel (x : Fin n → α) {i j : Fin n}
    (hij : i ≠ j) (h : M.rel (x i) (x j)) : {i,j} ∈ M.pairs x := by
  simp [pairs, card_pair hij, M.refl, h, M.symm h]

private theorem triple_point (v : α) (x : Fin n → α) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (if (M.pairs x).card ≤ 1 ∧ ({i,j,k} : Finset (Fin n)) ⊆ M.hits v x then (1 : ℝ) else 0) ≤
      M.missing v (x i) (x j) (x k) + M.missing v (x j) (x i) (x k) +
      M.missing v (x k) (x i) (x j) := by
  split_ifs with hx
  · obtain ⟨hp, hs⟩ := hx
    have hi := (mem_filter.mp (hs (show i ∈ ({i,j,k} : Finset (Fin n)) by simp))).2
    have hj := (mem_filter.mp (hs (show j ∈ ({i,j,k} : Finset (Fin n)) by simp))).2
    have hk := (mem_filter.mp (hs (show k ∈ ({i,j,k} : Finset (Fin n)) by simp))).2
    have bad (a : M.rel (x i) (x j)) (b : M.rel (x i) (x k)) : False := by
      have he := card_le_one.mp hp _ (M.pair_mem_of_rel x hij a) _ (M.pair_mem_of_rel x hik b)
      have : j ∈ ({i,k} : Finset (Fin n)) := he ▸ (show j ∈ ({i,j} : Finset (Fin n)) by simp)
      simp [hij.symm, hjk] at this
    simp only [missing, A, hi, hj, hk, ite_true, one_mul]
    split_ifs <;> first | norm_num; done | exact (bad (by assumption) (by assumption)).elim
  · have hA (a b : α) : 0 ≤ M.A a b := by unfold A; split <;> norm_num
    have hB (a b : α) : 0 ≤ 1 - M.A a b := by unfold A; split <;> norm_num
    have h (a b c : α) : 0 ≤ M.missing v a b c :=
      mul_nonneg (hA _ _) (mul_nonneg (mul_nonneg (hA _ _) (hA _ _)) (hB _ _))
    exact add_nonneg (add_nonneg (h _ _ _) (h _ _ _)) (h _ _ _)

private theorem fixed_triple_bound (v : α) (e : Finset (Fin n)) (he : e.card = 3) :
    (∑ x : Fin n → α, M.mass x * (if (M.pairs x).card ≤ 1 ∧ e ⊆ M.hits v x then (1 : ℝ) else 0)) ≤
      3 * M.d v * M.Dv v := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp he
  refine (sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (M.triple_point v x hij hik hjk)
      (show 0 ≤ M.mass x from prod_nonneg fun _ _ => M.pos _)).trans ?_
  simp only [mul_add, sum_add_distrib, marginal_missing M v hij hik hjk,
    marginal_missing M v hij.symm hjk hik, marginal_missing M v hik.symm hjk.symm hij]
  exact le_of_eq (by ring)

private theorem triple_count (v : α) (x : Fin n → α) :
    (if (M.pairs x).card ≤ 1 then 16 * ((M.hits v x).card.choose 3 : ℝ) else 0) =
      16 * ∑ e ∈ univ.powersetCard 3,
        if (M.pairs x).card ≤ 1 ∧ e ⊆ M.hits v x then (1 : ℝ) else 0 := by
  by_cases h : (M.pairs x).card ≤ 1
  · have hf : ((univ.powersetCard 3).filter fun e => e ⊆ M.hits v x) =
        (M.hits v x).powersetCard 3 := by
      ext e
      simp [and_comm]
    simp [h, sum_boole, hf]
  · simp [h]

theorem triple_bound (n : ℕ) (v : α) :
    (∑ x : Fin n → α, M.mass x *
      (if (M.pairs x).card ≤ 1 then 16 * ((M.hits v x).card.choose 3 : ℝ) else 0)) ≤
    48 * (n.choose 3 : ℝ) * M.d v * M.Dv v := by
  simp_rw [M.triple_count v, mul_left_comm _ (16 : ℝ), ← mul_sum, mul_sum _ _ (M.mass _)]
  rw [sum_comm]
  calc
    _ ≤ 16 * ∑ _e ∈ (univ : Finset (Fin n)).powersetCard 3, 3 * M.d v * M.Dv v :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun e he =>
        M.fixed_triple_bound v e (mem_powersetCard.mp he).2) (by norm_num)
    _ = _ := by simp [nsmul_eq_mul]; ring

end Inducibility.Model
