module
public import Critical.Half
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Real Filter Topology
namespace Critical.One
variable {r k : ℕ} {p : Fin r → ℝ} {q : ℝ}

def Improves (p : Fin r → ℝ) := ∃ (k : ℕ) (i j : Fin r) (D : Family k),
  1 ≤ k ∧ i ≠ j ∧ Downward D ∧ Cross 1 (fun a => dual (paired i j D a)) ∧
    G p < score p (fun a => dual (paired i j D a))

theorem prod_lower (hp : Parameters p) (S : Finset (Fin r)) :
    1 - (∑ i ∈ S, (1-p i)) ≤ ∏ i ∈ S, p i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    linarith only [mul_le_mul_of_nonneg_left ih (hp.valid i).1.le,
      mul_nonneg (hp.omit i).1.le (sum_nonneg (s := S) (fun j _ => (hp.omit j).1.le))]

theorem star_bound (hp : Parameters p) (h : ∀ i, 1-p i ≤ 1/2) : 1/4 ≤ ∏ i, p i := by
  have g (i) : 2*(1-p i)*log (1/2) ≤ log (p i) := by
    have l := strictConcaveOn_log_Ioi.concaveOn.2 (x := (1/2:ℝ)) (y := 1)
      (by norm_num) (by norm_num) (by linarith [(hp.omit i).1] : 0 ≤ 2*(1-p i))
      (by linarith [h i] : 0 ≤ 1-2*(1-p i)) (by ring)
    simp only [smul_eq_mul,log_one,mul_zero,add_zero] at l
    rwa [show 2*(1-p i)*(1/2)+(1-2*(1-p i))*1=p i by ring] at l
  have b := sum_le_sum (s := univ) (fun i _ => g i)
  rw [← sum_mul,← mul_sum,hp.critical,mul_one] at b
  apply (log_le_log_iff (by norm_num) (prod_pos fun i _ => (hp.valid i).1)).mp
  rw [log_prod (fun i _ => (hp.valid i).1.ne'),show (1/4:ℝ) = (1/2)*(1/2) by norm_num,
    log_mul (by norm_num) (by norm_num)]
  linarith

def proper (k : ℕ) : Family k := univ.erase univ

theorem proper_mass (q : ℝ) (k : ℕ) : μ q (proper k) = 1-q^k := by
  have a := add_sum_erase (univ : Family k) (fun X => q^X.card*(1-q)^(k-X.card)) (mem_univ univ)
  have b := mass_univ q k
  unfold μ at b ⊢
  rw [b] at a
  simp only [card_univ,Fintype.card_fin,tsub_self,pow_zero,mul_one] at a
  unfold proper
  linarith

theorem improve_star {i j : Fin r} (e : i ≠ j) (hk : 1 ≤ k)
    (h : G p < (1-(1-p i)^k)*(∏ a ∈ univ.erase i, p a)^k) : Improves p := by
  have d : Downward (proper k) := by
    intro X hx Y y
    refine mem_erase.mpr ⟨fun a => (mem_erase.mp hx).1 ?_,mem_univ _⟩
    exact eq_univ_of_forall fun b => y (by rw [a]; exact mem_univ _)
  refine ⟨k,i,j,proper k,hk,e,d,paired_cross e d,?_⟩
  rw [paired_value e,proper_mass,proper_mass,sub_sub_cancel,rest, mul_assoc,← mul_pow,
    mul_prod_erase _ _ (mem_erase.mpr ⟨e.symm,mem_univ _⟩)]
  exact h

theorem close_power (hq : q ∈ Set.Ioo (0:ℝ) 1) (h : 1/2 < q) :
    ∃ k : ℕ, 1 ≤ k ∧ 3/8 < q^k ∧ q^k < 5/8 := by
  classical
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
  have e : ∃ k : ℕ, q^k < 5/8 := (a.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<5/8))).exists
  have z := Nat.find_spec e
  have u : 1 ≤ Nat.find e := Nat.pos_of_ne_zero (by intro f; rw [f,pow_zero] at z; norm_num at z)
  by_cases b : q < 5/8
  · exact ⟨1,le_rfl,by rw [pow_one]; linarith,by rwa [pow_one]⟩
  have w := le_of_not_gt (Nat.find_min e (show Nat.find e-1 < Nat.find e by omega))
  refine ⟨_,u,?_,z⟩
  have f := mul_le_mul w (le_of_not_gt b) (by norm_num) (pow_nonneg hq.1.le _)
  rw [← pow_succ,Nat.sub_add_cancel u] at f
  linarith

theorem reduce (hp : Parameters p) (hr : 3 ≤ r) (h : ¬Improves p) :
    15/64 < G p ∧ ∃ i, 1/2 < 1-p i := by
  have aux (i : Fin r) : ∃ j, i ≠ j := by
    obtain ⟨j,hj⟩ := rest_ne hr i i
    exact ⟨j,(mem_erase.mp hj).1.symm⟩
  have a : ∃ i, 1/2 < 1-p i := by
    by_contra! b
    let i : Fin r := ⟨0,by omega⟩
    obtain ⟨j,e⟩ := aux i
    apply h
    apply improve_star e (k := 1) le_rfl
    rw [pow_one,pow_one,sub_sub_cancel,mul_prod_erase _ _ (mem_univ i)]
    exact (two_small hp hr).1.trans_le (star_bound hp b)
  refine ⟨?_,a⟩
  obtain ⟨i,w⟩ := a
  obtain ⟨j,e⟩ := aux i
  obtain ⟨k,hk,l,u⟩ := close_power (hp.omit i) w
  have s := (add_sum_erase univ (fun a => 1-p a) (mem_univ i)).trans hp.critical
  have m : 1-p i ≤ ∏ a ∈ univ.erase i, p a := by linarith [prod_lower hp (univ.erase i)]
  by_contra! z
  apply h
  apply improve_star e hk
  exact lt_of_lt_of_le (by nlinarith : G p < (1-(1-p i)^k)*(1-p i)^k)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp.omit i).1.le m _) (by linarith))
end Critical.One
