module
public import Critical.SingletonCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem product_error {x y w : Fin r → ℝ} (S : Finset (Fin r))
    (a : ∀ m, x m ∈ Set.Icc (0:ℝ) 1) (b : ∀ m, y m ∈ Set.Icc (0:ℝ) 1)
    (c : ∀ m, 0 ≤ w m) (h : ∀ m ∈ S, x m ≤ y m+w m) :
    ∏ m ∈ S, x m ≤ (∏ m ∈ S, y m)+∑ m ∈ S, w m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert m S hm ih =>
    specialize ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [prod_insert hm,prod_insert hm,sum_insert hm]
    have l := prod_le_one₀ (s := S) (f := x) (fun i _ => (a i).1) (fun i _ => (a i).2)
    linarith only [mul_le_mul_of_nonneg_right (h m (mem_insert_self _ _))
        (prod_nonneg (s := S) (f := x) (fun i _ => (a i).1)),
      mul_le_of_le_one_right (c m) l,mul_le_mul_of_nonneg_left ih (b m).1,
      mul_le_of_le_one_left (sum_nonneg (s := S) (fun i _ => c i)) (b m).2]

theorem empty_product (X : Cells r k) (b : ∀ i, X i ∅ ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (Fin r)) : (∏ m ∈ S, X m ∅)*(1+emptyLoss S X) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [emptyLoss]
  | @insert i S hi ih =>
    rw [prod_insert hi,show emptyLoss (insert i S) X = 1-X i ∅+emptyLoss S X from sum_insert hi]
    have z := prod_nonneg (s := S) (f := fun m => X m ∅) (fun m _ => (b m).1)
    have d : 0 ≤ emptyLoss S X := sum_nonneg fun m _ => sub_nonneg.mpr (b m).2
    linarith only [ih,mul_nonneg z (sq_nonneg (1-X i ∅)),
      mul_nonneg (mul_nonneg z (sub_nonneg.mpr (b i).2)) d]

def hits (p : Fin r → ℝ) (X : Cells r k) (i m : Fin r) :=
  ∑ a ∈ strong (X i), (1-p m)*X m {a}

theorem hit_total (hp : Parameters p) (ne : i ≠ j) (e : p j = 1-p i+ε)
    (b : Admissible p 1 P) (s : Small α ε) (h : Estimates α ε η p i j P k)
    (l : 1-p i ≤ 1/2) (v : 0 ≤ η) (u : η ≤ 1)
    (w : ε*k*(hitFactor r α*k^2) ≤ t*(1-p i)^k) :
    ∑ m ∈ One.rest i j, hits p (P k) i m ≤
      t*(lossF (1-p i) (P k) i j+emptyLoss (One.rest i j) (P k)) := by
  let Z := lossF (1-p i) (P k) i j+emptyLoss (One.rest i j) (P k)
  let C := hitFactor r α*k^2*Z
  have d : 0 ≤ Z := add_nonneg (lossF_nonneg hp _ _ _)
    (sum_nonneg fun m _ => sub_nonneg.mpr (b.cube.2 k m ∅))
  have g := hitFactor_pos r s.ha
  have c : 0 ≤ C := by unfold C; positivity
  apply le_of_mul_le_mul_left _ (pow_pos (hp.omit i).1 k)
  rw [mul_sum]
  calc
    _ ≤ ∑ m ∈ One.rest i j, (1-p m)*(k*C) := by
      apply sum_le_sum
      intro m hm
      rw [hits,mul_sum]
      refine le_trans (sum_le_sum (g := fun _ => (1-p m)*C) ?_) ?_
      · intro a ha
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (cell_charge hp b s h l v u a ha m hm) (hp.omit m).1.le
      rw [sum_const,nsmul_eq_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_finset_fin_le _) c) (hp.omit m).1.le
    _ = ε*(k*C) := by rw [← sum_mul]; exact congrArg (· * (k*C)) (rest_share hp ne e)
    _ ≤ _ := by change _ ≤ _*(t*Z); unfold C; linarith only [mul_le_mul_of_nonneg_right w d]

theorem extra_gain (hp : Parameters p) (b : Admissible p 1 P) (i j : Fin r) (k : ℕ)
    (l : 1/8 ≤ ∏ m ∈ One.rest i j, P 0 m ∅)
    (u : emptyLoss (One.rest i j) (P k) ≤ 1) :
    emptyLoss (One.rest i j) (P k)/8-2*(∑ m ∈ One.rest i j, hits p (P k) i m) ≤
      (∏ m ∈ One.rest i j, (p m)^(strong (P k i)).card)-(∏ m ∈ One.rest i j, P 0 m ∅) := by
  let S := One.rest i j
  let n := (strong (P k i)).card
  have a (m) : P k m ∅ ∈ Set.Icc (0:ℝ) 1 := ⟨b.cube.1 k m ∅,b.cube.2 k m ∅⟩
  have y (m) : 0 ≤ p m^n := (pow_pos (hp.valid m).1 _).le
  have w (m) : 0 ≤ hits p (P k) i m :=
    sum_nonneg fun x _ => mul_nonneg (hp.omit m).1.le (b.cube.1 k m {x})
  have q := product_error (x := fun m => P 0 m ∅) (y := fun m => p m^n*P k m ∅) S
    (fun m => ⟨b.cube.1 0 m ∅,b.cube.2 0 m ∅⟩)
    (fun m => ⟨mul_nonneg (y m) (a m).1,(mul_le_of_le_one_right (y m) (a m).2).trans
      (pow_le_one₀ (hp.valid m).1.le (hp.valid m).2.le)⟩)
    w (fun m _ => (b.law.base k m).le.trans (hit_average (hp.valid m) _
      ((b.order k).1 m) (fun A => b.cube.1 k m A)))
  rw [prod_mul_distrib] at q
  have d : 0 ≤ emptyLoss S (P k) := sum_nonneg fun m _ => sub_nonneg.mpr (a m).2
  have r := mul_le_mul_of_nonneg_left (empty_product _ a S) (prod_nonneg (s := S) (fun m _ => y m))
  unfold S n at *
  linarith only [r,mul_le_mul_of_nonneg_right q (add_nonneg zero_le_one d),
    mul_le_mul_of_nonneg_right u (sum_nonneg (s := One.rest i j) (fun m _ => w m)),
    mul_le_mul_of_nonneg_right l d]
end Critical.TwoRow
