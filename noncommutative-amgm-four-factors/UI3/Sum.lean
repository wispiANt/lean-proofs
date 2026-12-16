module
public import UI3.Average

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]

def total (f : Fin n → Fin n → Fin n → ℝ) := ∑ a, off f a

lemma total_add (f g : Fin n → Fin n → Fin n → ℝ) :
    total (fun a b c => f a b c + g a b c) = total f + total g := by
  simp [total,off,← sum_add_distrib,ite_add_zero]

lemma total_swap (f : Fin n → Fin n → Fin n → ℝ) :
    total (fun a b c => f b a c) = total f := by
  unfold total off
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [distinct]
  grind

lemma total_flip (f : Fin n → Fin n → Fin n → ℝ) :
    total (fun a b c => f a c b) = total f := by
  refine sum_congr rfl fun a _ => ?_
  unfold off
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [distinct]
  grind

lemma total_sym {t : ℝ} (s : Fin n → Slot m ℂ t)
    (f : Slot m ℂ t → Slot m ℂ t → Slot m ℂ t → ℝ) :
    total (fun a b c => Slot.sym (s a) (s b) (s c) f) =
      6 * total (fun a b c => f (s a) (s b) (s c)) := by
  let g := fun a b c => f (s a) (s b) (s c)
  have r := total_swap g
  have u := total_flip g
  have v := total_swap (fun a b c => g a c b)
  have w := total_flip (fun a b c => g b a c)
  have z := total_swap (fun a b c => g c a b)
  unfold g at *
  simp only [Slot.sym,total_add]
  linarith only [r,u,v,w,z]

lemma total_nn {f : Fin n → Fin n → Fin n → ℝ} (h : ∀ a b c, 0 ≤ f a b c) :
    0 ≤ total f ∧ (total f = 0 → ∀ a b c, distinct a b c → f a b c = 0) := by
  let g := fun a b c => if distinct a b c then f a b c else 0
  have p (a b c) : 0 ≤ g a b c := by unfold g; split; exact h ..; exact le_rfl
  have q (a b) : 0 ≤ ∑ c, g a b c := sum_nonneg fun c _ => p a b c
  have r (a) : 0 ≤ off f a := sum_nonneg fun b _ => q a b
  refine ⟨sum_nonneg fun a _ => r a, fun e a b c d => ?_⟩
  have i := (sum_eq_zero_iff_of_nonneg (fun x _ => r x)).mp e a (mem_univ a)
  have j := (sum_eq_zero_iff_of_nonneg (fun x _ => q a x)).mp i b (mem_univ b)
  simpa only [g,ite_eq_left d] using
    (sum_eq_zero_iff_of_nonneg (fun x _ => p a b x)).mp j c (mem_univ c)

lemma total_gap {t : ℝ} (s : Fin n → Slot m ℂ t) :
    total (fun a b c => (s a).gap (s b) (s c)) =
      ∑ a, ((2*((n:ℝ)-1)*(n-2))*(s a).budget -
        off (fun i j l => (s i).score (s j) (s l)) a) := by
  unfold total
  refine sum_congr rfl fun a _ => ?_
  simp only [exclude,Slot.gap,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

namespace Phases
variable (p : Phases n) {A : Fin n → Mat d ℂ} {P Q : Mat d ℂ} {t : ℝ}
lemma score_sum (ha : ∀ i, 0 ≤ A i) (s : Fin n → Slot (Fin n × d) ℂ t)
    (x : ∀ a, (s a).X = p.big a A) (u : ∀ a, (s a).u = Two.liftM (p.column a A) P)
    (v : ∀ a, (s a).v = Two.liftM (p.column a A) Q) (a : Fin n) :
    off (fun i j l => (s i).score (s j) (s l)) a =
      2*(n:ℝ)^2 * tr ((P-Q)*F₃ A) := by
  have e (Y : Mat (Fin n × d) ℂ) :
      tr (((s a).u - (s a).v)*Y) =
        tr ((P-Q)*((p.column a A)ᴴ * Y * p.column a A)) := by
    rw [u,v,Two.liftM,Two.liftM,← Matrix.sub_mul,← Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    rw [rot (p.column a A)]
    simp only [Matrix.mul_assoc]
  have r := congrArg (fun M => tr ((P-Q)*M)) (p.compressed a ha)
  simp only [off,Slot.score,x,e,Matrix.mul_sum,Matrix.sum_mul,tr_sum,Matrix.mul_smul,tr_smul] at r ⊢
  refine Eq.trans ?_ r
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp [tr]
