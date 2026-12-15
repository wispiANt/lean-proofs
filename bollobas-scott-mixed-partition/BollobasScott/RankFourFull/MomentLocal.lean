module

public import BollobasScott.RankFourFull.MomentEngine

@[expose] public section

namespace BollobasScott.RankFour.Full.Mix
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ} {S : Finset E} {A : E → Finset ι} {w b : E → ℝ}

lemma dot_cs (nn : ∀ s, 0 ≤ μ s) (f g : State ι → ℝ) :
    (dot μ f g)^2 ≤ moment μ f * moment μ g := by
  have eq (v : State ι → ℝ) : ∑ s, (√(μ s)*v s)^2 = moment μ v := by
    unfold moment mean
    refine sum_congr rfl fun s _ => ?_
    rw [mul_pow,Real.sq_sqrt (nn s)]
  have a : dot μ f g = ∑ s, (√(μ s)*f s)*(√(μ s)*g s) := by
    unfold dot mean
    refine sum_congr rfl fun s _ => ?_
    linarith only [congrArg (fun x => x*(f s*g s)) (Real.sq_sqrt (nn s))]
  rw [a,← eq,← eq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma cross (h : Fixed u μ) (G P : State ι → ℝ) {B W R : ℝ}
    (hw : 0 ≤ W) (hr : 0 ≤ R) (cap : ∀ s, |B*P s| ≤ W) (small : moment μ G ≤ R^2) :
    -B * dot μ (fun s => u s * G s) P ≤ √(moment μ u)*W*R := by
  let f := fun s => -(B*P s)*G s
  have m : moment μ f ≤ W^2 * moment μ G := by
    simp only [moment,mean,mul_sum]
    refine sum_le_sum fun s _ => ?_
    have a : (B * P s)^2 ≤ W^2 := by
      nlinarith only [sq_abs (B*P s),mul_self_le_mul_self (abs_nonneg _) (cap s)]
    dsimp [f]
    rw [mul_pow,neg_sq,mul_left_comm (W^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (sq_nonneg _)) (h.nn s)
  have b : -B * dot μ (fun s => u s * G s) P = dot μ u f := by
    simp only [dot,mean,mul_sum,f]
    exact sum_congr rfl fun _ _ => by ring
  rw [b]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt h.pos.le]
  refine (dot_cs h.nn _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (m.trans (mul_le_mul_of_nonneg_left small (sq_nonneg _))) h.pos.le

omit [Fintype ι] [DecidableEq ι] in
lemma poly_cap {B : ℝ} (hp : 0 ≤ B) (hw : 0 ≤ w)
    (hb : ∀ e ∈ S, B ≤ b e) (A : E → Finset ι) (s : State ι) :
    |B * poly S A w s| ≤ mass S b w := by
  rw [poly,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun e he => ?_
  have p : 0 ≤ w e := hw e
  rw [abs_mul,abs_mul,chi_abs,abs_of_nonneg hp,abs_of_nonneg p,mul_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (hb e he) p

def fee (C v : ℝ) (b : E → ℝ) (e : E) := C*√v*b e

lemma fee_sum (C v : ℝ) (S : Finset E) (b w : E → ℝ) :
    mass S (fee C v b) w = C * (√v * mass S b w) := by
  simp only [mass,fee,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma scalar_step {n m z p y C K : ℝ} (hn : 0 < n)
    (eq : m^2 + z^2 = n^2) (hp : 0 ≤ p) (hy : p ≤ y)
    (mode : (C = 1 ∧ K = 0) ∨ (C = 8/5 ∧ K = 111/50)) :
    n*(z^2+p^2+K*p*z+p*(m+C*(y-p))) ≤ (n+C*y)*(z^2+n*(C*p)) := by
  have linear : n*(m+K*z) ≤ C*(n^2+z^2) := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · nlinarith [sq_nonneg (n-m)]
    linarith only [eq,sq_nonneg (n-m),sq_nonneg (z-37/70*n),sq_nonneg n]
  have a := mul_le_mul_of_nonneg_left linear hp
  have b := mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg z)
  have c := mul_nonneg hn.le (mul_nonneg hp (sub_nonneg.mpr hy))
  have d := mul_nonneg hn.le (sq_nonneg p)
  rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [a,b,c,d]

theorem local_step {C K : ℝ} (i : ι)
    (mode : (C = 1 ∧ K = 0) ∨ (C = 8/5 ∧ K = 111/50)) (hw : 0 ≤ w)
    (hb : ∀ e ∈ S, 0 ≤ b e) (hn : 0 < N S w)
    (der : moment μ (grad S A w i) ≤ normSq (touch S A i) w +
      (√(moment μ u)*mass (touch S A i) b w)^2 +
      K*(√(moment μ u)*mass (touch S A i) b w)*N (touch S A i) w)
    (cr : -biases (score μ u) i * dot μ (fun s => u s * poly (rest S A i) A w s)
        (grad S A w i) ≤ √(moment μ u)*mass (touch S A i) b w *
        (N (rest S A i) w + mass (rest S A i) (fee C (moment μ u) b) w)) :
    N S w * localCost μ u S A w i ≤ (N S w + mass S (fee C (moment μ u) b) w) *
      (normSq (touch S A i) w + N S w * mass (touch S A i) (fee C (moment μ u) b) w) := by
  have e : N (rest S A i) w ^2 + N (touch S A i) w ^2 = N S w ^2 := by
    rw [N_sq,N_sq,N_sq,add_comm]
    exact parts S A i (fun e => w e ^ 2)
  have b₁ := mass_nn (S := touch S A i) (w := w) (b := b)
    (fun e _ => hw e) (fun e he => hb e (mem_filter.mp he).1)
  have b₂ := mass_nn (S := rest S A i) (w := w) (b := b)
    (fun e _ => hw e) (fun e he => hb e (mem_filter.mp he).1)
  have eq : mass (touch S A i) b w + mass (rest S A i) b w = mass S b w :=
    parts S A i (fun e => w e*b e)
  have p := mul_nonneg (Real.sqrt_nonneg (moment μ u)) b₁
  have y := mul_le_mul_of_nonneg_left (show mass (touch S A i) b w ≤ mass S b w by
    linarith only [eq,b₂]) (Real.sqrt_nonneg (moment μ u))
  have step := scalar_step hn e p y mode
  rw [fee_sum,fee_sum,← N_sq]
  rw [fee_sum,show mass (rest S A i) b w = mass S b w - mass (touch S A i) b w by
    linarith only [eq]] at cr
  rw [← N_sq] at der
  apply le_trans _ step
  apply mul_le_mul_of_nonneg_left _ hn.le
  unfold localCost
  linarith only [der,cr]

end
end BollobasScott.RankFour.Full.Mix
