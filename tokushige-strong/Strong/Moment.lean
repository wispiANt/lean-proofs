module

public import Strong.Pilot

@[expose] public section

open EF Finset
noncomputable section
namespace Tokushige
variable {n t : ℕ} {p : ℝ}

def Z (p : ℝ) (X : PointSet n) := (X.card : ℝ) - n*p

theorem scale (p c : ℝ) (f : PointSet n → ℝ) :
    avg p univ (fun X => c * f X) = c * avg p univ f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun X _ => by ring

theorem centered (p : ℝ) (f : PointSet (n+1) → ℝ) :
    avg p univ (fun X => Z p X * f X) =
      p*(1-p)*∑ x : Fin (n+1), (avg p univ (fun X => f (insert x (lift x X))) -
        avg p univ (fun X => f (lift x X))) := by
  let b := fun (x : Fin (n+1)) (X : PointSet (n+1)) => (if x ∈ X then 1 else 0 : ℝ) - p
  have e (X : PointSet (n+1)) : Z p X = ∑ x, b x X := by
    simp [Z,b,sum_sub_distrib]
  have h (x : Fin (n+1)) :
      avg p univ (fun X => b x X * f X) = p*(1-p)*
        (avg p univ (fun X => f (insert x (lift x X))) - avg p univ (fun X => f (lift x X))) := by
    rw [bit x]
    simp only [b,out_lift,if_false,mem_insert_self,if_true]
    rw [scale,scale]
    ring
  rw [mul_sum]
  simp_rw [← h]
  unfold avg
  rw [sum_comm (s := (univ : Finset (Fin (n+1))))]
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  rw [e,sum_mul,mul_sum]

theorem variance (p : ℝ) :
    avg p univ (fun X : PointSet (n+1) => Z p X * Z p X) = p*(1-p)*(n+1) := by
  rw [centered p (Z p)]
  have e (x : Fin (n+1)) :
      avg p univ (fun X => Z p (insert x (lift x X))) -
      avg p univ (fun X => Z p (lift x X)) = 1 := by
    rw [← avg_sub,← avg_one p (univ : PointSet n)]
    congr 1
    funext X
    simp [Z,card_insert_of_notMem]
  simp [e]

theorem covariance (p : ℝ) (A : Family (n+1)) :
    avg p univ (fun X => Z p X * ind A X) = p*(1-p)*∑ x, diffMass p x A := by
  rw [centered p (ind A)]
  simp only [diffMass,mass,avg,ind,in_hi,in_lo]

theorem row_bound (hp : 0 < p) (hu : p ≤ 1/2) (s : ℝ) (A : Family (n+1)) :
    2*s*(p*(1-p)*(∑ x, diffMass p x A)) ≤ 1 + s^2*(p*(1-p)*(n+1)) := by
  rw [← covariance,← variance (n := n) p,← scale,← scale]
  conv_rhs => lhs; rw [← avg_one p (univ : PointSet (n+1))]
  unfold avg
  rw [← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_add]
  have : 0 ≤ 1-p := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [ind]
  split
  · nlinarith [sq_nonneg (s*Z p X - 1)]
  · nlinarith [sq_nonneg (s*Z p X)]

def cutoff (p : ℝ) (t : ℕ) := ((p^t)^3/2)*(p^(t+3)/4)/3

theorem small_exists (hp : 0 < p) (hu : p ≤ 1/2)
    {F : Fin 3 → Family (n+1)} (up : ∀ i, Up (F i))
    (big : (p^t)^3/2 < ∏ i, μ p (F i))
    (large : 1 / (cutoff p t ^ 2 * (p*(1-p))) < (n:ℝ)+1) :
    ∃ x, Small p t x F := by
  let s := cutoff p t
  have hs : 0 < s := by unfold s cutoff; positivity
  have hq : 0 < 1-p := by linarith
  by_contra no
  have each (x : Fin (n+1)) : 3*s ≤ ∑ i, diffMass p x (F i) := by
    have h : ¬ Small p t x F := fun h => no ⟨x,h⟩
    unfold Small at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    have e := mul_le_mul_of_nonneg_right (big.le.trans (row_pos hp hu F i))
      (show 0 ≤ p^(t+3)/4 by positivity)
    apply le_trans _ (single_le_sum (f := fun j => diffMass p x (F j))
      (fun j _ => sub_nonneg.mpr (mono_mass hp hu (nested x (up j)))) (mem_univ i))
    unfold s cutoff
    linarith only [e,hi]
  have low := sum_le_sum (s := univ) fun x _ => each x
  rw [sum_comm] at low -- swap the two finite sums
  have high := sum_le_sum (s := univ) fun i _ => row_bound hp hu s (F i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat,← mul_sum] at low high
  have l : 1 < ((n:ℝ)+1)*(s^2*(p*(1-p))) :=
    (div_lt_iff₀ (by positivity : 0 < s^2*(p*(1-p)))).mp large
  have u := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*s*(p*(1-p)) by positivity)
  linarith only [u,high,l]
end Tokushige
