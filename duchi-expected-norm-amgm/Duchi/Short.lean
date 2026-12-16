module

public import Duchi.Operators
public import Duchi.Counts

@[expose] public section

noncomputable section
namespace Duchi
open Equiv Finset
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma threePoint {A B C : Op E} (ha : PSD A) (hb : PSD B) (hc : PSD C) :
    2*‖A*B*C‖ ≤ ‖A*A*B‖ + ‖C*C*B‖ ∧
    2*‖A*B*C‖ ≤ ‖A*B*A‖ + ‖C*B*C‖ ∧
    3*‖A*B*C‖ ≤ ‖A*A*A‖ + ‖B*B*B‖ + ‖C*C*C‖ := by
  refine ⟨?_,?_,?_⟩
  · rcases (norm_nonneg (A*B*C)).eq_or_lt with h|h
    · rw [← h, mul_zero]; positivity
    obtain ⟨x,y,hx,hy,u,v⟩ := singular _ h
    simp only [star_mul, ha.sym,hb.sym,hc.sym] at v
    change A (B (C y)) = _ at u
    change C (B (A x)) = _ at v
    have gp : 0 < ‖A x‖ := by
      apply norm_pos_iff.mpr
      intro z
      rw [z, map_zero, map_zero] at v
      have e := (smul_eq_zero.mp v.symm).resolve_left h.ne'
      subst y
      simp at hy
    have hp : 0 < ‖C y‖ := by
      apply norm_pos_iff.mpr
      intro z
      rw [z, map_zero, map_zero] at u
      have e := (smul_eq_zero.mp u.symm).resolve_left h.ne'
      subst x
      simp at hx
    apply back gp hp (norm_nonneg _) (norm_nonneg _) _ _ h
    · have w := (A*A*B).le_opNorm (C y)
      change ‖A (A (B (C y)))‖ ≤ _ at w
      rwa [u,map_smul,norm_smul,Real.norm_of_nonneg h.le] at w
    · have w := (C*C*B).le_opNorm (A x)
      change ‖C (C (B (A x)))‖ ≤ _ at w
      rwa [v,map_smul,norm_smul,Real.norm_of_nonneg h.le] at w
  · rcases (norm_nonneg (A*B*C)).eq_or_lt with h|h
    · rw [← h, mul_zero]; positivity
    obtain ⟨x,y,hx,hy,u,_⟩ := singular _ h
    have test (T : Op E) (t : PSD T) (z : E) (hz : ‖z‖ = 1) :
        ⟪B (T z),T z⟫ ≤ ‖T*B*T‖ := by
      rw [← move t.sym]
      exact (real_inner_le_norm _ _).trans (by rw [hz,mul_one]; exact unit_bound (T*B*T) hz)
    have p := hb.pos (A x-C y)
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      move hb.sym (A x) (C y), real_inner_comm (B (C y)) (A x), ← move ha.sym (B (C y)) x] at p
    change A (B (C y)) = _ at u
    rw [u,real_inner_smul_left, real_inner_self_eq_norm_sq,hx] at p
    linarith [test A ha x hx, test C hc y hy]
  · rw [cube ha.sym,cube hb.sym,cube hc.sym]
    have w := (norm_mul_le (A*B) C).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le A B) (norm_nonneg _))
    linarith only [w, mul_nonneg (show 0 ≤ ‖A‖+‖B‖+‖C‖ by positivity)
      (show 0 ≤ (‖A‖-‖B‖)^2+(‖B‖-‖C‖)^2+(‖C‖-‖A‖)^2 by positivity)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Op E) (a b c : ι)
lemma reshuffle (f : List ι → ℝ) (p : Perm ι) (l : List ι) :
    shuffle (l.map p) f = shuffle l f := by
  unfold shuffle
  simp only [List.map_map]
  exact Equiv.sum_comp (Equiv.mulRight p) (fun σ : Perm ι => f (l.map σ))

omit [FiniteDimensional ℝ E] in
theorem one_draw : comparison [a] (score A) := by
  unfold comparison
  simp only [List.length_cons, List.length_nil, Nat.zero_add, pow_one, count1 (score A) a, le_refl]

theorem two_draws (P : ∀ i, PSD (A i)) (hab : a ≠ b) :
    comparison [a,b] (score A) := by
  have h := sum_le_sum (s := univ) (fun (σ : Perm ι) _ =>
    show 2*score A ([a,b].map σ) ≤ score A ([a,a].map σ) + score A ([b,b].map σ) by
      have e (i : ι) : ‖A i*A i‖ = ‖A i‖*‖A i‖ := by
        simpa only [(P i).sym] using CStarRing.norm_star_mul_self (x := A i)
      simp only [score,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,e]
      nlinarith [norm_mul_le (A (σ a)) (A (σ b)),sq_nonneg (‖A (σ a)‖-‖A (σ b)‖)])
  rw [← mul_sum,sum_add_distrib] at h
  change 2*shuffle [a,b] _ ≤ shuffle [a,a] _ + shuffle [b,b] _ at h
  have r := reshuffle (score A) (swap a b) [a,a]
  simp only [List.map_cons,List.map_nil, swap_apply_left] at r
  rw [r] at h
  unfold comparison
  rw [show [a,b].length = 2 from rfl, count2 _ a b hab]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]


theorem three_draws (P : ∀ i, PSD (A i)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    comparison [a,b,c] (score A) := by
  have point (σ : Perm ι) :=
    threePoint (P (σ a)) (P (σ b)) (P (σ c))
  have s := sum_le_sum (s := univ) (fun σ _ => (point σ).1)
  have t := sum_le_sum (s := univ) (fun σ _ => (point σ).2.1)
  have u := sum_le_sum (s := univ) (fun σ _ => (point σ).2.2)
  simp only [sum_add_distrib, ← mul_sum] at s t u
  have r (i j k : ι) : shuffle [i,j,k] (score A) =
      ∑ σ : Perm ι, ‖A (σ i)*A (σ j)*A (σ k)‖ := by simp [shuffle, score, mul_assoc]
  simp only [← r] at s t u
  have z := reshuffle (score A) (swap a b) [a,a,a]
  have y := reshuffle (score A) (swap a c) [a,a,a]
  have w := reshuffle (score A) (swap a c) [a,b,a]
  have x := reshuffle (score A) (swap a c * swap a b) [a,b,b]
  simp only [List.map_cons,List.map_nil,Perm.mul_apply,swap_apply_left,swap_apply_right,
    swap_apply_of_ne_of_ne hab.symm hbc] at z y w x
  have v : shuffle [c,c,b] (score A) = shuffle [b,c,c] (score A) := by
    rw [r,r]
    apply sum_congr rfl
    intro σ _
    simpa only [star_mul,(P _).sym,← mul_assoc] using revNorm (A (σ b)*A (σ c)*A (σ c))
  rw [v,x] at s
  rw [w] at t
  rw [z,y] at u
  have j : 3*shuffle [a,b,c] (score A) ≤ shuffle [a,a,b] (score A) +
      shuffle [a,b,a] (score A) + shuffle [a,b,b] (score A) := by linarith
  have n : (1:ℝ) ≤ Fintype.card ι := by
    have : Nonempty ι := ⟨a⟩
    exact_mod_cast Fintype.card_pos (α := ι)
  unfold comparison
  rw [show [a,b,c].length = 3 from rfl, count3 _ a b c hab hac hbc]
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)),
    mul_le_mul_of_nonneg_left j (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (sub_nonneg.mpr n))]
end Duchi
