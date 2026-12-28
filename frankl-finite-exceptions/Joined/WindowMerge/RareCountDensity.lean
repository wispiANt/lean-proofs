module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Joined.WindowMerge.OrientationPowerBound

@[expose] public section

open scoped BigOperators

namespace WindowMerge

/-- A finite count mixture restricted to rare counts contributes its rare
probability to the integer moment scale, provided the density ratio has
a uniform moment on those counts. -/
theorem finite_rare_count_integer_power {Ω L : Type*} [Fintype Ω]
    (T : Finset L) (μ : Ω → ℝ) (w : L → ℝ) (R : L → Ω → ℝ)
    (q : ℕ) (hq : 0 < q) (D : ℝ) (hμ : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (hw : ∀ l ∈ T, 0 ≤ w l) (hR : ∀ l ∈ T, ∀ x, 0 ≤ R l x)
    (hD : ∀ l ∈ T, (∑ x, μ x*(R l x)^q) ≤ D) :
    (∑ x, μ x*|∑ l ∈ T, w l*(R l x-1)|^q) ≤ (∑ l ∈ T, w l)^q*(D+1) := by
  classical
  let m := ∑ l ∈ T, w l
  have hm₀ : 0 ≤ m := Finset.sum_nonneg hw
  have hpow (l : L) (hl : l ∈ T) (x : Ω) : |R l x-1|^q ≤ (R l x)^q+1 := by
    rcases le_total 1 (R l x) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) q).trans (le_add_of_nonneg_right zero_le_one)
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have h₁ : -(R l x-1) ≤ 1 := by linarith [hR l hl x]
      simpa only [one_pow] using (pow_le_pow_left₀ (by linarith) h₁ q).trans
        (le_add_of_nonneg_left (pow_nonneg (hR l hl x) q))
  have hE (l : L) (hl : l ∈ T) : (∑ x, μ x*|R l x-1|^q) ≤ D+1 := by
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpow l hl x) (hμ x)).trans ?_
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hm]
    exact add_le_add (hD l hl) le_rfl
  change (∑ x, μ x*|∑ l ∈ T, w l*(R l x-1)|^q) ≤ m^q*(D+1)
  rcases hm₀.eq_or_lt with he | hmpos
  · have hzero (l : L) (hl : l ∈ T) : w l = 0 := by
      have h := Finset.single_le_sum (f := w) hw hl
      exact le_antisymm (h.trans he.ge) (hw l hl)
    have hs (x : Ω) : (∑ l ∈ T, w l*(R l x-1)) = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [hzero l hl, zero_mul]
    have hmz : m = 0 := he.symm
    simp [hs, hmz, zero_pow hq.ne']
  · have hj (x : Ω) :
        |∑ l ∈ T, w l*(R l x-1)|^q ≤ m^q*∑ l ∈ T, (w l/m)*|R l x-1|^q := by
      have htri := Finset.abs_sum_le_sum_abs (f := fun l => w l*(R l x-1)) T
      simp only [abs_mul] at htri
      have hs : (∑ l ∈ T, |w l| *|R l x-1|) =
          m*∑ l ∈ T, (w l/m)*|R l x-1| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        rw [abs_of_nonneg (hw l hl), ← mul_assoc, mul_div_cancel₀ _ hmpos.ne']
      rw [hs] at htri
      have hJ := (convexOn_pow q).map_sum_le (t := T)
        (w := fun l => w l/m) (p := fun l => |R l x-1|)
        (fun l hl => div_nonneg (hw l hl) hmpos.le)
        (by rw [← Finset.sum_div]; exact div_self hmpos.ne')
        (fun l _ => Set.mem_Ici.mpr (abs_nonneg (R l x-1)))
      refine (pow_le_pow_left₀ (abs_nonneg _) htri q).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hJ (pow_nonneg hmpos.le _)
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hj x) (hμ x)).trans ?_
    have hswap :
        (∑ x, μ x*(m^q*∑ l ∈ T, (w l/m)*|R l x-1|^q)) =
          m^q*∑ l ∈ T, (w l/m)*∑ x, μ x*|R l x-1|^q := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hswap]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hmpos.le _)
    calc
      _ ≤ ∑ l ∈ T, (w l/m)*(D+1) :=
        Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hE l hl) (div_nonneg (hw l hl) hmpos.le)
      _ = D+1 := by rw [← Finset.sum_mul, ← Finset.sum_div]; change m/m*(D+1) = _; rw [div_self hmpos.ne', one_mul]


variable {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

set_option maxHeartbeats 800000 in
/-- For the actual reset-count experiment the contribution of any set of
counts to the density-ratio error has its reset probability as a factor
on the (L^q) scale. -/
theorem reset_pool_rare_density_error {M : ℕ} (hM : 0 < M)
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (l c s a d σ : ℝ) (q : ℕ) (hq : 0 < q) (hl : 0 ≤ l)
    (hK : ⌊l+l⌋₊ ≤ K)
    (T : Finset (Fin (⌊l+l⌋₊+1)))
    (hd : 0 < d) (hk : K+Fintype.card I ≤ M)
    (ha : ((K+Fintype.card I : ℕ) : ℝ) = a*d)
    (hcenter : ∑ i, v i = 0) (hnorm : d*(∑ i, (v i)^2) = (M:ℝ)-1)
    (hclip : ∀ i j, |c*(v i-v j)| ≤ 1)
    (hv : ∀ i, 2*(2^(2*q)-1)*c^2*(v i)^2 ≤ 1)
    (hθ : ∀ i, |(2*(q:ℝ)*s/σ)*v i| ≤ 1) :
    let P := PoolPositions K I O ≃ Fin M
    let w : ℝ := 1/Fintype.card P
    let f (n : Fin (⌊l+l⌋₊+1)) (p : P) :=
      ∏ j ∈ Finset.range n.val, (1+c*poolSlot v j p)
    let mass (U : Finset (Fin M)) := ∑ p : P, if referencePool p = U then w else 0
    let num (n : Fin (⌊l+l⌋₊+1)) (U : Finset (Fin M)) :=
      ∑ p : P, if referencePool p = U then w*f n p else 0
    let B (U : Finset (Fin M)) := Real.exp (-(s*(∑ i ∈ U, v i)+s^2/2)/σ)
    let D := (Real.exp (16*(2^(2*q)-1)*l*c^2*((∑ i, (v i)^2)/M))+
      Real.exp ((q:ℝ)*s^2/σ+a*(2*(q:ℝ)*s/σ)^2))/2
    (∑ U, mass U*|∑ n ∈ T, resetCountMass l n*(num n U/mass U/B U-1)|^q) ≤
      (∑ n ∈ T, resetCountMass l n)^q*(D+1) := by
  classical
  intro P w f mass num B D
  let C : ℝ := 2^(2*q)-1
  have hC : 0 ≤ C := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  let F := Fin (⌊l+l⌋₊+1)
  let S (n : F) := slotSet K (Finset.range n.val)
  have hslots (n : F) : Finset.range n.val ⊆ Finset.range K :=
    Finset.range_subset_range.mpr ((Nat.le_of_lt_succ n.isLt).trans hK)
  have hf (n : F) (p : P) : f n p =
      ∏ j ∈ S n, (1+c*(v (p (leftPosition j))-v (p (rightPosition j)))) := by
    change (∏ j ∈ Finset.range n.val, (1+c*poolSlot v j p)) = _
    rw [← slotSet_map (hslots n), Finset.prod_map]
    apply Finset.prod_congr rfl
    intro j _
    simp [poolSlot, leftPosition, rightPosition, j.isLt]
  have hmass (U : Finset (Fin M)) : 0 ≤ mass U := by
    apply Finset.sum_nonneg
    intro p _
    split <;> positivity
  have hm : ∑ U, mass U = 1 := by
    have : Nonempty P := inferInstanceAs (Nonempty (PoolPositions K I O ≃ Fin M))
    have hc : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mass, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [w]
    field_simp
  have hnum (n : F) (U : Finset (Fin M)) : 0 ≤ num n U := by
    refine Finset.sum_nonneg fun p _ => ?_
    have hf₀ : 0 ≤ f n p := by
      rw [hf]
      apply Finset.prod_nonneg
      intro j _
      linarith [(abs_le.mp (hclip (p (leftPosition j)) (p (rightPosition j)))).1]
    split
    · exact mul_nonneg (by positivity) hf₀
    · exact le_rfl
  have hMoment (n : F) :
      (∑ U, mass U*(num n U/mass U/B U)^q) ≤ D := by
    have he : (∑ U, mass U*(num n U/mass U/B U)^q) ≤
        (Real.exp (8*C*(S n).card*c^2*((∑ i, (v i)^2)/M))+
          Real.exp ((q:ℝ)*s^2/σ+a*(2*(q:ℝ)*s/σ)^2))/2 := by
      have hs := fixed_pool_density_gaussian_ratio_power (K := K) (I := I) (O := O)
        hM v c s a d σ q (S n) hd hk ha hcenter hnorm hclip hv hθ
      dsimp only at hs
      simp_rw [← hf n] at hs
      exact hs
    have hExp : Real.exp (8*C*(S n).card*c^2*((∑ i, (v i)^2)/M)) ≤
        Real.exp (16*C*l*c^2*((∑ i, (v i)^2)/M)) := by
      apply Real.exp_le_exp.mpr
      have hc : (S n).card = n.val := by
        rw [← Finset.card_map (f := ⟨Fin.val, Fin.val_injective⟩), slotSet_map (hslots n), Finset.card_range]
      have hn : (n.val : ℝ) ≤ 2*l := by
        simpa [two_mul] using (Nat.le_floor_iff (show 0 ≤ l+l by positivity)).1 (Nat.le_of_lt_succ n.isLt)
      rw [hc]
      have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ (8:ℝ)*C by positivity)
      calc
        _ ≤ (8*C*(2*l))*c^2*((∑ i, (v i)^2)/M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (by positivity)
        _ = _ := by ring
    exact he.trans (div_le_div_of_nonneg_right (add_le_add hExp le_rfl) (by norm_num))
  exact finite_rare_count_integer_power T mass (resetCountMass l) (fun n U => num n U/mass U/B U)
    q hq D hmass hm (fun n _ => reset_count_mass_nonneg l hl n)
    (fun n _ U => div_nonneg (div_nonneg (hnum n U) (hmass U)) (Real.exp_nonneg _))
    (fun n _ => hMoment n)

end WindowMerge
