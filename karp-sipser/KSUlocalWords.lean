module
public import KSLocalMoment
public import KSRectWords

@[expose] public section
/-! Exponential generating function bound for words with at least two copies
of each letter. The profile consists of the multiplicities minus two. -/
namespace ULocal
open Finset Fintype
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def freq (w : B → A) (a : A) : ℕ := Fintype.card {b // w b = a}

omit [DecidableEq B] in
theorem freq_sum (w : B → A) : ∑ a, freq w a = Fintype.card B := by
  simpa only [Fintype.card_sigma,freq] using Fintype.card_congr (Equiv.sigmaFiberEquiv w)

/-- The ordering of the positions of each letter can be recorded in
addition to the word without exceeding the number of permutations. -/
theorem profile_count (T : Finset (B → A)) (d : A → ℕ)
    (h : ∀ w ∈ T, ∀ a, freq w a = d a) :
    T.card * (∏ a, (d a).factorial) ≤ (Fintype.card B).factorial := by
  classical
  by_cases ht : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ht]
  let e (w : ↥T) (a : A) : Fin (d a) ≃ {b // w.val b = a} :=
    (Fintype.equivFinOfCardEq (h _ w.property a)).symm
  let P := (a : A) → Equiv.Perm (Fin (d a))
  let I := (a : A) × Fin (d a)
  let f (x : ↥T × P) : I ≃ B :=
    (Equiv.sigmaCongrRight (fun a => (x.2 a).trans (e x.1 a))).trans
      (Equiv.sigmaFiberEquiv x.1.val)
  have spec (x : ↥T × P) (i : I) : x.1.val (f x i) = i.1 :=
    (e x.1 i.1 (x.2 i.1 i.2)).property
  have inj : Function.Injective f := by
    rintro ⟨w,u⟩ ⟨v,y⟩ he
    have hw : w = v := by
      apply Subtype.ext
      funext b
      obtain ⟨i,rfl⟩ := (f (w,u)).surjective b
      exact (spec (w,u) i).trans (by rw [he]; exact (spec (v,y) i).symm)
    subst v
    have hu : u = y := by
      funext a
      apply Equiv.ext
      intro i
      exact (e w a).injective (Subtype.ext (DFunLike.congr_fun he (⟨a,i⟩ : I)))
    rw [hu]
  obtain ⟨w,hw⟩ := ht
  let z := f (⟨w,hw⟩,fun _ => Equiv.refl _)
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_equiv z, Fintype.card_congr z,Fintype.card_prod,Fintype.card_coe] at bound
  simpa only [P,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin] using bound

def profile (w : B → A) (a : A) : Fin (Fintype.card B+1) :=
  ⟨freq w a - 2, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Fintype.card_subtype_le _))⟩

theorem truncated_exp {z : ℝ} (hz : 0 ≤ z) (l : ℕ) :
    ∑ i : Fin l, z^(2+i.val) / (2+i.val).factorial ≤ Real.exp z - 1 - z := by
  have h := Real.sum_le_exp_of_nonneg hz (2+l)
  rw [sum_range_add, sum_range_succ, sum_range_one] at h
  simp only [pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one] at h
  rw [← Fin.sum_univ_eq_sum_range (fun i => z^(2+i)/(2+i).factorial) l] at h
  linarith

theorem words_bound {z : ℝ} (hz : 0 ≤ z) (W : Finset (B → A))
    (h : ∀ w ∈ W, ∀ a, 2 ≤ freq w a) :
    (W.card : ℝ) * z^(Fintype.card B) ≤
      (Fintype.card B).factorial * (Real.exp z - 1 - z)^(Fintype.card A) := by
  let q := Fintype.card B
  let cost (i : Fin (q+1)) : ℝ := z^(2+i.val)/(2+i.val).factorial
  have pos (i : Fin (q+1)) : 0 ≤ cost i := by unfold cost; positivity
  have bound : (∑ i, cost i)^(Fintype.card A) ≤ (Real.exp z - 1 - z)^(Fintype.card A) :=
    pow_le_pow_left₀ (sum_nonneg (fun i _ => pos i)) (truncated_exp hz (q+1)) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
  have factor : (∑ i, cost i)^(Fintype.card A) =
      ∑ x : A → Fin (q+1), ∏ a, cost (x a) := by
    simpa only [prod_const,card_univ] using
      Fintype.prod_sum (κ := fun _ : A => Fin (q+1)) (fun _ i => cost i)
  rw [factor,mul_sum,← nsmul_eq_mul,← sum_const,← Finset.sum_fiberwise W profile]
  apply sum_le_sum
  intro x _
  let d (a : A) := 2+(x a).val
  let T := W.filter fun w => profile w = x
  have spec : ∀ w ∈ T, ∀ a, freq w a = d a := by
    intro w hw a
    obtain ⟨mem,eq⟩ := mem_filter.mp hw
    unfold d
    rw [← eq]
    exact (Nat.add_sub_of_le (h w mem a)).symm
  rw [sum_const,nsmul_eq_mul]
  by_cases ht : T.Nonempty
  swap
  · rw [show (W.filter fun w => profile w = x) = ∅ from not_nonempty_iff_eq_empty.mp ht]
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => pos _)
  obtain ⟨w,hw⟩ := ht
  have tot : ∑ a, d a = q := by simp_rw [← spec w hw]; exact freq_sum _
  change (T.card : ℝ)*z^q ≤ q.factorial * ∏ a, z^(d a) / (d a).factorial
  rw [prod_div_distrib,prod_pow_eq_pow_sum,tot,← mul_div_assoc,le_div_iff₀]
  · have hb : (T.card : ℝ) * (∏ a, ((d a).factorial : ℝ)) ≤ q.factorial := by
      exact_mod_cast profile_count T d spec
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  exact prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

end
end ULocal
