module

public import ThreeWise.TheoremTwo

@[expose] public section

open Finset
noncomputable section
namespace ThreeWise
variable {n a : ℕ}

theorem S_pascal (n a : ℕ) : S (n+1) (a+1) = S n (a+1)+S n a := by
  induction a with
  | zero => rw [S_succ,S_succ]; simp [S]; omega
  | succ i ih =>
    rw [S_succ (n+1),ih,Nat.choose_succ_succ,S_succ n (i+1),S_succ n i]
    simp only [Nat.succ_eq_add_one]
    omega

theorem z_count (n a : ℕ) : z (n+1) (a+1)*S (n+1) (a+1) = S n a := by
  have he : moment (n+1) (a+1) 1 = ((n:ℝ)+1)*S n a := by
    unfold moment S
    rw [sum_range_succ' _ (a+1)]
    simp only [pow_one,Nat.cast_zero,mul_zero,add_zero,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
  have hp := S_pos (n+1) (a+1)
  unfold z
  rw [he,Nat.cast_add,Nat.cast_one]
  field_simp

theorem z_avoid (n a : ℕ) : (1-z (n+1) a)*S (n+1) a = S n a := by
  obtain _|i := a
  · simp [S]
  rw [sub_mul,one_mul,z_count,S_pascal,Nat.cast_add,add_sub_cancel_right]

theorem z_mix (hn : 0 < n) (a : ℕ) :
    z (n+1) (a+1)*(1+z n (a+1)-z n a) = z n (a+1) := by
  apply mul_right_cancel₀ (S_pos n (a+1)).ne'
  have hh : (1+z n (a+1)-z n a)*S n (a+1) = S (n+1) (a+1) * (1-z n a) := by
    rw [S_pascal,Nat.cast_add]
    linarith only [z_identity hn a]
  rw [mul_assoc,hh,← mul_assoc,z_count,z_identity hn]
  ring

private theorem top_half (hn : 3*a ≤ n+1) : S n a ≤ 2*n.choose a := by
  induction a with
  | zero => simp [S]
  | succ i ih =>
    have hh := Nat.choose_succ_right_eq n i
    have ht : 2*n.choose i ≤ n.choose (i+1) := by
      apply le_of_mul_le_mul_right _ (Nat.succ_pos i)
      rw [hh,mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [S_succ]
    have := ih (by omega)
    omega

theorem z_delta (hn : 3*a+2 ≤ n) :
    1/2 ≤ (z n (a+1)-z n a)*n ∧ (z n (a+1)-z n a)*n ≤ 1 := by
  have hn' : 0 < n := by omega
  have nn : (0:ℝ) < n := by exact_mod_cast hn'
  have h := z_bound hn' a
  constructor
  · have id (i : ℕ) : z n i * (n*S n i:ℝ) = moment n i 1 :=
      div_mul_cancel₀ _ (mul_pos nn (S_pos n i)).ne'
    have he : moment n (a+1) 1 = moment n a 1 + n.choose (a+1)*((a:ℝ)+1) := by
      unfold moment
      rw [sum_range_succ,Nat.cast_add,Nat.cast_one,pow_one]
    have ht : (S n (a+1):ℝ) ≤ 2*n.choose (a+1) := by
      exact_mod_cast top_half (show 3*(a+1) ≤ n+1 by omega)
    have hs : (S n (a+1):ℝ) = S n a + (n.choose (a+1):ℝ) := by rw [S_succ,Nat.cast_add]
    apply le_of_mul_le_mul_right _ (S_pos n (a+1))
    linarith only [id a,id (a+1),he,ht,congrArg (fun x : ℝ => z n a*n*x) hs,
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (n.choose (a+1)))]
  by_cases ha : a = 0
  · subst a
    simpa using z_bound hn' 1
  have ha' : 0 < (a:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ ha'
  linarith only [h,mul_le_mul_of_nonneg_right (z_step hn' (show a < n by omega)) nn.le]

theorem z_half (h : 2*a ≤ n) (hn : 0 < n) : z n a ≤ 1/2 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by exact_mod_cast hn)
  linarith only [z_bound hn a,show 2*(a:ℝ) ≤ n by exact_mod_cast h]

private theorem mix_bounds (hn : 3*a+2 ≤ n) :
    z n a ≤ z (n+1) (a+1) ∧ z (n+1) (a+1) ≤ z n (a+1) := by
  have hn' : 0 < n := by omega
  have hh := z_mix hn' a
  have h := (z_mono hn' (show a ≤ a+1 by omega))
  have := z_half (show 2*(a+1) ≤ n+1 by omega) (by omega)
  constructor
  · linarith only [hh,mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1-z (n+1) (a+1) by linarith)]
  linarith only [hh,mul_nonneg (sub_nonneg.mpr h) (z_nonneg (n+1) (a+1))]


private theorem compare_second {A B E F : ℝ} (hA : 0 ≤ A) (hB : B ≤ 1/2)
    (hle : B ≤ A) (he : E*(1+A-B) = A) (hf : B-F ≤ 2*B*(A-B)) :
    E*(1-E)*(1-F) ≤ A*(1-B)^2 := by
  have h : 1-F ≤ (1-B)*(1+A-B)^2 := by
    linarith only [hf,mul_nonneg (show 0 ≤ 1-2*B by linarith) (sub_nonneg.mpr hle),
      mul_nonneg (show 0 ≤ 1-B by linarith) (sq_nonneg (A-B))]
  have he' : (1-E)*(1+A-B) = 1-B := by linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (show 0 < 1+A-B by linarith))
  rw [show E*(1-E)*(1-F)*(1+A-B)^2 =
    (E*(1+A-B))*((1-E)*(1+A-B))*(1-F) by ring,he,he']
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hA (by linarith))).trans_eq (by ring)

theorem successive (hn : 3*a+2 ≤ n) :
    let A := z n (a+1)
    let B := z n a
    let E := z (n+1) (a+1)
    let F := z (n+1) a
    let T := z (n+2) (a+1)
    T*(1-T)^2 ≤ E*(1-E)*(1-F) ∧ E*(1-E)*(1-F) ≤ A*(1-B)^2 := by
  intro A B E F T
  have hn' : 0 < n := by omega
  obtain ⟨hl,hu⟩ : F ≤ T ∧ T ≤ E := mix_bounds (by omega)
  have ht : E ≤ 1/2 := z_half (by omega) (by omega)
  have he : 0 ≤ E := z_nonneg _ _
  have hh : E*(1+A-B) = A := z_mix hn' a
  constructor
  · have le : T*(1-T) ≤ E*(1-E) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1-E-T by linarith)]
    rw [sq,← mul_assoc]
    exact mul_le_mul le (by linarith) (by linarith) (mul_nonneg he (by linarith))
  refine compare_second (z_nonneg _ _) (z_half (by omega) hn') (z_mono hn' (by omega)) hh ?_
  obtain _|i := a
  · simp [B,F]
  have h1 : (A-B)*n ≥ 1/2 := (z_delta hn).1
  have h2 := (z_delta (show 3*i+2 ≤ n by omega)).2
  have h3 : B-z n i ≤ 2*(A-B) := by
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by exact_mod_cast hn')
    change (B-z n i)*n ≤ 1 at h2
    linarith only [h1,h2]
  have h4 : F*(1+B-z n i) = B := z_mix hn' i
  have h5 : F ≤ B := (mix_bounds (show 3*i+2 ≤ n by omega)).2
  have h6 : 0 ≤ F := z_nonneg _ _
  have h7 : B ≤ A := z_mono hn' (by omega)
  linarith only [h4,mul_le_mul_of_nonneg_left h3 h6,
    mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr h7)]

end ThreeWise
