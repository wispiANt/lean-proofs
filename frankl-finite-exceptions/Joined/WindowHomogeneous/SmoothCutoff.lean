module

public import Joined.WindowHomogeneous.Cutoff

@[expose] public section

/-! `ET_g = -M/2+o(τ)` for a smooth step `g`: the value `-β/2` of 16.2. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory
open scoped BigOperators

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R : ℝ}

/-- The mass left at the ends of the window. -/
noncomputable def endErr (R : ℝ) : ℝ := Real.exp (-R^2/144+R/36)

theorem end_above (h : RowScores d m N v τ) (hw : RowWindow d N τ R) (hR : 72 ≤ R) {A : ℝ}
    (hA : 0 ≤ A) {f : ℝ → ℝ} (hf : ∀ u, |f u| ≤ A*(if -1 ≤ u then |u|+1 else 0)) :
    |rowMean d m v (rowRate d) R (fun U => f (∑ i ∈ U, v i))| ≤ 2*A*endErr R := by
  have hR₀ : 0 ≤ R := by linarith
  obtain ⟨h₁,h₂,h₃,-⟩ := hw.use h.pos.le (s := R) (by rw [abs_of_nonneg hR₀])
  have hs := hw.size
  have key (θ : ℝ) (hθ : 1 ≤ θ) (u : ℝ) : |f u| ≤ A*Real.exp (2*θ)*Real.exp (θ*u) := by
    refine (hf u).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [← Real.exp_add]
    split_ifs with hu
    · have := Real.add_one_le_exp (2*θ+θ*u)
      refine le_trans ?_ this
      have : |u| ≤ u+2 := abs_le.mpr ⟨by linarith,by linarith⟩
      nlinarith
    · positivity
  have hθ : (1:ℝ) ≤ R/72 := by linarith
  have c₁ : 16*(|R/72| *τ) ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    rw [abs_of_nonneg hR₀] at h₁
    nlinarith [mul_nonneg hR₀ h.pos.le]
  have c₂ : 60*|R/72*R| ≤ d := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have hv := fun (g : Finset (Fin N) → ℝ) (hg : ∀ U, g U ≤ A*Real.exp (2*(R/72))*
      Real.exp (R/72*∑ i ∈ U, v i)) =>
    rowMean_le_exp (m := m) h h₁ h₂ c₁ c₂ (by positivity) hg
  have he : 2*(A*Real.exp (2*(R/72)))*Real.exp (36*(R/72)^2-R/72*R) = 2*A*endErr R := by
    unfold endErr
    have : -R^2/144+R/36 = 2*(R/72)+(36*(R/72)^2-R/72*R) := by ring
    rw [this,Real.exp_add]; ring
  rw [he] at hv
  rw [abs_le]
  constructor
  · have := hv (fun U => -1*f (∑ i ∈ U, v i)) fun U => by
      have := key _ hθ (∑ i ∈ U, v i); linarith [(abs_le.mp this).1]
    rw [rowMean_mul v _ R rowRate_floor.le] at this
    linarith
  · exact hv _ fun U => (le_abs_self _).trans (key _ hθ _)

theorem end_below (h : RowScores d m N v τ) (hw : RowWindow d N τ R) (hR : 72 ≤ R) {A : ℝ}
    (hA : 0 ≤ A) {f : ℝ → ℝ} (hf : ∀ u, |f u| ≤ A*(if u ≤ 1 then |u|+1 else 0)) :
    |rowMean d m v (rowRate d) (-R) (fun U => f (∑ i ∈ U, v i))| ≤ 2*A*endErr R := by
  have hR₀ : 0 ≤ R := by linarith
  obtain ⟨h₁,h₂,h₃,-⟩ := hw.use h.pos.le (s := -R) (by rw [abs_neg,abs_of_nonneg hR₀])
  have hs := hw.size
  have key (θ : ℝ) (hθ : 1 ≤ θ) (u : ℝ) : |f u| ≤ A*Real.exp (2*θ)*Real.exp (-θ*u) := by
    refine (hf u).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [← Real.exp_add]
    split_ifs with hu
    · have := Real.add_one_le_exp (2*θ+-θ*u)
      refine le_trans ?_ this
      have : |u| ≤ 2-u := abs_le.mpr ⟨by linarith,by linarith⟩
      nlinarith
    · positivity
  have hθ : (1:ℝ) ≤ R/72 := by linarith
  have c₁ : 16*(|-(R/72)| *τ) ≤ 1 := by
    rw [abs_neg,abs_of_nonneg (by positivity)]
    rw [abs_neg,abs_of_nonneg hR₀] at h₁
    nlinarith [mul_nonneg hR₀ h.pos.le]
  have c₂ : 60*|-(R/72)*(-R)| ≤ d := by
    rw [neg_mul_neg,abs_of_nonneg (by positivity)]; nlinarith
  have hv := fun (g : Finset (Fin N) → ℝ) (hg : ∀ U, g U ≤ A*Real.exp (2*(R/72))*
      Real.exp (-(R/72)*∑ i ∈ U, v i)) =>
    rowMean_le_exp (m := m) h h₁ h₂ c₁ c₂ (by positivity) hg
  have he : 2*(A*Real.exp (2*(R/72)))*Real.exp (36*(-(R/72))^2-(-(R/72))*(-R)) =
      2*A*endErr R := by
    unfold endErr
    have : -R^2/144+R/36 = 2*(R/72)+(36*(-(R/72))^2-(-(R/72))*(-R)) := by ring
    rw [this,Real.exp_add]; ring
  rw [he] at hv
  rw [abs_le]
  constructor
  · have := hv (fun U => -1*f (∑ i ∈ U, v i)) fun U => by
      have := key _ hθ (∑ i ∈ U, v i); linarith [(abs_le.mp this).1]
    rw [rowMean_mul v _ (-R) rowRate_floor.le] at this
    linarith
  · exact hv _ fun U => (le_abs_self _).trans (key _ hθ _)

/-- At `s = 0` the row is uniform and its score is centred. -/
theorem rowMean_zero_score (h : RowScores d m N v τ) :
    rowMean d m v (rowRate d) 0 (fun U => ∑ i ∈ U, v i) = 0 := by
  have := h.nonempty
  rw [rowMean_repr v _ 0 rowRate_floor.le]
  refine sum_eq_zero fun n _ => ?_
  have h₁ : arrMean (fun p : RowPos d m ≃ Fin N =>
      pairWeight v (slotL d m) (slotR d m) (-0*d/rowRate d) n p*
        ∑ i ∈ referencePool p, v i) = 0 := by
    have h₂ (p : RowPos d m ≃ Fin N) : pairWeight v (slotL d m) (slotR d m)
        (-0*d/rowRate d) n p*∑ i ∈ referencePool p, v i =
        ∑ t ∈ rowSlots d m, v (p t) := by
      rw [score_eq]; unfold pairWeight rowScore; simp
    simp only [h₂]
    unfold arrMean
    rw [sum_comm,sum_div]
    refine sum_eq_zero fun t _ => ?_
    have := arrMean_label (Q := RowPos d m) v t
    rw [h.sum,zero_div] at this
    exact this
  rw [h₁,mul_zero]

theorem mass_bound (h : RowScores d m N v τ) (hw : RowWindow d N τ R) {g'' : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x, |g'' x| ≤ B) (hl : ∀ x, x ≤ -1 → g'' x = 0) (hr : ∀ x, 1 ≤ x → g'' x = 0) :
    |(∫ s in (0:ℝ)..R, rowMean d m v (rowRate d) s (fun U => g'' (∑ i ∈ U, v i)))+
      ∫ s in (-R)..0, rowMean d m v (rowRate d) s (fun U => g'' (∑ i ∈ U, v i))| ≤
      4*B*Real.exp 50 := by
  have hR := hw.one
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have pt (s : ℝ) (hs : |s| ≤ R) (χ : ℝ → ℝ) (hχ : ∀ u, |g'' u| ≤ B*χ u) {M : ℝ}
      (hM : rowMean d m v (rowRate d) s (fun U => χ (∑ i ∈ U, v i)) ≤ M) :
      |rowMean d m v (rowRate d) s (fun U => g'' (∑ i ∈ U, v i))| ≤ B*M := by
    obtain ⟨-,-,h₃,-⟩ := hw.use h.pos.le hs
    have mono := fun (f g : Finset (Fin N) → ℝ) (hfg : ∀ U, f U ≤ g U) =>
      rowMean_mono (m := m) h.bd rowRate_pos.le rowRate_floor.le h₃ hfg
    have h₄ := mul_le_mul_of_nonneg_left hM hB₀
    rw [abs_le]; constructor
    · have := mono (fun U => -1*(B*χ (∑ i ∈ U, v i))) (fun U => g'' (∑ i ∈ U, v i))
        fun U => by linarith [(abs_le.mp (hχ (∑ i ∈ U, v i))).1]
      rw [rowMean_mul v _ s rowRate_floor.le,rowMean_mul v _ s rowRate_floor.le] at this
      linarith
    · have := mono (fun U => g'' (∑ i ∈ U, v i)) (fun U => B*χ (∑ i ∈ U, v i))
        fun U => (le_abs_self _).trans (hχ _)
      rw [rowMean_mul v _ s rowRate_floor.le] at this
      linarith
  have χa (u : ℝ) : |g'' u| ≤ B*above 4 u := by
    unfold above; split_ifs with hu
    · rw [mul_one]; exact hB u
    · rw [hl u (by linarith)]; simp
  have χb (u : ℝ) : |g'' u| ≤ B*below 4 u := by
    unfold below; split_ifs with hu
    · rw [mul_one]; exact hB u
    · rw [hr u (by linarith)]; simp
  have hx {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ Real.exp (-x/2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hE := Real.exp_pos 50
  have c := rowMean_continuous (d := d) (m := m) v (fun U => g'' (∑ i ∈ U, v i))
  have i₁ : |∫ s in (0:ℝ)..R, rowMean d m v (rowRate d) s (fun U => g'' (∑ i ∈ U, v i))| ≤
      2*B*Real.exp 50 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    calc _ ≤ ∫ s in (0:ℝ)..R, B*Real.exp 50*Real.exp (-s/2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (c.abs.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
          refine (pt s (by rw [abs_of_nonneg hs.1]; exact hs.2) _ χa
            (above_mass h hw hs.1 hs.2)).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hx hs.1) (by positivity)
      _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul]
          nlinarith [integral_exp_half (R := R),mul_nonneg hB₀ hE.le]
  have i₂ : |∫ s in (-R)..0, rowMean d m v (rowRate d) s (fun U => g'' (∑ i ∈ U, v i))| ≤
      2*B*Real.exp 50 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    calc _ ≤ ∫ s in (-R)..0, B*Real.exp 50*Real.exp (-(-s)/2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (c.abs.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
          refine (pt s (by rw [abs_of_nonpos hs.2]; linarith [hs.1]) _ χb
            (below_mass h hw hs.2 hs.1)).trans ?_
          rw [← mul_assoc]
          have := hx (x := -s) (by linarith [hs.2])
          rw [neg_neg] at this
          exact mul_le_mul_of_nonneg_left (by simpa using this) (by positivity)
      _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul]
          have he := intervalIntegral.integral_comp_neg (a := -R) (b := 0)
            (fun s : ℝ => Real.exp (-s/2))
          rw [he,neg_zero,neg_neg]
          nlinarith [integral_exp_half (R := R),mul_nonneg hB₀ hE.le]
  exact (abs_add_le _ _).trans (by linarith)

/-- 16.2, first half: `ET_g = -κ₃/2+o(τ)` with `κ₃ = dΣv³/(N-1)`. -/
theorem smooth_cutoff (h : RowScores d m N v τ) (hw : RowWindow d N τ R) (hR : 72 ≤ R)
    {g G g' g'' : ℝ → ℝ} {B : ℝ} (hB : 1 ≤ B) (P : Profile g G g' g'' B) :
    |cutoffMean d m v R (fun U => g (∑ i ∈ U, v i))+
        d*(∑ x, (v x)^3)/(2*((N:ℝ)-1))| ≤ 40*B*(stepErr d N τ+endErr R) := by
  have := h.nonempty
  have hτ := h.pos
  have hR₀ : 0 ≤ R := by linarith
  have hfl := (rowRate_floor (d := d)).le
  obtain ⟨S₀,S₁⟩ := P.sub_one hB
  set κ := d*(∑ x, (v x)^3)/(2*((N:ℝ)-1)) with hκ
  let E := fun (s : ℝ) (f : ℝ → ℝ) => rowMean d m v (rowRate d) s (fun U => f (∑ i ∈ U, v i))
  have a₀ := increment_above h hw P.s₀ fun x hx =>
    ⟨(P.left x hx).1,(P.left x hx).2.1,(P.left x hx).2.2.1⟩
  have a₁ := increment_above h hw P.s₁ fun x hx =>
    ⟨(P.left x hx).2.1,(P.left x hx).2.2.1,(P.left x hx).2.2.2⟩
  have b₀ := increment_below h hw S₀ fun x hx => by
    obtain ⟨h₁,h₂,h₃,-⟩ := P.right x hx; simp [h₁,h₂,h₃]
  have b₁ := increment_below h hw S₁ fun x hx => by
    obtain ⟨-,h₂,h₃,h₄⟩ := P.right x hx; simp [h₂,h₃,h₄]
  have K := mass_bound h hw P.s₁.b₁ (fun x hx => (P.left x hx).2.2.2)
    fun x hx => (P.right x hx).2.2.2
  rw [← hκ] at a₀ a₁ b₀ b₁
  have hGm (x : ℝ) (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) : |G x| ≤ 2*B := by
    have h₁ := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := B)
      (fun z _ => (P.s₀.d₀ z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs]; exact P.s₀.b₀ z)
      (Set.mem_univ (-1)) (Set.mem_univ x)
    rw [(P.left (-1) le_rfl).1,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h₁
    refine h₁.trans ?_
    rw [abs_of_nonneg (by linarith)]; nlinarith
  have e₁ := end_above h hw hR (A := 2*B) (by linarith) (f := G) fun u => by
    split_ifs with hu
    · by_cases h₁ : u ≤ 1
      · refine (hGm u hu h₁).trans ?_
        nlinarith [abs_nonneg u]
      · rw [(P.right u (by linarith)).1]; nlinarith [abs_nonneg u]
    · rw [(P.left u (by linarith)).1]; simp
  have e₂ := end_above h hw hR (A := 2*B) (by linarith) (f := g) fun u => by
    split_ifs with hu
    · have := P.mem u
      rw [abs_of_nonneg this.1]; nlinarith [abs_nonneg u]
    · rw [(P.left u (by linarith)).2.1]; simp
  have e₃ := end_below h hw hR (A := 2*B) (by linarith) (f := fun u => G u-u) fun u => by
    split_ifs with hu
    · by_cases h₁ : -1 ≤ u
      · refine (abs_sub _ _).trans ?_
        have := hGm u h₁ hu
        nlinarith [abs_nonneg u]
      · rw [(P.left u (by linarith)).1,zero_sub,abs_neg]; nlinarith [abs_nonneg u]
    · rw [(P.right u (by linarith)).1]; simp
  have e₄ := end_below h hw hR (A := 2*B) (by linarith) (f := fun u => g u-1) fun u => by
    split_ifs with hu
    · have := P.mem u
      rw [abs_of_nonpos (by linarith)]; nlinarith [abs_nonneg u]
    · rw [(P.right u (by linarith)).2.1]; simp
  have z₀ : E 0 (fun u => G u-u) = E 0 G := by
    have := rowMean_sub (m := m) v (rowRate d) 0 hfl (fun U => G (∑ i ∈ U, v i))
      (fun U => ∑ i ∈ U, v i)
    rw [rowMean_zero_score h,sub_zero] at this
    exact this
  have z₁ (s : ℝ) : E s (fun u => g u-1) = E s g-1 := by
    have := rowMean_sub (m := m) v (rowRate d) s hfl (fun U => g (∑ i ∈ U, v i)) (fun _ => 1)
    rw [rowMean_const v _ s hfl] at this
    exact this
  have c (f : ℝ → ℝ) : Continuous fun s => E s f := rowMean_continuous v _
  have hT : cutoffMean d m v R (fun U => g (∑ i ∈ U, v i)) =
      (∫ s in (0:ℝ)..R, E s g)+∫ s in (-R)..0, E s (fun u => g u-1) := by
    unfold cutoffMean
    have h₁ : (∫ s in (-R)..0, E s (fun u => g u-1)) = (∫ s in (-R)..0, E s g)-R := by
      simp only [z₁]
      rw [intervalIntegral.integral_sub ((c g).intervalIntegrable _ _)
        (by simp)]
      simp
    rw [h₁,← intervalIntegral.integral_add_adjacent_intervals
      ((c g).intervalIntegrable (-R) 0) ((c g).intervalIntegrable 0 R)]
    ring
  rw [hT]
  have hκτ : |κ| ≤ τ := by
    have hN : (1:ℝ) < N := by
      have := h.card; have := h.large; exact_mod_cast (by omega : 1 < N)
    have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
    have h₁ : |∑ x, (v x)^3| ≤ τ*∑ x, (v x)^2 := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      rw [abs_pow]
      calc |v a|^3 = |v a| *|v a|^2 := by ring
        _ = |v a| *(v a)^2 := by rw [sq_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.bd a) (sq_nonneg _)
    rw [hκ,abs_div,abs_mul,abs_of_pos hd,abs_of_pos (by linarith : 0 < 2*((N:ℝ)-1)),
      div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h₁ hd.le
    have := h.norm
    nlinarith
  have hs := stepErr_nonneg (d := d) (N := N) hτ.le
  have hsτ : 4*Real.exp 50*τ^2 ≤ stepErr d N τ := by
    unfold stepErr
    have h₁ : 4*Real.exp 50 ≤ Real.exp 60 := by
      have h₂ : (4:ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10:ℝ)]
      calc _ ≤ Real.exp 10*Real.exp 50 := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; norm_num
    have h₂ : 0 ≤ (d:ℝ)/N*τ+1/d := by positivity
    have := mul_le_mul_of_nonneg_right h₁ (sq_nonneg τ)
    nlinarith [Real.exp_pos 60,mul_nonneg (Real.exp_pos 60).le h₂]
  have hend : 0 ≤ endErr R := (Real.exp_pos _).le
  have z₂ := z₁ 0
  change |(∫ s in (0:ℝ)..R, E s g)+κ*(∫ s in (0:ℝ)..R, E s g')-(E 0 G-E R G)| ≤ _ at a₀
  change |(∫ s in (0:ℝ)..R, E s g')+κ*(∫ s in (0:ℝ)..R, E s g'')-(E 0 g-E R g)| ≤ _ at a₁
  change |(∫ s in (-R)..0, E s (fun u => g u-1))+κ*(∫ s in (-R)..0, E s g')-
    (E (-R) (fun u => G u-u)-E 0 (fun u => G u-u))| ≤ _ at b₀
  change |(∫ s in (-R)..0, E s g')+κ*(∫ s in (-R)..0, E s g'')-
    (E (-R) (fun u => g u-1)-E 0 (fun u => g u-1))| ≤ _ at b₁
  change |(∫ s in (0:ℝ)..R, E s g'')+(∫ s in (-R)..0, E s g'')| ≤ _ at K
  change |E R G| ≤ _ at e₁
  change |E R g| ≤ _ at e₂
  change |E (-R) (fun u => G u-u)| ≤ _ at e₃
  change |E (-R) (fun u => g u-1)| ≤ _ at e₄
  rw [z₀] at b₀
  rw [z₂] at b₁
  generalize E R G = x₁ at *
  generalize E R g = x₂ at *
  generalize E (-R) (fun u => G u-u) = x₃ at *
  generalize E (-R) (fun u => g u-1) = x₄ at *
  generalize E 0 G = y₀ at *
  generalize E 0 g = y₁ at *
  generalize (∫ s in (0:ℝ)..R, E s g) = I₀ at *
  generalize (∫ s in (-R)..0, E s (fun u => g u-1)) = I₁ at *
  generalize (∫ s in (0:ℝ)..R, E s g') = J₀ at *
  generalize (∫ s in (-R)..0, E s g') = J₁ at *
  generalize (∫ s in (0:ℝ)..R, E s g'') = K₀ at *
  generalize (∫ s in (-R)..0, E s g'') = K₁ at *
  set e := stepErr d N τ
  set β := endErr R
  have hτ₁ : τ ≤ 1 := by linarith [h.small]
  have hBe : 0 ≤ B*e := by positivity
  have hBβ : 0 ≤ B*β := by positivity
  -- first `J₀+J₁ = 1+O(...)`
  have hκK : |κ*(K₀+K₁)| ≤ τ*(4*B*Real.exp 50) := by
    rw [abs_mul]; exact mul_le_mul hκτ K (abs_nonneg _) hτ.le
  have hJ : |J₀+J₁-1| ≤ τ*(4*B*Real.exp 50)+(2*(B*e)+8*(B*β)) := by
    have := abs_le.mp a₁; have := abs_le.mp b₁; have := abs_le.mp e₂; have := abs_le.mp e₄
    have := abs_le.mp hκK
    rw [abs_le]; constructor <;> linarith
  have hκJ : |κ*(J₀+J₁-1)| ≤ 3*(B*e)+8*(B*β) := by
    rw [abs_mul]
    refine (mul_le_mul hκτ hJ (abs_nonneg _) hτ.le).trans ?_
    have h₁ : τ*(τ*(4*B*Real.exp 50)) ≤ B*e := by
      have := mul_le_mul_of_nonneg_left hsτ (by linarith : 0 ≤ B)
      linarith
    have h₂ := mul_le_mul_of_nonneg_right hτ₁ (by positivity : 0 ≤ 2*(B*e)+8*(B*β))
    linarith
  have := abs_le.mp a₀; have := abs_le.mp b₀; have := abs_le.mp e₁; have := abs_le.mp e₃
  have := abs_le.mp hκJ
  rw [abs_le]; constructor <;> nlinarith

end WindowHomogeneous
