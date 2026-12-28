module

public import Joined.WindowRepairs.Sequence

@[expose] public section

/-! 18.6, step 1, by one exchange of labels: a shifted test has little mass far to the left. -/

namespace WindowRepairs

open Finset Filter Window WindowHomogeneous Window.Location
open scoped BigOperators Topology

variable {N : ℕ}

/-- The sum over all exchanges of one label. -/
noncomputable def exSum (d : ℕ) (F : Row N → Fin N → Fin N → ℝ) : ℝ :=
  ∑ X ∈ (univ : Row N).powersetCard d, ∑ x ∈ X, ∑ y ∈ univ \ X, F X x y

theorem shift_back {X : Row N} {x y : Fin N} (hx : x ∈ X) (hy : y ∉ X) :
    rightShift (rightShift X x y) y x = X := by
  have hne : x ≠ y := fun h => hy (h ▸ hx)
  unfold rightShift
  rw [erase_insert (by simp [hy]),insert_erase hx]

theorem shift_card {X : Row N} {x y : Fin N} (hx : x ∈ X) (hy : y ∉ X) :
    (rightShift X x y).card = X.card := by
  unfold rightShift
  rw [card_insert_of_notMem (by simp [hy]),card_erase_add_one hx]

theorem exSum_symm (d : ℕ) (F : Row N → Fin N → Fin N → ℝ) :
    exSum d F = exSum d fun X x y => F (rightShift X x y) y x := by
  classical
  unfold exSum
  simp only [sum_sigma']
  refine sum_bij' (fun z _ => ⟨rightShift z.1 z.2.1 z.2.2,z.2.2,z.2.1⟩)
    (fun z _ => ⟨rightShift z.1 z.2.1 z.2.2,z.2.2,z.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,x,y⟩ h
    simp only [mem_sigma,mem_powersetCard,subset_univ,true_and,Finset.mem_sdiff,mem_univ] at h ⊢
    obtain ⟨h₁,h₂,h₃⟩ := h
    have hne : x ≠ y := fun h => h₃ (h ▸ h₂)
    exact ⟨(shift_card h₂ h₃).trans h₁,by simp [rightShift],by simp [rightShift,hne]⟩
  · rintro ⟨X,x,y⟩ h
    simp only [mem_sigma,mem_powersetCard,subset_univ,true_and,Finset.mem_sdiff,mem_univ] at h ⊢
    obtain ⟨h₁,h₂,h₃⟩ := h
    have hne : x ≠ y := fun h => h₃ (h ▸ h₂)
    exact ⟨(shift_card h₂ h₃).trans h₁,by simp [rightShift],by simp [rightShift,hne]⟩
  · rintro ⟨X,x,y⟩ h
    simp only [mem_sigma,Finset.mem_sdiff,mem_univ,true_and] at h
    simp only [shift_back h.2.1 h.2.2]
  · rintro ⟨X,x,y⟩ h
    simp only [mem_sigma,Finset.mem_sdiff,mem_univ,true_and] at h
    simp only [shift_back h.2.1 h.2.2]
  · rintro ⟨X,x,y⟩ h
    simp only [mem_sigma,Finset.mem_sdiff,mem_univ,true_and] at h
    simp only [shift_back h.2.1 h.2.2]

theorem exSum_mono {d : ℕ} {F G : Row N → Fin N → Fin N → ℝ}
    (h : ∀ X : Row N, X.card = d → ∀ x ∈ X, ∀ y ∉ X, F X x y ≤ G X x y) :
    exSum d F ≤ exSum d G :=
  sum_le_sum fun X hX => sum_le_sum fun x hx => sum_le_sum fun y hy =>
    h X (mem_powersetCard.mp hX).2 x hx y (Finset.mem_sdiff.mp hy).2

theorem exSum_add (d : ℕ) (F G : Row N → Fin N → Fin N → ℝ) :
    exSum d (fun X x y => F X x y+G X x y) = exSum d F+exSum d G := by
  simp only [exSum,sum_add_distrib]

theorem score_shift (v : Fin N → ℝ) {X : Row N} {x y : Fin N} (hx : x ∈ X) (hy : y ∉ X) :
    score v (rightShift X x y) = score v X+(v y-v x) := by
  unfold score rightShift
  rw [sum_insert (by simp [hy]),← add_sum_erase X v hx]; ring

/-- `1` below `-2`, `0` above `-1`. -/
noncomputable def ramp (u : ℝ) : ℝ := min (max (-u-1) 0) 1

theorem ramp_nonneg (u : ℝ) : 0 ≤ ramp u := le_min (le_max_right _ _) zero_le_one

theorem ramp_drop {u δ : ℝ} (hδ : 0 ≤ δ) : ramp u-ramp (u+δ) ≤ δ*ind (u ≤ -1) := by
  unfold ind
  split_ifs with h
  · rw [mul_one,sub_le_iff_le_add]
    unfold ramp
    rw [← min_add_add_left]
    refine le_min ((min_le_left _ _).trans (max_le ?_ ?_)) ((min_le_right _ _).trans (by linarith))
    · have := le_max_left (-(u+δ)-1) 0; linarith
    · have := le_max_right (-(u+δ)-1) 0; linarith
  · have : ramp u = 0 := by
      unfold ramp; push Not at h
      rw [max_eq_right (by linarith),min_eq_left zero_le_one]
    have := ramp_nonneg (u+δ)
    linarith

/-- The mean of the exchanges is the drift of the score. -/
theorem drift {r d : ℕ} {v : Fin N → ℝ} {τ : ℝ} (h : Scores r d v τ) {X : Row N}
    (hX : X.card = d) : ∑ x ∈ X, ∑ y ∈ univ \ X, (v y-v x) = -(N*score v X) := by
  have h₁ : ∑ y ∈ univ \ X, v y = -score v X := by
    have := sum_sdiff (subset_univ X) (f := v)
    rw [h.zero] at this; unfold score; linarith
  have hc : ((univ \ X).card:ℝ) = N-d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hX,Nat.cast_sub]
    rw [← hX]; simpa using card_le_univ X
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,h₁,hc,hX,← mul_sum]
  unfold score; ring

theorem gaps {r d : ℕ} {v : Fin N → ℝ} {τ : ℝ} (h : Scores r d v τ) {X : Row N}
    (hX : X.card = d) : ∑ x ∈ X, ∑ y ∈ univ \ X, (v y-v x)^2 ≤ N*(2+2*sq v X) := by
  have hc : ((univ \ X).card:ℝ) ≤ N := by
    have := card_le_univ (univ \ X : Row N)
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have h₁ : ∑ y ∈ univ \ X, (v y)^2 ≤ ∑ y, (v y)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h₂ : 0 ≤ sq v X := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ x ∈ X, ∑ y ∈ univ \ X, (2*(v y)^2+2*(v x)^2) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => by nlinarith [sq_nonneg (v y+v x)]
    _ = 2*(d*∑ y ∈ univ \ X, (v y)^2)+2*((univ \ X).card*sq v X) := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,hX,← mul_sum,sq,score]; ring
    _ ≤ 2*(d*∑ y, (v y)^2)+2*(N*sq v X) := by gcongr
    _ ≤ _ := by rw [h.norm]; linarith

theorem square_mean {r d : ℕ} {v : Fin N → ℝ} {τ : ℝ} (h : Scores r d v τ) :
    rowAvg d univ (fun X => (sq v X-1)^2) ≤ 6*τ^2 := by
  have hr : (0:ℝ) < r := by have := h.two_le; exact_mod_cast (by omega : 0 < r)
  have hd : (0:ℝ) < d := by exact_mod_cast h.d_pos
  have hN : (N:ℝ) = r*d := by rw [h.card]; push_cast; rfl
  have hN₂ : (2:ℝ) ≤ N := by exact_mod_cast h.N_two
  have hcard : (univ : Row N).card = r*d := by rw [card_univ,Fintype.card_fin,h.card]
  have h₁ := row_variance (v := fun x => (v x)^2) (by have := h.two_le; omega : 1 ≤ r) h.d_pos hcard
  have h₂ : sq (fun x => (v x)^2) univ/r ≤ τ^2 := by
    rw [div_le_iff₀ hr]
    calc
      _ = ∑ x, (v x)^2*(v x)^2 := sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x, τ^2*(v x)^2 := sum_le_sum fun x _ => by
        have := sq_le_sq' (abs_le.mp (h.bound x)).1 (abs_le.mp (h.bound x)).2
        gcongr
      _ ≤ τ^2*r := by rw [← mul_sum]; gcongr; exact h.square_le
  have h₃ : score (fun x => (v x)^2) univ/r = 1-1/N := by
    have := h.norm
    unfold score
    have e : ∑ x, (v x)^2 = (N-1)/d := by rw [eq_div_iff hd.ne']; linarith
    rw [e,hN]; field_simp
  have h₄ : (1/(N:ℝ))^2 ≤ 2*τ^2 := by
    have h₅ := h.tau_large
    have h₆ : 1/(N:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h₇ : 1/(N:ℝ) ≤ 2*τ^2 := by
      rw [div_le_iff₀ (by linarith)]
      have h₈ : (d:ℝ) ≤ N := by
        rw [hN]; have : (2:ℝ) ≤ r := by exact_mod_cast h.two_le
        nlinarith
      have := mul_le_mul_of_nonneg_left h₈ (sq_nonneg τ)
      linarith
    have h₉ : 0 ≤ 1/(N:ℝ) := by positivity
    nlinarith
  calc
    _ ≤ rowAvg d univ (fun X => 2*(score (fun x => (v x)^2) X-
        score (fun x => (v x)^2) univ/r)^2+2*(1/(N:ℝ))^2) := by
      refine rowAvg_mono fun X _ _ => ?_
      rw [h₃]; unfold sq
      nlinarith [sq_nonneg (score (fun x => (v x)^2) X-(1-1/N)+1/N)]
    _ = 2*rowAvg d univ (fun X => (score (fun x => (v x)^2) X-
        score (fun x => (v x)^2) univ/r)^2)+2*(1/(N:ℝ))^2 := by
      rw [rowAvg_add,rowAvg_mul,rowAvg_const]
      rw [hcard]; exact Nat.le_mul_of_pos_left _ (by have := h.two_le; omega)
    _ ≤ _ := by linarith

/-- **18.6, step 1.** -/
theorem band {r d : ℕ} {v : Fin N → ℝ} {τ : ℝ} (h : Scores r d v τ) {f : Row N → ℝ}
    (hf : ∀ X, X.card = d → 0 ≤ f X ∧ f X ≤ 1)
    (hs : ∀ X, X.card = d → ∀ x ∈ X, ∀ y ∉ X, x < y → f X ≤ f (rightShift X x y))
    {x₀ : ℝ} (hx₀ : 2 ≤ x₀) :
    x₀*rowAvg d univ (fun X => f X*ind (score v X ≤ -x₀)) ≤
      6*rowAvg d univ (fun X => f X*ind (score v X ≤ -1))+24*τ^2 := by
  classical
  have hN : (0:ℝ) < N := by have := h.N_two; exact_mod_cast (by omega : 0 < N)
  let g (X : Row N) := f X*ramp (score v X)
  let k (X : Row N) := f X*ind (score v X ≤ -1)
  have h₁ : exSum d (fun X x y => (v y-v x)*g X)+exSum d (fun X x y => (v y-v x)*g X) ≤
      exSum d (fun X x y => (v y-v x)^2*k X)+exSum d (fun X x y => (v y-v x)^2*k X) := by
    nth_rewrite 2 [exSum_symm]
    nth_rewrite 4 [exSum_symm]
    rw [← exSum_add,← exSum_add]
    refine exSum_mono fun X hX x hx y hy => ?_
    have hc := (shift_card hx hy).trans hX
    have h0 := hf X hX
    have h0' := hf _ hc
    simp only [g,k,score_shift v hx hy]
    rcases lt_trichotomy (v y-v x) 0 with hd | hd | hd
    · have hyx : y < x := by
        by_contra hh; push Not at hh
        linarith [h.mono hh]
      have h₂ := hs _ hc y (by simp [rightShift]) x
        (by simp [rightShift,hyx.ne']) hyx
      rw [shift_back hx hy] at h₂
      have h₃ := ramp_drop (u := score v X+(v y-v x)) (δ := v x-v y) (by linarith)
      rw [show score v X+(v y-v x)+(v x-v y) = score v X by ring] at h₃
      have h₄ := mul_le_mul_of_nonneg_left h₃ h0'.1
      have h₅ := mul_le_mul_of_nonneg_right h₂ (ramp_nonneg (score v X))
      have h₆ : 0 ≤ (v y-v x)^2*(f X*ind (score v X ≤ -1)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg h0.1 (ind_nonneg _))
      nlinarith
    · rw [hd,show v x-v y = 0 by linarith]; simp
    · have hyx : x < y := by
        by_contra hh; push Not at hh
        linarith [h.mono hh]
      have h₂ := hs X hX x hx y hy hyx
      have h₃ := ramp_drop (u := score v X) hd.le
      have h₄ := mul_le_mul_of_nonneg_left h₃ h0.1
      have h₅ := mul_le_mul_of_nonneg_right h₂ (ramp_nonneg (score v X+(v y-v x)))
      have h₆ : 0 ≤ (v x-v y)^2*(f (rightShift X x y)*ind (score v X+(v y-v x) ≤ -1)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg h0'.1 (ind_nonneg _))
      nlinarith
  have h₂ : exSum d (fun X x y => (v y-v x)*g X) =
      N*∑ X ∈ (univ : Row N).powersetCard d, -score v X*g X := by
    unfold exSum; rw [mul_sum]
    refine sum_congr rfl fun X hX => ?_
    simp only [← sum_mul]
    rw [drift h (mem_powersetCard.mp hX).2]; ring
  have h₃ : exSum d (fun X x y => (v y-v x)^2*k X) ≤
      N*∑ X ∈ (univ : Row N).powersetCard d, (2+2*sq v X)*k X := by
    unfold exSum; rw [mul_sum]
    refine sum_le_sum fun X hX => ?_
    have hXc := (mem_powersetCard.mp hX).2
    simp only [← sum_mul]
    have hk : 0 ≤ k X := mul_nonneg (hf X hXc).1 (ind_nonneg _)
    exact (mul_le_mul_of_nonneg_right (gaps h hXc) hk).trans_eq (by ring)
  have h₄ : ∑ X ∈ (univ : Row N).powersetCard d, -score v X*g X ≤
      ∑ X ∈ (univ : Row N).powersetCard d, (2+2*sq v X)*k X := by
    rw [h₂] at h₁
    exact le_of_mul_le_mul_left (by linarith) hN
  have h₅ : rowAvg d univ (fun X => -score v X*g X) ≤
      rowAvg d univ (fun X => (2+2*sq v X)*k X) := by
    rw [rowAvg_eq,rowAvg_eq]; gcongr
  rw [← rowAvg_mul]
  calc
    _ ≤ rowAvg d univ (fun X => -score v X*g X) := by
      refine rowAvg_mono fun X _ hc => ?_
      have h0 := (hf X hc).1
      simp only [g]
      by_cases hX : score v X ≤ -x₀
      · have : ramp (score v X) = 1 := by
          unfold ramp; rw [max_eq_left (by linarith),min_eq_right (by linarith)]
        rw [ind_true hX,this]; nlinarith
      · rw [ind_false hX]
        by_cases hX' : score v X ≤ 0
        · have := mul_nonneg (neg_nonneg.mpr hX') (mul_nonneg h0 (ramp_nonneg (score v X)))
          linarith
        · have : ramp (score v X) = 0 := by
            unfold ramp; push Not at hX'
            rw [max_eq_right (by linarith),min_eq_left zero_le_one]
          rw [this]; simp
    _ ≤ _ := h₅
    _ ≤ rowAvg d univ (fun X => 6*k X+4*(sq v X-1)^2) := by
      refine rowAvg_mono fun X _ hc => ?_
      have h0 := hf X hc
      have hk : 0 ≤ k X ∧ k X ≤ 1 := ⟨mul_nonneg h0.1 (ind_nonneg _),
        (mul_le_mul h0.2 (ind_le_one _) (ind_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
      have h₆ : 2+2*sq v X ≤ 6+4*(sq v X-1)^2 := by nlinarith [sq_nonneg (4*(sq v X-1)-1)]
      calc
        _ ≤ (6+4*(sq v X-1)^2)*k X := mul_le_mul_of_nonneg_right h₆ hk.1
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk.2 (sq_nonneg (sq v X-1))]
    _ ≤ _ := by rw [rowAvg_add,rowAvg_mul,rowAvg_mul]; linarith [square_mean h]

end WindowRepairs
