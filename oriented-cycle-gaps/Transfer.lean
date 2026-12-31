module

public import YK3

@[expose] public section

/-! The finite averaging and slack estimates in the transfer step. -/
namespace YK3.Transfer

open Finset
open scoped Classical
noncomputable section

variable {Ω : Type*} [Fintype Ω]

def avg (f : Ω → ℝ) : ℝ := (∑ s, f s) / Fintype.card Ω

lemma avg_const [Nonempty Ω] (b : ℝ) : avg (fun _ : Ω => b) = b := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [avg, mul_div_cancel_left₀, hc]

lemma avg_le [Nonempty Ω] {f : Ω → ℝ} {b : ℝ} (h : ∀ s, f s ≤ b) :
    avg f ≤ b := by
  refine le_trans ?_ (avg_const (Ω := Ω) b).le
  exact div_le_div_of_nonneg_right (sum_le_sum fun s _ => h s) (by positivity)

lemma avg_sub (f g : Ω → ℝ) :
    avg (fun s => f s - g s) = avg f - avg g := by
  rw [avg, sum_sub_distrib, sub_div, avg, avg]

lemma avg_mul (b : ℝ) (f : Ω → ℝ) :
    avg (fun s => b * f s) = b * avg f := by
  rw [avg, ← mul_sum, mul_div_assoc, avg]

lemma avg_sum {I : Type*} (S : Finset I) (f : Ω → I → ℝ) :
    avg (fun s => ∑ i ∈ S, f s i) = ∑ i ∈ S, avg (fun s => f s i) := by
  unfold avg
  rw [sum_comm, sum_div]

variable {E : Type} [Fintype E] [DecidableEq E]
variable {w x : E → ℝ} {F : Finset (Finset E)} {C H D α η : ℝ}

/-- The upper bound for retained mass, with a model for each arc on the same
sample space. Only the mark products need a joint distribution. -/
theorem retained [Nonempty Ω] (hw : ∀ e, 0 ≤ w e)
    (hH : 0 ≤ H)
    (opt : ∀ U : Finset E, (∀ A ∈ F, ¬ A ⊆ U) → ∑ e ∈ U, w e ≤ H)
    (f : E → ℝ) (g : Ω → E → ℝ)
    (hg : ∀ s e, 0 ≤ g s e ∧ g s e ≤ 1)
    (arc : ∀ e, |f e - avg (fun s => g s e)| ≤ η)
    (mark : ∀ A ∈ F, avg (fun s => ∏ e ∈ A, g s e) ≤ D * η) :
    ∑ e, w e * f e ≤ H + (∑ e, w e) * η * (1 + F.card * D) := by
  have ht := avg_le (fun s => retained_bound w hw F (g s) (hg s) H hH opt)
  unfold score at ht
  rw [avg_sub, avg_sum, avg_mul, avg_sum] at ht
  simp_rw [avg_mul] at ht
  have hF : (∑ A ∈ F, avg (fun s => ∏ e ∈ A, g s e)) ≤ F.card * (D * η) := by
    simpa using sum_le_sum mark
  have hm := mul_le_mul_of_nonneg_left hF (sum_nonneg (s := univ) fun e _ => hw e)
  have ha : ∑ e, w e * (f e - avg (fun s => g s e)) ≤ ∑ e, w e * η :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (arc e)) (hw e)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at ha
  linarith only [ht, hm, ha]

/-- Here v and f give the full and retained normalized masses per old arc.
D may be k·2^(k−3) in the sparse case or k·B^(k−1) for bounded separation. -/
theorem slack [Nonempty Ω] (hw : ∀ e, 0 ≤ w e) (hx : ∀ e, 0 ≤ x e)
    (hc : 0 ≤ C) (hH : 0 ≤ H)
    (opt : ∀ U : Finset E, (∀ A ∈ F, ¬ A ⊆ U) → ∑ e ∈ U, w e ≤ H)
    (v f : E → ℝ) (g : Ω → E → ℝ)
    (hv : ∀ e, |v e - 1| ≤ α)
    (hg : ∀ s e, 0 ≤ g s e ∧ g s e ≤ 1)
    (arc : ∀ e, |f e - avg (fun s => g s e)| ≤ η)
    (mark : ∀ A ∈ F, avg (fun s => ∏ e ∈ A, g s e) ≤ D * η) :
    (∑ e, w e) - H - C * (∑ e, w e * x e) -
      (α * ((∑ e, w e) + C * (∑ e, w e * x e)) +
       (∑ e, w e) * η * (1 + F.card * D)) ≤
    (∑ e, w e * (v e - f e)) - C * (∑ e, w e * x e * v e) := by
  have hr := retained hw hH opt f g hg arc mark
  have lower : ∑ e, w e * (1 - α) ≤ ∑ e, w e * v e := by
    refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw e)
    linarith only [(abs_le.mp (hv e)).1]
  have upper : ∑ e, w e * x e * v e ≤ ∑ e, w e * x e * (1 + α) := by
    refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw e) (hx e))
    linarith only [(abs_le.mp (hv e)).2]
  rw [← sum_mul] at lower upper
  simp only [mul_sub, sum_sub_distrib]
  linarith only [hr, lower, mul_le_mul_of_nonneg_left upper hc]

/-- The maximum retained cost exists and still leaves strict slack. -/
lemma old_bound (nonempty : ∀ A ∈ F, A.Nonempty)
    (gap : ∀ U : Finset E, (∀ A ∈ F, ¬ A ⊆ U) →
      C * (∑ e, w e * x e) < (∑ e, w e) - ∑ e ∈ U, w e) :
    ∃ H : ℝ, 0 ≤ H ∧ (∀ U : Finset E, (∀ A ∈ F, ¬ A ⊆ U) → ∑ e ∈ U, w e ≤ H) ∧
      0 < (∑ e, w e) - H - C * (∑ e, w e * x e) := by
  let S := univ.filter fun U : Finset E => ∀ A ∈ F, ¬ A ⊆ U
  have h0 : ∅ ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, fun A ha hn => ?_⟩
    obtain ⟨e, he⟩ := nonempty A ha
    exact notMem_empty _ (hn he)
  obtain ⟨U, hu, hmax⟩ := exists_max_image S (fun U => ∑ e ∈ U, w e) ⟨_, h0⟩
  exact ⟨_, by simpa using hmax ∅ h0, fun T ht => hmax T (mem_filter.mpr ⟨mem_univ _, ht⟩),
    sub_pos.mpr (gap U (mem_filter.mp hu).2)⟩

private lemma small {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η * a < δ := by
  have hd : 0 < δ + |a| + 1 := by positivity
  refine ⟨δ / (δ + |a| + 1), by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ hd]
    linarith [abs_nonneg a]
  have hm : a < δ + |a| + 1 := by linarith [le_abs_self a]
  exact (mul_lt_mul_of_pos_left hm (div_pos hδ hd)).trans_eq (div_mul_cancel₀ _ hd.ne')

/-- One tolerance works simultaneously for every retained system and every
fiber size. In the application take the full-mass error at most this tolerance
and also small enough for bounded approximation. -/
theorem strict (D : ℝ) (hw : ∀ e, 0 ≤ w e) (hx : ∀ e, 0 ≤ x e) (hc : 0 ≤ C)
    (nonempty : ∀ A ∈ F, A.Nonempty)
    (gap : ∀ U : Finset E, (∀ A ∈ F, ¬ A ⊆ U) →
      C * (∑ e, w e * x e) < (∑ e, w e) - ∑ e ∈ U, w e) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ {S : Type*} [Fintype S] [Nonempty S] (v f : E → ℝ) (g : S → E → ℝ),
      (∀ e, |v e - 1| ≤ η) →
      (∀ s e, 0 ≤ g s e ∧ g s e ≤ 1) →
      (∀ e, |f e - avg (fun s => g s e)| ≤ η) →
      (∀ A ∈ F, avg (fun s => ∏ e ∈ A, g s e) ≤ D * η) →
      C * (∑ e, w e * x e * v e) < ∑ e, w e * (v e - f e) := by
  obtain ⟨H, hH, opt, hδ⟩ := old_bound nonempty gap
  obtain ⟨η, hη, h1, hfit⟩ := small hδ
    ((∑ e, w e) + C * (∑ e, w e * x e) + (∑ e, w e) * (1 + F.card * D))
  refine ⟨η, hη, h1, ?_⟩
  intro S _ _ v f g hv hg arc mark
  have hs := slack hw hx hc hH opt v f g hv hg arc mark
  linarith only [hs, hfit]

section Marginals
variable {I V T : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype T] [Nonempty T]

/-- Restriction of a uniform assignment to distinct coordinates is uniform.
Swap just those coordinates with an auxiliary local assignment. -/
theorem marginal (y : I → V) (hy : Function.Injective y) (φ : (I → T) → ℝ) :
    avg (fun s : V → T => φ (s ∘ y)) = avg φ := by
  let put (s : V → T) (t : I → T) (v : V) :=
    if h : ∃ i, y i = v then t h.choose else s v
  have get (s : V → T) (t : I → T) (i : I) : put s t (y i) = t i := by
    have h : ∃ j, y j = y i := ⟨i, rfl⟩
    simp only [put, dite_eq_left h, hy h.choose_spec]
  let swap (p : (V → T) × (I → T)) := (put p.1 p.2, p.1 ∘ y)
  have inv : Function.Involutive swap := by
    rintro ⟨s, t⟩
    apply Prod.ext
    · funext v
      by_cases h : ∃ i, y i = v
      · obtain ⟨i, rfl⟩ := h
        exact get (put s t) (s ∘ y) i
      simp [swap, put, h]
    · funext i
      exact get s t i
  have eq := Equiv.sum_comp (Equiv.mk swap swap inv inv)
    (fun p : (V → T) × (I → T) => φ p.2)
  change (∑ p : (V → T) × (I → T), φ (p.1 ∘ y)) = _ at eq
  rw [← univ_product_univ, sum_product, sum_product] at eq
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at eq
  rw [avg, avg, div_eq_div_iff (by positivity) (by positivity), mul_comm, eq, mul_comm]

lemma pair (u v : V) (huv : u ≠ v) (φ : T × T → ℝ) :
    avg (fun s : V → T => φ (s u, s v)) = avg φ := by
  let y : Bool → V := fun b => if b then u else v
  have hy : Function.Injective y := by
    intro a b
    cases a <;> cases b <;> simp [y, huv, Ne.symm huv]
  let e : (Bool → T) ≃ T × T :=
    ⟨fun t => (t true, t false), fun p b => if b then p.1 else p.2,
      fun t => by funext b; cases b <;> rfl, fun _ => rfl⟩
  exact (marginal y hy (fun t => φ (e t))).trans (by
    rw [avg, avg, Fintype.card_congr e, Equiv.sum_comp e])

omit [Fintype E] in
/-- Joint cost of retaining one marked arc set. Distinct tails suffice,
including when several old arcs share the same ordered pair. -/
lemma cycle {k : ℕ} (src dst : E → V) (g : E → T × T → ℝ) (z : Fin k → E)
    (hz : Function.Injective (src ∘ z))
    (step : ∀ i, dst (z i) = src (z (finRotate k i))) :
    avg (fun s : V → T => ∏ e ∈ univ.image z, g e (s (src e), s (dst e))) =
    avg (fun t : Fin k → T => ∏ i, g (z i) (edge t i)) := by
  have hi : Function.Injective z := fun _ _ h => hz (congrArg src h)
  refine Eq.trans ?_ (marginal (src ∘ z) hz (fun t : Fin k → T => ∏ i, g (z i) (edge t i)))
  apply congrArg avg
  funext s
  rw [prod_image hi.injOn]
  simp only [edge, Function.comp_apply, step]

/-- The transfer inequality from the local mean estimates. The functions v, f and g are
respectively the full, retained and bounded model matrices. The last two
hypotheses on a mark are absence of retained lifts and the counting estimate. -/
theorem matrix_transfer (k : ℕ) (D : ℝ) (src dst : E → V)
    (loopless : ∀ e, src e ≠ dst e)
    (hw : ∀ e, 0 ≤ w e) (hx : ∀ e, 0 ≤ x e) (hc : 0 ≤ C)
    (nonempty : ∀ A ∈ F, A.Nonempty)
    (gap : ∀ U : Finset E, (∀ A ∈ F, ¬ A ⊆ U) →
      C * (∑ e, w e * x e) < (∑ e, w e) - ∑ e ∈ U, w e) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ {R : Type*} [Fintype R] [Nonempty R] (v f g : E → R × R → ℝ),
      (∀ e, |avg (v e) - 1| ≤ η) →
      (∀ e a, 0 ≤ g e a ∧ g e a ≤ 1) →
      (∀ e, |avg (f e) - avg (g e)| ≤ η) →
      (∀ A ∈ F, ∃ z : Fin k → E, A = univ.image z ∧ Function.Injective (src ∘ z) ∧
        (∀ i, dst (z i) = src (z (finRotate k i))) ∧
        (∀ t : Fin k → R, ∏ i, f (z i) (edge t i) = 0) ∧
        |avg (fun t : Fin k → R => ∏ i, f (z i) (edge t i)) -
          avg (fun t : Fin k → R => ∏ i, g (z i) (edge t i))| ≤ D * η) →
      C * (∑ e, w e * x e * avg (v e)) < ∑ e, w e * (avg (v e) - avg (f e)) := by
  obtain ⟨η, hη, h1, transfer⟩ := strict D hw hx hc nonempty gap
  refine ⟨η, hη, h1, ?_⟩
  intro R _ _ v f g hv hg arc mark
  refine transfer (fun e => avg (v e)) (fun e => avg (f e))
    (fun (s : V → R) e => g e (s (src e), s (dst e))) hv (fun _ e => hg e _) ?_ ?_
  · intro e
    rw [pair _ _ (loopless e)]
    exact arc e
  · intro A hA
    obtain ⟨z, rfl, hz, step, zero, count⟩ := mark A hA
    rw [cycle src dst g z hz step]
    simp_rw [zero, avg_const, zero_sub, abs_neg] at count
    exact (le_abs_self _).trans count

end Marginals

end
end YK3.Transfer
