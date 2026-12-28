module

public import JointReduction
public import Root

@[expose] public section

open Finset TwoColours
noncomputable section
namespace AllColours
variable {V : Type} [DecidableEq V] {r : ℕ} {a b : ℝ}
  {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

def y (C : Clock r) (a p : ℝ) := C.τ p * (a/p)^r

def forcedWeight (C : Clock r) (π : Finset V → ℝ) (S Q : Finset V) :=
  if S ⊆ Q then 1 / C.h (π Q)^S.card else 0

lemma identity (C : Clock r) (ha : 0 < a) {m : ℝ} (hm : 0 < m)
    (roots : C.Roots T (scale r a m w) π) (ht : ∀ S ∈ T, S.card < r) (Q : Finset V) :
    y C a (π Q) = ∑ S ∈ T, w S / m * forcedWeight C π S Q := by
  have hp := (roots Q).1
  have hp' := hp.1
  have hh := C.hpos (Set.Ioo_subset_Icc_self hp)
  have hτ := (C.budget _ hp).1
  calc
    _ = y C a (π Q) * ∑ S ∈ T, mass r (scale r a m w) Q (π Q)
        (C.h (π Q)) (C.τ (π Q)) S := by rw [roots.mass_one ht,mul_one]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      unfold mass forcedWeight y scale
      split
      · rw [div_pow]
        field_simp
      · simp

lemma moment (C : Clock r) (ha : 0 < a) (hm : 0 < ∑ S ∈ T, w S)
    (roots : C.Roots T (scale r a (∑ S ∈ T, w S) w) π)
    (ht : ∀ S ∈ T, S.card < r) (hw : ∀ S ∈ T, 0 ≤ w S)
    (A : Family V) (μ : Finset V → ℝ)
    (force : ∀ S ∈ T, ∑ Q ∈ A, μ Q * forcedWeight C π S Q ≤ 1) :
    ∑ Q ∈ A, μ Q * y C a (π Q) ≤ 1 := by
  let m := ∑ S ∈ T, w S
  simp_rw [identity C ha hm roots ht, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ S ∈ T, w S / m := by
      refine sum_le_sum fun S hS => ?_
      have h := mul_le_of_le_one_right (div_nonneg (hw S hS) hm.le) (force S hS)
      rw [mul_sum] at h
      exact le_trans (le_of_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)) h
    _ = 1 := by rw [← sum_div]; exact div_self hm.ne'

def unitBlue (C : Clock r) (R : ℝ → ℝ) (b : ℝ) (T : Family V) (W : Finset V → ℝ)
    (π : Finset V → ℝ) (Q U : Finset V) :=
  let p := π Q
  term r (scale r b 1 (fun _ => 1)) (blue (provisional Q p (C.h p))) (1-p) U *
    (1+R p * overlap r T W Q p (C.h p) (C.τ p) U)

/-- Required inputs from the clock law and the single-trace bound.
The first bound is the cancellation by forcing, the second is the
conditional joint estimate after summing over the red trace. -/
def ProcessBound (r : ℕ) (a b : ℝ) : Prop :=
  ∃ (C : Clock r) (H R : ℝ → ℝ),
    (∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ H p ∧ a/b-(a/b-1)*y C a p ≤ H p ∧ 0 ≤ R p ∧
      (p < C.h p → Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p / C.τ p))) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (W : Finset V → ℝ),
      (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ W S) →
      (∑ S ∈ T, W S = 1/(2^r*a^r)) →
      1 < C.total T W ∅ 1 → ∀ π, C.Roots T W π → ∃ (A : Family V) (μ : Finset V → ℝ),
        (∀ Q ∈ A, 0 ≤ μ Q) ∧ (∑ Q ∈ A, μ Q = 1) ∧
        (∀ S ∈ T, ∑ Q ∈ A, μ Q * forcedWeight C π S Q ≤ 1) ∧
        (∀ U ∈ T, ∑ Q ∈ A, μ Q * (H (π Q) * unitBlue C R b T W π Q U) ≤ 1)

theorem terminal (hr : 4 ≤ r) (ha : 0 < a) (hb : 0 < b)
    (bound : ProcessBound r a b) : Terminal r a b := by
  obtain ⟨C,H,R,price,law⟩ := bound
  intro V _ _ T w ht hw hm he heavy m W Z
  have pos : 0 < m := hm
  have hW : ∀ S ∈ T, 0 ≤ W S := fun S hS => div_nonneg (hw S hS) (by positivity)
  have hZ : ∀ S ∈ T, 0 ≤ Z S := fun S hS => div_nonneg (hw S hS) (by positivity)
  have total : ∑ S ∈ T, W S = 1/(2^r*a^r) := by
    unfold W scale
    rw [← sum_div]
    change m / _ = _
    field_simp
  have large : 1 < C.total T W ∅ 1 := by
    rw [Clock.total,sum_eq_single_of_mem ∅ he]
    · simp only [Subset.rfl,↓reduceIte,Clock.coeff,C.h1,one_pow,mul_one]
      unfold W scale
      rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul]
      exact mul_lt_mul_of_pos_left heavy (by positivity)
    · intro S _ hs
      simp [hs]
  choose π hπ using C.exists_root (by omega) hW large
  have roots : C.Roots T W π := hπ
  obtain ⟨A,μ,hp,hμ,hforce,hmean⟩ := law V T W ht hW total large π roots
  refine ⟨A,μ,fun Q => y C a (π Q),fun Q => H (π Q),unitBlue C R b T W π,
    hp,hμ,fun Q _ => (price _ (hπ Q).1).1,fun Q _ => (price _ (hπ Q).1).2.1,
    moment C ha hm roots ht hw A μ hforce,hmean,?_⟩
  intro Q _ _
  let p := π Q
  have h := (hπ Q).1
  have hh := C.above p h
  have hh' := h.1.trans_le hh
  have htau := C.budget p h
  have pr := price p h
  let x := provisional Q p (C.h p)
  have hx : valid x := by
    intro i
    unfold x provisional
    split
    · exact ⟨div_nonneg h.1.le hh'.le,(div_le_one hh').mpr hh⟩
    · simp
  have hf : red r T W p x = C.τ p := by
    rw [red,traceLoad,mul_sum]
    conv_rhs => rw [← mul_one (C.τ p),← roots.mass_one ht Q, mul_sum]
    exact sum_congr rfl fun S hs => mass_eq (ht S hs).le hh' htau.1
  refine ⟨x,p,hx,hf.le.trans htau.2,h,?_⟩
  have cost : (∑ U ∈ T, w U / m * unitBlue C R b T W π Q U) =
      blu r T Z p x + R p / C.τ p * cov r T W Z x p := by
    rw [← charge_eq ht hh' htau.1,charge]
    refine sum_congr rfl fun U _ => ?_
    unfold unitBlue term Z scale p
    dsimp only
    simp only [mul_one]
    ring
  dsimp only
  rw [cost]
  have hk := div_nonneg pr.2.2.1 htau.1.le
  rcases hh.eq_or_lt with eq|lt
  · refine Or.inl ⟨?_,le_add_of_nonneg_right (mul_nonneg hk
      (cov_nn hW hZ hx ⟨h.1.le,h.2.le⟩))⟩
    intro i
    unfold x provisional
    rw [← eq,div_self h.1.ne']
    split <;> simp
  exact Or.inr ⟨_,hk,by rw [hf]; exact pr.2.2.2 lt,le_rfl⟩

end AllColours
