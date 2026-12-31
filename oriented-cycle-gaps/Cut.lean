module

public import YK3

@[expose] public section

/-! A bounded model within small cut distance of a matrix. -/
namespace YK3.Cut
open Finset
open scoped Classical
noncomputable section

-- Use only the real number imports of YK3.
lemma largeNat (x : ℝ) : ∃ n : ℕ, x < n := by
  refine Real.ind_mk x ?_
  intro f
  obtain ⟨M, _, h⟩ := f.bounded' 0
  have hm : Real.mk f ≤ (M : ℝ) :=
    Real.mk_le_of_forall_le ⟨0, fun i _ => Rat.cast_le.2 (abs_lt.mp (h i)).2.le⟩
  refine ⟨M.num.natAbs + 1, lt_of_le_of_lt hm ?_⟩
  have hd : (1 : ℚ) ≤ M.den := by exact_mod_cast M.den_pos
  have hn : (M.num : ℚ) ≤ M.num.natAbs := by
    rw [← Int.cast_natCast]
    exact Int.cast_le.mpr Int.le_natAbs
  have H : M ≤ (M.num.natAbs : ℚ) := by
    calc
      M = (M.num : ℚ) / M.den := (Rat.num_div_den M).symm
      _ ≤ _ := (div_le_iff₀ (by linarith : (0 : ℚ) < M.den)).mpr
        (hn.trans (le_mul_of_one_le_right (by positivity) hd))
  have HH : (M : ℝ) ≤ M.num.natAbs := by exact_mod_cast H
  push_cast
  linarith

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Total over a rectangle. -/
def rect (h : A × B → ℝ) (P : A → Prop) (Q : B → Prop) : ℝ :=
  ∑ z, if P z.1 ∧ Q z.2 then h z else 0

/-- Normalized cut bound with the cardinality moved to the right. -/
def Bound (h : A × B → ℝ) (ε : ℝ) : Prop :=
  ∀ P Q, |rect h P Q| ≤ ε * Fintype.card (A × B)

def Unit (g : A × B → ℝ) : Prop := ∀ z, 0 ≤ g z ∧ g z ≤ 1

private def clip (x : ℝ) := max 0 (min 1 x)

private lemma clipped (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

/-- Control the excess mass tested against every bounded function of the
current iterate, localized to any rectangle. -/
private def Test (f g : A × B → ℝ) (m : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, (∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ φ x ∧ φ x ≤ 1) →
    ∀ P Q, rect (fun z => φ (g z) * (f z - 1)) P Q ≤ m

private def update (g : A × B → ℝ) (U : A → Prop) (V : B → Prop) (t : ℝ)
    (z : A × B) : ℝ := if U z.1 ∧ V z.2 then clip (g z + t) else g z

variable {f g : A × B → ℝ} {m : ℝ}

private lemma splitTest (h : Test f g m) (U : A → Prop) (V : B → Prop) (t : ℝ) :
    Test f (update g U V t) (3 * m) := by
  intro φ hφ P Q
  have h₁ := h (fun x => φ (clip (x + t)))
    (fun x _ _ => hφ _ (clipped _).1 (clipped _).2)
    (fun a => P a ∧ U a) (fun b => Q b ∧ V b)
  have h₂ := h φ hφ (fun a => P a ∧ ¬ U a) Q
  have h₃ := h φ hφ (fun a => P a ∧ U a) (fun b => Q b ∧ ¬ V b)
  refine le_trans ?_ ((add_le_add (add_le_add h₁ h₂) h₃).trans (by linarith))
  unfold rect
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases hp : P z.1 <;> by_cases hq : Q z.2 <;> by_cases hu : U z.1 <;>
    by_cases hv : V z.2 <;> simp [hp,hq,hu,hv,update]

private def J (x y : ℝ) := 2*x*y - y^2

private lemma gain (x y t : ℝ) (hx : 0 ≤ x) :
    J x y + 2*t*(x-y) - t^2 - 2*(max 0 (y+t-1)*(x-1)) ≤ J x (clip (y+t)) := by
  unfold J clip
  by_cases h : 1 ≤ y+t
  · rw [min_eq_left h, max_eq_right zero_le_one, max_eq_right (sub_nonneg.mpr h)]
    linarith only [sq_nonneg (y+t-1)]
  rw [min_eq_right (le_of_not_ge h), max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
  by_cases hz : 0 ≤ y+t
  · rw [max_eq_right hz]
    linarith
  rw [max_eq_left (le_of_not_ge hz)]
  linarith only [sq_nonneg (y+t), mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_ge hz)]

private def energy (f g : A × B → ℝ) := ∑ z, J (f z) (g z)

private lemma improve (hf : ∀ z, 0 ≤ f z) (h : Test f g m)
    (U : A → Prop) (V : B → Prop) (t : ℝ) (ht : t ≤ 1) :
    energy f g + 2*t*rect (fun z => f z - g z) U V -
    Fintype.card (A × B) * t^2 - 2*m ≤ energy f (update g U V t) := by
  let φ (y : ℝ) := max 0 (y+t-1)
  have hp : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ φ y ∧ φ y ≤ 1 :=
    fun y _ hy => ⟨le_max_left .., max_le zero_le_one (by linarith)⟩
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (h φ hp U V)
    (show (0 : ℝ) ≤ 2 by norm_num)) _) ?_
  have eq : (Fintype.card (A × B) : ℝ) * t^2 = ∑ _ : A × B, t^2 := by simp
  unfold energy rect
  rw [eq, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro z _
  by_cases hz : U z.1 ∧ V z.2
  · simpa only [update, ite_eq_left hz, φ] using gain (f z) (g z) t (hf z)
  simp only [update, ite_eq_right hz, mul_zero, add_zero, sub_zero]
  exact sub_le_self _ (sq_nonneg _)

private lemma step {η : ℝ} (hη : 0 < η) (h1 : η < 1)
    (hf : ∀ z, 0 ≤ f z) (hg : Unit g) (h : Test f g m)
    (small : 4*m ≤ Fintype.card (A × B) * η^2)
    (bad : ¬ Bound (fun z => f z - g z) η) :
    ∃ g', Unit g' ∧ Test f g' (3*m) ∧
      energy f g + Fintype.card (A × B) * η^2 / 2 ≤ energy f g' := by
  unfold Bound at bad
  push Not at bad
  obtain ⟨U,V,hUV⟩ := bad
  let d := rect (fun z => f z - g z) U V
  have sign : ∃ t : ℝ, t ≤ 1 ∧ t^2 = η^2 ∧
      Fintype.card (A × B) * η^2 ≤ t*d := by
    rcases lt_abs.mp hUV with hpos | hneg
    · refine ⟨η,h1.le,rfl,?_⟩
      unfold d
      linarith only [mul_le_mul_of_nonneg_left hpos.le hη.le]
    refine ⟨-η,by linarith,by linarith,?_⟩
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hneg.le hη.le]
  obtain ⟨t,ht,he,hd⟩ := sign
  refine ⟨update g U V t, ?_, splitTest h U V t, ?_⟩
  · intro z
    unfold update
    split
    · exact clipped _
    exact hg z
  refine le_trans ?_ (improve hf h U V t ht)
  rw [he]
  unfold d at hd
  linarith only [small, hd]


private lemma initial {v : A × B → ℝ} {ρ : ℝ} (hv : Bound (fun z => v z - 1) ρ)
    (hf : ∀ z, f z ≤ v z) :
    Test f (fun _ => 0) (ρ * Fintype.card (A × B)) := by
  intro φ hφ P Q
  obtain ⟨hp,hq⟩ := hφ 0 le_rfl zero_le_one
  have H := hv P Q
  refine le_trans ?_ H
  calc
    _ ≤ φ 0 * rect (fun z => v z - 1) P Q := by
      unfold rect
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      split
      · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hf z) _) hp
      simp
    _ ≤ φ 0 * |rect (fun z => v z - 1) P Q| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hp
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hq

private lemma upper (h : Test f (fun _ => 0) m) (hf : ∀ z, 0 ≤ f z)
    (hg : Unit g) (hm : m ≤ Fintype.card (A × B)) :
    energy f g ≤ 4 * Fintype.card (A × B) := by
  have H := h (fun _ => 1) (fun _ _ _ => ⟨zero_le_one,le_rfl⟩)
    (fun _ => True) (fun _ => True)
  simp [rect,sum_sub_distrib] at H
  simp only [Fintype.card_prod, Nat.cast_mul] at hm ⊢
  calc
    _ ≤ 2 * ∑ z, f z := by
      unfold energy
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      unfold J
      linarith only [sq_nonneg (g z), mul_le_of_le_one_right (hf z) (hg z).2]
    _ ≤ _ := by linarith

/-- Uniform in both finite nonempty index types. The cut estimates use
the full product size even when testing a proper subrectangle. -/
theorem bounded_approximation {η : ℝ} (hη : 0 < η) (h1 : η < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f v : X × Y → ℝ), (∀ z, 0 ≤ f z) → (∀ z, f z ≤ v z) →
      Bound (fun z => v z - 1) ρ → ∃ g, Unit g ∧ Bound (fun z => f z - g z) η := by
  obtain ⟨L,hL⟩ := largeNat (8 / η^2)
  rw [div_lt_iff₀ (by positivity)] at hL
  let ρ : ℝ := η^2 / (4 * 3^L)
  have hr : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hr,?_⟩
  intro X Y _ _ _ _ f v hf hfv hv
  let N : ℝ := Fintype.card (X × Y)
  have hN : 0 < N := by unfold N; positivity
  have start := initial hv hfv
  have small (j : ℕ) (hj : j ≤ L) : 4*(3^j * (ρ*N)) ≤ N * η^2 := by
    have hp : (3 : ℝ)^j ≤ 3^L := pow_le_pow_right₀ (by norm_num) hj
    have he : 4 * 3^L * ρ = η^2 := by
      unfold ρ
      field_simp
    have ha := mul_le_mul_of_nonneg_right hp (mul_pos hr hN).le
    linarith only [ha, congrArg (fun x => x * N) he]
  by_contra bad
  have iter (j : ℕ) (hj : j ≤ L) :
      ∃ g, Unit g ∧ Test f g (3^j * (ρ*N)) ∧ j * (N*η^2/2) ≤ energy f g := by
    induction j with
    | zero =>
      refine ⟨fun _ => 0, fun _ => ⟨le_rfl,zero_le_one⟩, ?_, ?_⟩
      · simpa only [pow_zero,one_mul] using start
      simp [energy,J]
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      obtain ⟨g,hg,ht,he⟩ := ih hj'
      obtain ⟨g',hg',ht',he'⟩ := step hη h1 hf hg ht (small j hj')
        (fun h => bad ⟨g,hg,h⟩)
      refine ⟨g',hg',?_,?_⟩
      · rwa [pow_succ',mul_assoc]
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left he _).trans he'
  obtain ⟨g,hg,_,he⟩ := iter L le_rfl
  have hρ : ρ * N ≤ N := by
    have h := small 0 (Nat.zero_le _)
    rw [pow_zero,one_mul] at h
    have ha : η^2 ≤ 1 := by nlinarith
    linarith only [h, mul_le_of_le_one_right hN.le ha, hN]
  have hu := upper start hf hg hρ
  change energy f g ≤ 4 * N at hu
  linarith only [he, hu, mul_lt_mul_of_pos_left hL hN]


private lemma linearTest (d u : A → ℝ) {a M : ℝ} (ha : 0 ≤ a)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ a)
    (h : ∀ P : A → Prop, |∑ x, if P x then d x else 0| ≤ M) :
    |∑ x, u x * d x| ≤ a * M := by
  apply abs_le.mpr
  constructor
  · have H := mul_le_mul_of_nonneg_left (abs_le.mp (h (fun x => d x ≤ 0))).1 ha
    rw [mul_neg, mul_sum] at H
    apply H.trans
    apply sum_le_sum
    intro x _
    split
    · exact mul_le_mul_of_nonpos_right (hu x).2 ‹_›
    rw [mul_zero]
    exact mul_nonneg (hu x).1 (le_of_not_ge ‹_›)
  have H := mul_le_mul_of_nonneg_left (abs_le.mp (h (fun x => 0 ≤ d x))).2 ha
  rw [mul_sum] at H
  refine le_trans ?_ H
  apply sum_le_sum
  intro x _
  split
  · exact mul_le_mul_of_nonneg_right (hu x).2 ‹_›
  rw [mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (hu x).1 (le_of_not_ge ‹_›)

private lemma sumPair (d : A × B → ℝ) :
    ∑ z, d z = ∑ x, ∑ y, d (x,y) := by
  let F : (Σ _ : A, B) → ℝ := fun p => d (p.1,p.2)
  rw [← show ∑ x, ∑ y, F ⟨x,y⟩ = ∑ x, ∑ y, d (x,y) from rfl, ← sum_sigma]
  refine sum_bij (fun z _ => ⟨z.1,z.2⟩) (fun _ _ => mem_sigma.mpr ⟨mem_univ _,mem_univ _⟩)
    ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ he
    exact congrArg (fun z : (Σ _ : A, B) => (z.1,z.2)) he
  · exact fun z _ => ⟨(z.1,z.2),mem_univ _,rfl⟩

/-- Extend the indicator tests to bounded nonnegative factors as used in the counting estimates. -/
theorem Bound.product {h : A × B → ℝ} {ε a b : ℝ} (hh : Bound h ε)
    (u : A → ℝ) (v : B → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ a) (hv : ∀ y, 0 ≤ v y ∧ v y ≤ b) :
    |∑ z : A × B, u z.1 * (v z.2 * h z)| ≤ a*b*ε*Fintype.card (A × B) := by
  rw [sumPair]
  simp only [mul_assoc, ← mul_sum]
  apply linearTest (fun x => ∑ y, v y * h (x,y)) u ha hu
  intro P
  have eq : (∑ x, if P x then ∑ y, v y * h (x,y) else 0) =
      ∑ y, v y * (∑ x, if P x then h (x,y) else 0) := by
    simp_rw [mul_sum]
    rw [sum_comm (s := (univ : Finset B))]
    apply sum_congr rfl
    intro x _
    by_cases hp : P x <;> simp [hp]
  rw [eq]
  apply linearTest (fun y => ∑ x, if P x then h (x,y) else 0) v hb hv
  intro Q
  have H := hh P Q
  unfold rect at H
  rw [sumPair, sum_comm] at H
  refine le_trans (le_of_eq (congrArg abs ?_)) H
  apply sum_congr rfl
  intro y _
  by_cases hq : Q y <;> simp [hq]

end
end YK3.Cut
