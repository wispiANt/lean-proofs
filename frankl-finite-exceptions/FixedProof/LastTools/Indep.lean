module

public import Joined.LastTools.SteinPair

@[expose] public section

/-!
# Independent finitely valued summands: Lemma 20 (b)

The probability space is the product of finite spaces `Ω i` with weights `p i`. `imean p F` is the mean of `F`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LastTools

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- The mean of `F ω` for independent coordinates `ω i` with laws `p i`. -/
def imean (p : ∀ i, Ω i → ℝ) (F : (∀ i, Ω i) → ℝ) : ℝ := ∑ ω, (∏ i, p i (ω i)) * F ω

/-- The mean of a function on one factor. -/
def cmean {A : Type*} [Fintype A] (p : A → ℝ) (f : A → ℝ) : ℝ := ∑ a, p a * f a

/-- `p i` is a probability weight for every `i`. -/
structure IsProb (p : ∀ i, Ω i → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ p i a
  sum_one : ∀ i, ∑ a, p i a = 1

variable {p : ∀ i, Ω i → ℝ}

lemma imean_prod (p : ∀ i, Ω i → ℝ) (g : ∀ i, Ω i → ℝ) :
    imean p (fun ω => ∏ i, g i (ω i)) = ∏ i, cmean (p i) (g i) := by
  simp only [imean, cmean, ← prod_mul_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ]

lemma IsProb.weight_nonneg (hp : IsProb p) (ω : ∀ i, Ω i) : 0 ≤ ∏ i, p i (ω i) :=
  prod_nonneg fun i _ => hp.nonneg i _

lemma IsProb.sum_weight (hp : IsProb p) : ∑ ω : ∀ i, Ω i, ∏ i, p i (ω i) = 1 := by
  have := imean_prod p fun _ _ => 1
  simpa [imean, cmean, hp.sum_one] using this

lemma imean_add (F G : (∀ i, Ω i) → ℝ) : imean p (fun ω => F ω + G ω) = imean p F + imean p G := by
  simp only [imean, mul_add, sum_add_distrib]

lemma imean_mul_left (a : ℝ) (F : (∀ i, Ω i) → ℝ) : imean p (fun ω => a * F ω) = a * imean p F := by
  simp only [imean, mul_sum]; exact sum_congr rfl fun ω _ => by ring

lemma imean_sum {κ : Type*} (s : Finset κ) (F : κ → (∀ i, Ω i) → ℝ) :
    imean p (fun ω => ∑ j ∈ s, F j ω) = ∑ j ∈ s, imean p (F j) := by
  simp only [imean, mul_sum]; exact sum_comm

lemma imean_mono (hp : IsProb p) {F G : (∀ i, Ω i) → ℝ} (h : ∀ ω, F ω ≤ G ω) :
    imean p F ≤ imean p G :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hp.weight_nonneg ω)

/-- A function of one coordinate. -/
lemma imean_single (hp : IsProb p) (i : ι) (f : Ω i → ℝ) :
    imean p (fun ω => f (ω i)) = cmean (p i) f := by
  have h := imean_prod p (Function.update (fun _ _ => 1) i f)
  rw [Fintype.prod_eq_single i fun j hj => by
    rw [Function.update_of_ne hj]; simp [cmean, hp.sum_one], Function.update_self] at h
  rw [← h]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  dsimp only
  rw [Fintype.prod_eq_single i fun j hj => by rw [Function.update_of_ne hj], Function.update_self]

/-- A product of functions of two different coordinates. -/
lemma imean_pair (hp : IsProb p) {i j : ι} (hij : i ≠ j) (f : Ω i → ℝ) (g : Ω j → ℝ) :
    imean p (fun ω => f (ω i) * g (ω j)) = cmean (p i) f * cmean (p j) g := by
  have h := imean_prod p (Function.update (Function.update (fun _ _ => 1) i f) j g)
  have e : ∀ G : ι → ℝ, (∀ l, l ≠ i → l ≠ j → G l = 1) → ∏ l, G l = G i * G j := by
    intro G hG
    rw [← mul_prod_erase univ G (mem_univ i),
      ← mul_prod_erase (univ.erase i) G (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
      prod_eq_one fun l hl => hG l (mem_erase.1 (mem_erase.1 hl).2).1 (mem_erase.1 hl).1, mul_one]
  rw [e _ fun l h1 h2 => by
    rw [Function.update_of_ne h2, Function.update_of_ne h1]; simp [cmean, hp.sum_one]] at h
  rw [Function.update_of_ne hij, Function.update_self, Function.update_self] at h
  rw [← h]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  dsimp only
  rw [e _ fun l h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1],
    Function.update_of_ne hij, Function.update_self, Function.update_self]

/-- Variance of a sum of independent centred variables. -/
lemma imean_sq_sum (hp : IsProb p) (Z : ∀ i, Ω i → ℝ) (hZ : ∀ i, cmean (p i) (Z i) = 0) :
    imean p (fun ω => (∑ i, Z i (ω i)) ^ 2) = ∑ i, cmean (p i) (fun a => Z i a ^ 2) := by
  have h1 : ∀ ω : ∀ i, Ω i, (∑ i, Z i (ω i)) ^ 2 = ∑ i, ∑ j, Z i (ω i) * Z j (ω j) := fun ω => by
    rw [sq, sum_mul_sum]
  simp only [h1, imean_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i fun j hj => by
    rw [imean_pair hp hj.symm (Z i) (Z j), hZ, zero_mul]]
  rw [← imean_single hp i]
  simp only [sq]

/-- The weight is invariant under exchanging one coordinate. -/
lemma weight_swap (ω η : ∀ i, Ω i) (i : ι) :
    (∏ j, p j (Function.update ω i (η i) j)) * ∏ j, p j (Function.update η i (ω i) j) =
      (∏ j, p j (ω j)) * ∏ j, p j (η j) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; rw [Function.update_self, Function.update_self, mul_comm]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

/-- Resampling one coordinate, `V = Σ (Y i² + E Y i²) / 2`. -/
theorem indepPair [Nonempty ι] (hp : IsProb p) (Y : ∀ i, Ω i → ℝ) (hY : ∀ i, cmean (p i) (Y i) = 0) :
    ExPair (univ : Finset (ι × (∀ i, Ω i) × ∀ i, Ω i))
      (fun T => (Fintype.card ι : ℝ)⁻¹ * ((∏ j, p j (T.2.1 j)) * ∏ j, p j (T.2.2 j)))
      (fun T => ∑ j, Y j (T.2.1 j)) (fun T => ∑ j, Y j (Function.update T.2.1 T.1 (T.2.2 T.1) j))
      (fun T => ∑ j, (Y j (T.2.1 j) ^ 2 + cmean (p j) fun a => Y j a ^ 2) / 2)
      (Fintype.card ι : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- iterated form of the mean
  have hsum : ∀ G : ι → (∀ i, Ω i) → (∀ i, Ω i) → ℝ,
      ∑ T : ι × (∀ i, Ω i) × ∀ i, Ω i,
        (Fintype.card ι : ℝ)⁻¹ * ((∏ j, p j (T.2.1 j)) * ∏ j, p j (T.2.2 j)) * G T.1 T.2.1 T.2.2 =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, imean p fun ω => imean p fun η => G i ω η := by
    intro G
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [imean, mul_sum]
    exact sum_congr rfl fun ω _ => sum_congr rfl fun η _ => by ring
  have hD : ∀ (i : ι) (ω η : ∀ i, Ω i), ∑ j, Y j (ω j) - ∑ j, Y j (Function.update ω i (η i) j) =
      Y i (ω i) - Y i (η i) := by
    intro i ω η
    rw [← sum_sub_distrib, Fintype.sum_eq_single i fun j hj => by
      rw [Function.update_of_ne hj, sub_self], Function.update_self]
  have hc : ∀ a : ℝ, imean p (fun _ => a) = a := fun a => by
    rw [imean, ← sum_mul, hp.sum_weight, one_mul]
  refine ⟨fun T _ => mul_nonneg (inv_nonneg.2 hN.le) (mul_nonneg (hp.weight_nonneg _)
    (hp.weight_nonneg _)), ?_, inv_pos.2 hN, fun F => ?_, fun h => ?_, fun h => ?_⟩
  · have := hsum fun _ _ _ => 1
    simp only [mul_one, hc, sum_const, card_univ, nsmul_eq_mul] at this
    rw [this, inv_mul_cancel₀ hN.ne']
  · have inv : ∀ T : ι × (∀ i, Ω i) × ∀ i, Ω i,
        ((T.1, Function.update (Function.update T.2.1 T.1 (T.2.2 T.1)) T.1
          (Function.update T.2.2 T.1 (T.2.1 T.1) T.1),
          Function.update (Function.update T.2.2 T.1 (T.2.1 T.1)) T.1
          (Function.update T.2.1 T.1 (T.2.2 T.1) T.1)) : ι × (∀ i, Ω i) × ∀ i, Ω i) = T := by
      rintro ⟨i, ω, η⟩
      simp
    refine sum_nbij' (fun T => (T.1, Function.update T.2.1 T.1 (T.2.2 T.1),
      Function.update T.2.2 T.1 (T.2.1 T.1))) (fun T => (T.1, Function.update T.2.1 T.1 (T.2.2 T.1),
      Function.update T.2.2 T.1 (T.2.1 T.1))) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun T _ => inv T) (fun T _ => inv T) fun T _ => ?_
    simp only [weight_swap]
    congr 2
    have := congrArg (fun T : ι × (∀ i, Ω i) × ∀ i, Ω i => ∑ j, Y j (T.2.1 j)) (inv T)
    exact this.symm
  · simp only [hD]
    rw [hsum fun i ω η => (Y i (ω i) - Y i (η i)) * h (∑ j, Y j (ω j)),
      hsum fun _ ω _ => (∑ j, Y j (ω j)) * h (∑ j, Y j (ω j))]
    congr 1
    have h1 : ∀ (i : ι) (ω : ∀ i, Ω i),
        imean p (fun η => (Y i (ω i) - Y i (η i)) * h (∑ j, Y j (ω j))) =
          Y i (ω i) * h (∑ j, Y j (ω j)) := by
      intro i ω
      have e : ∀ η : ∀ i, Ω i, (Y i (ω i) - Y i (η i)) * h (∑ j, Y j (ω j)) =
          Y i (ω i) * h (∑ j, Y j (ω j)) + -h (∑ j, Y j (ω j)) * Y i (η i) := fun η => by ring
      simp only [e]
      rw [imean_add, hc, imean_mul_left, imean_single hp i (Y i), hY, mul_zero, add_zero]
    simp only [h1, hc, sum_const, card_univ, nsmul_eq_mul]
    rw [← imean_sum, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
    simp only [sum_mul]
  · simp only [hD]
    rw [hsum fun i ω η => (Y i (ω i) - Y i (η i)) ^ 2 * h (∑ j, Y j (ω j)),
      hsum fun _ ω _ => (∑ j, (Y j (ω j) ^ 2 + cmean (p j) fun a => Y j a ^ 2) / 2) *
        h (∑ j, Y j (ω j)), mul_assoc, mul_left_comm]
    congr 1
    have h1 : ∀ (i : ι) (ω : ∀ i, Ω i),
        imean p (fun η => (Y i (ω i) - Y i (η i)) ^ 2 * h (∑ j, Y j (ω j))) =
          (Y i (ω i) ^ 2 + cmean (p i) fun a => Y i a ^ 2) * h (∑ j, Y j (ω j)) := by
      intro i ω
      have e : ∀ η : ∀ i, Ω i, (Y i (ω i) - Y i (η i)) ^ 2 * h (∑ j, Y j (ω j)) =
          Y i (ω i) ^ 2 * h (∑ j, Y j (ω j)) +
            (-2 * Y i (ω i) * h (∑ j, Y j (ω j)) * Y i (η i) +
              h (∑ j, Y j (ω j)) * Y i (η i) ^ 2) := fun η => by ring
      simp only [e]
      rw [imean_add, hc, imean_add, imean_mul_left, imean_mul_left, imean_single hp i (Y i), hY,
        imean_single hp i (fun a => Y i a ^ 2)]
      ring
    simp only [h1, hc, sum_const, card_univ, nsmul_eq_mul]
    have hcancel : ∀ x : ℝ, 2 * ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * x)) = 2 * x := fun x => by
      field_simp
    rw [← imean_sum, hcancel, ← imean_mul_left]
    refine sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [← sum_mul, ← sum_div]
    ring

/-- The data of Lemma K for independent summands. -/
lemma indep_data [Nonempty ι] (hp : IsProb p) {Y : ∀ i, Ω i → ℝ} (_hY : ∀ i, cmean (p i) (Y i) = 0)
    (hv : ∑ i, cmean (p i) (fun a => Y i a ^ 2) = 1) {τ : ℝ} (hτ : ∀ i a, |Y i a| ≤ τ) :
    (∀ G : (∀ i, Ω i) → ℝ, ∑ T : ι × (∀ i, Ω i) × ∀ i, Ω i,
      (Fintype.card ι : ℝ)⁻¹ * ((∏ j, p j (T.2.1 j)) * ∏ j, p j (T.2.2 j)) * G T.2.1 = imean p G) ∧
    (∀ T ∈ (univ : Finset (ι × (∀ i, Ω i) × ∀ i, Ω i)), |∑ j, Y j (T.2.1 j) -
      ∑ j, Y j (Function.update T.2.1 T.1 (T.2.2 T.1) j)| ≤ 2 * τ) ∧
    imean p (fun ω => (∑ j, (Y j (ω j) ^ 2 + cmean (p j) fun a => Y j a ^ 2) / 2 - 1) ^ 2) ≤
      (τ / 2) ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨fun G => ?_, fun T _ => ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    have h1 : ∀ η : ∀ i, Ω i, (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ *
        ((∏ j, p j (ω j)) * ∏ j, p j (η j)) * G ω) = (∏ j, p j (ω j)) * G ω * ∏ j, p j (η j) :=
      fun η => by field_simp
    simp only [h1]
    rw [← mul_sum, hp.sum_weight, mul_one]
  · rw [← sum_sub_distrib, Fintype.sum_eq_single T.1 fun j hj => by
      rw [Function.update_of_ne hj, sub_self], Function.update_self]
    refine (abs_sub _ _).trans ?_
    linarith [hτ T.1 (T.2.1 T.1), hτ T.1 (T.2.2 T.1)]
  · set v : ι → ℝ := fun j => cmean (p j) fun a => Y j a ^ 2 with hvdef
    have h1 : ∀ ω : ∀ i, Ω i, (∑ j, (Y j (ω j) ^ 2 + v j) / 2 - 1) ^ 2 =
        (∑ j, (Y j (ω j) ^ 2 - v j) / 2) ^ 2 := by
      intro ω
      have : ∑ j, (Y j (ω j) ^ 2 + v j) / 2 - ∑ j, (Y j (ω j) ^ 2 - v j) / 2 = 1 := by
        rw [← sum_sub_distrib, ← hv]; exact sum_congr rfl fun j _ => by ring
      rw [← this]; ring
    change imean p (fun ω => (∑ j, (Y j (ω j) ^ 2 + v j) / 2 - 1) ^ 2) ≤ _
    simp only [h1]
    have hsq : ∀ j, cmean (p j) (fun a => (Y j a ^ 2 - v j) / 2) = 0 := by
      intro j
      have : cmean (p j) (fun a => (Y j a ^ 2 - v j) / 2) = (v j - v j * ∑ a, p j a) / 2 := by
        simp only [hvdef, cmean]
        rw [mul_sum, ← sum_sub_distrib, sum_div]
        exact sum_congr rfl fun a _ => by ring
      rw [this, hp.sum_one]; ring
    rw [imean_sq_sum hp (fun j a => (Y j a ^ 2 - v j) / 2) hsq]
    have h2 : ∀ j, cmean (p j) (fun a => ((Y j a ^ 2 - v j) / 2) ^ 2) ≤ τ ^ 2 / 4 * v j := by
      intro j
      have e : cmean (p j) (fun a => ((Y j a ^ 2 - v j) / 2) ^ 2) =
          cmean (p j) (fun a => Y j a ^ 4) / 4 - v j ^ 2 / 4 := by
        have : cmean (p j) (fun a => ((Y j a ^ 2 - v j) / 2) ^ 2) =
            cmean (p j) (fun a => Y j a ^ 4) / 4 - v j / 2 * v j + v j ^ 2 / 4 * ∑ a, p j a := by
          conv_rhs => rw [show v j / 2 * v j = v j / 2 * ∑ a, p j a * Y j a ^ 2 from rfl]
          simp only [cmean]
          rw [mul_sum, mul_sum, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun a _ => by ring
        rw [this, hp.sum_one]; ring
      have h3 : cmean (p j) (fun a => Y j a ^ 4) ≤ τ ^ 2 * v j := by
        simp only [hvdef, cmean]
        rw [mul_sum]
        refine sum_le_sum fun a _ => ?_
        have : Y j a ^ 2 ≤ τ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hτ j a) 2
        have := mul_le_mul_of_nonneg_right this (mul_nonneg (hp.nonneg j a) (sq_nonneg (Y j a)))
        nlinarith
      rw [e]; nlinarith [sq_nonneg (v j)]
    calc _ ≤ ∑ j, τ ^ 2 / 4 * v j := sum_le_sum fun j _ => h2 j
      _ = _ := by rw [← mul_sum, hv]; ring

/-- **Lemma 20 (b)**, first part. -/
theorem indep_kolmogorov (hp : IsProb p) {Y : ∀ i, Ω i → ℝ} (hY : ∀ i, cmean (p i) (Y i) = 0)
    (hv : ∑ i, cmean (p i) (fun a => Y i a ^ 2) = 1) {τ : ℝ} (hτ : ∀ i a, |Y i a| ≤ τ) (z : ℝ) :
    |imean p (fun ω => if ∑ i, Y i (ω i) ≤ z then 1 else 0) - Phi z| ≤ 8 * τ := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hv
  obtain ⟨h1, h2, h3⟩ := indep_data hp hY hv hτ
  have hτ0 : 0 ≤ τ := by
    obtain ⟨i⟩ := hne
    have : (univ : Finset (Ω i)).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h
      have := hp.sum_one i; rw [h, sum_empty] at this; norm_num at this
    obtain ⟨a, _⟩ := this
    exact (abs_nonneg _).trans (hτ i a)
  rcases le_or_gt 1 (8 * τ) with h | h
  · refine le_trans ?_ h
    have a1 : 0 ≤ imean p (fun ω => if ∑ i, Y i (ω i) ≤ z then 1 else 0) :=
      sum_nonneg fun ω _ => mul_nonneg (hp.weight_nonneg ω) (by positivity)
    have a2 : imean p (fun ω => if ∑ i, Y i (ω i) ≤ z then 1 else 0) ≤ imean p (fun _ => 1) :=
      imean_mono hp fun ω => by split_ifs <;> norm_num
    have a3 : imean p (fun _ => (1 : ℝ)) = 1 := by simp [imean, hp.sum_weight]
    rw [abs_le]; constructor <;> linarith [Phi_nonneg z, Phi_lt_one z]
  have h4 := (indepPair hp Y hY).kolmogorov (δ := 2 * τ) (R := τ / 2)
    ((h1 fun ω => (∑ i, Y i (ω i)) ^ 2).trans ((imean_sq_sum hp Y hY).trans hv)) h2 (by positivity)
    ((h1 fun ω => (∑ j, (Y j (ω j) ^ 2 + cmean (p j) fun a => Y j a ^ 2) / 2 - 1) ^ 2).trans_le h3) z
  rw [h1 fun ω => if ∑ i, Y i (ω i) ≤ z then 1 else 0] at h4
  refine h4.trans ?_
  nlinarith

/-- **Lemma 20 (b)**, second part. -/
theorem indep_small_ball (hp : IsProb p) {Y : ∀ i, Ω i → ℝ} (hY : ∀ i, cmean (p i) (Y i) = 0)
    (hv : ∑ i, cmean (p i) (fun a => Y i a ^ 2) = 1) {τ : ℝ} (hτ : ∀ i a, |Y i a| ≤ τ) {a b : ℝ}
    (hab : a ≤ b) :
    imean p (fun ω => if a ≤ ∑ i, Y i (ω i) ∧ ∑ i, Y i (ω i) ≤ b then 1 else 0) ≤
      (b - a) / 2 + 2.5 * τ := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hv
  obtain ⟨h1, h2, h3⟩ := indep_data hp hY hv hτ
  have hτ0 : 0 ≤ τ := by
    obtain ⟨i⟩ := hne
    have : (univ : Finset (Ω i)).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h
      have := hp.sum_one i; rw [h, sum_empty] at this; norm_num at this
    obtain ⟨a, _⟩ := this
    exact (abs_nonneg _).trans (hτ i a)
  have h4 := (indepPair hp Y hY).small_ball (δ := 2 * τ) (R := τ / 2)
    ((h1 fun ω => (∑ i, Y i (ω i)) ^ 2).trans ((imean_sq_sum hp Y hY).trans hv)) h2 (by positivity)
    ((h1 fun ω => (∑ j, (Y j (ω j) ^ 2 + cmean (p j) fun a => Y j a ^ 2) / 2 - 1) ^ 2).trans_le h3)
    hab
  rw [h1 fun ω => if a ≤ ∑ i, Y i (ω i) ∧ ∑ i, Y i (ω i) ≤ b then 1 else 0] at h4
  linarith

end LastTools
