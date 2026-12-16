module
public import EMC.Marked

@[expose] public section

/-! Mixed averaging with a free parameter. The adjoint calculation follows
EMC.SpectralMixed, separating the first two degrees in the norm bound. -/
open Finset EMC EMC.Spec
noncomputable section
namespace FK.Mixed
variable {α : Type*} [DecidableEq α] {s B : Finset α} {k j : ℕ} {a : ℝ}

def weight (k j : ℕ) (a : ℝ) :=
  (signed k (2*k-1) j + a)^2 * (ratio (2*k-1) (2*k) j * ratio (k-1) k j)

def normSq (k : ℕ) (a : ℝ) := max (weight k 1 a) (weight k 2 a)

theorem weight_bound (hk : 3 ≤ k) (hj : 1 ≤ j) (ha : 0 ≤ a) :
    weight k j a ≤ normSq k a := by
  rcases hj.eq_or_lt with h|h
  · subst j; exact le_max_left _ _
  apply le_trans _ (le_max_right _ _)
  have h₁ := ratio_antitone (k := 2*k-1) (n := 2*k) (by omega) h
  have h₂ := ratio_antitone (k := k-1) (n := k) (by omega) h
  have h₃ := mul_le_mul h₁ h₂ (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)
  refine mul_le_mul (sq_le_sq.mpr ?_) h₃
    (mul_nonneg (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)) (sq_nonneg _)
  apply le_trans (abs_add_le _ _) (le_trans _ (le_abs_self _))
  rw [abs_signed, abs_of_nonneg ha, signed, neg_sq, one_pow, one_mul]
  exact add_le_add_left (ratio_antitone (by omega) h) _
def op (a : ℝ) (k r : ℕ) (s : Finset α) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  K r s f X + a * K (2*k-1) s (K r s f) X

theorem adj_op (s : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    dot (layer (k-1) s) (op a k k s g) f =
    dot (layer k s) (op a k (k-1) s f) g := by
  unfold op
  rw [add, scale, add, scale, dotK s k (k-1), dotK s (2*k-1) (k-1), dotK s (2*k-1) k,
    comm _ (K (k-1) s f) (K k s g)]

theorem lead_op {r t : ℕ} (hk : 3 ≤ k) (hs : s.card = 3*k-1)
    (hr : r ≤ k) (ht : t ≤ k) (_hj : j ≤ k)
    {f : Finset α → ℝ} (hf : Van s r j f)
    (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer t s) (op a k r s f) (inc B) =
      (signed t (s.card-r) B.card + a * (ratio t k B.card * ratio (2*k-1) (s.card-r) B.card)) *
        dot (layer r s) f (inc B) := by
  have hf' := hf.applyK (l := 2*k-1) (by omega)
  unfold op
  rw [add, scale, hf.dotK_inc (by omega) hB hc, hf'.dotK_inc (by omega) hB hc,
    hf.dotK_inc (by omega) hB hc, show s.card - (2*k-1) = k by omega]
  -- The second kernel acts on the complementary layer.
  rw [← mul_assoc (signed _ _ _), signed, signed, signed,
    mul_mul_mul_comm ((-1:ℝ)^B.card) (ratio t k _), ← mul_pow, neg_one_mul, neg_neg, one_pow]
  ring

theorem op_gain (hk : 3 ≤ k) (hs : s.card = 3*k-1) (hj : j ≤ k-1)
    {f : Finset α → ℝ} (hf : Van s (k-1) j f) (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer (k-1) s) (op a k k s (op a k (k-1) s f)) (inc B) =
      weight k B.card a * dot (layer (k-1) s) f (inc B) := by
  have h : Van s k j (op a k (k-1) s f) := by
    intro C hC hd
    rw [lead_op hk hs (by omega) le_rfl (by omega) hf hC hd.le, hf C hC hd, mul_zero]
  rw [lead_op hk hs le_rfl (by omega) (by omega) h hB hc,
    lead_op hk hs (by omega) le_rfl (by omega) hf hB hc,
    show s.card - k = 2*k-1 by omega, show s.card - (k-1) = 2*k by omega,
    ratio_self (show B.card ≤ k by omega), ratio_self (show B.card ≤ 2*k-1 by omega)]
  unfold weight signed
  rw [← ratio_trans (k-1) (2*k-1) (show B.card ≤ k by omega),
    ← ratio_trans k (2*k) (show B.card ≤ 2*k-1 by omega)]
  ring

theorem op_psd (ha : 0 ≤ a) (hk : 3 ≤ k) (hs : s.card = 3*k-1) (f : Finset α → ℝ)
    (hf : avg (layer (k-1) s) f = 0) :
    dot (layer k s) (op a k (k-1) s f) (op a k (k-1) s f) ≤
      normSq k a * dot (layer (k-1) s) f f := by
  let T := fun g X => normSq k a * g X - op a k k s (op a k (k-1) s g) X
  have he (g h : Finset α → ℝ) :
      dot (layer (k-1) s) (T g) h = normSq k a * dot (layer (k-1) s) g h -
        dot (layer k s) (op a k (k-1) s h) (op a k (k-1) s g) := by
    unfold T
    rw [sub, scale, adj_op]
  rw [← sub_nonneg, ← he]
  refine psd T ?_ ?_ f (Van.centered hf)
  · intro g h
    rw [he, he, comm _ g h, comm (layer k s)]
  intro j hj hj' g hg
  refine ⟨_, sub_nonneg.mpr (weight_bound hk hj ha), hg.lead (fun i => normSq k a - weight k i a) ?_⟩
  intro B hB hc
  unfold T
  rw [sub, scale, op_gain hk hs hj' hg hB hc, sub_mul]



theorem op_bound (ha : 0 ≤ a) (hk : 3 ≤ k) (hs : s.card = 3*k - 1)
    (f : Finset α → ℝ) (hf : avg (layer (k-1) s) f = 0) :
    avg (layer k s) (fun X => (avg (layer (k-1) (s \ X)) f +
      a * avg (layer (k-1) X) f)^2) ≤
      normSq k a * avg (layer (k-1) s) (fun X => f X ^ 2) := by
  simp only [sq]
  have h := op_psd ha hk hs f hf
  refine le_trans (le_of_eq ?_) h
  apply avg_congr
  intro X hX
  have he := K_compl (show k ≤ s.card by omega) (k-1) f hX
  rw [show s.card-k = 2*k-1 by omega] at he
  unfold op
  rw [he]
  rfl

end FK.Mixed
