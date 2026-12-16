module

public import EMC.SpectralMixed
public import EK.MixedScalar

@[expose] public section


/-! Generalization of EMC.SpectralMixed to arbitrary layers below half.
The adjoint composition has a leading multiplier which factors as the
squared shifted Kneser multiplier times two inclusion factors. -/

open Finset EMC EMC.Spec
noncomputable section
namespace EK.Operator

variable {α : Type*} [DecidableEq α] {s B : Finset α} {k l j N : ℕ}

def gain (N k l j : ℕ) : ℝ :=
  (signed k (N-k) j + MixedScalar.shift N k)^2 *
    (ratio (N-k) (N-l) j * ratio l k j)

theorem gain_bound (hl : l ≤ k) (hN : 2*k < N) (hj : 1 ≤ j) (hjl : j ≤ l) :
    gain N k l j ≤ MixedScalar.bound N l k ^ 2 := by
  have h := MixedScalar.shifted_ratio (N := N) (L := k)
    (by exact_mod_cast (show 1 ≤ k by omega)) (by exact_mod_cast hN)
    hj (by exact_mod_cast hjl.trans hl)
  rw [MixedScalar.ratio_eq (hjl.trans hl) hN.le, mul_div_assoc] at h
  have h1 := ratio_antitone (k := N-k) (n := N-l) (by omega) hj
  have h2 := ratio_antitone hl hj
  have h3 := mul_le_mul h1 h2 (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)
  have he : ratio (N-k) (N-l) 1 * ratio l k 1 =
      (l:ℝ)*(N-k)/(k*(N-l)) := by
    rw [ratio_one, ratio_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      div_mul_div_comm, mul_comm, mul_comm ((N:ℝ)-l)]
  have hp := mul_nonneg (ratio_nonneg (N-k) (N-l) 1) (ratio_nonneg l k 1)
  rw [he] at hp h3
  rw [MixedScalar.bound, mul_pow, Real.sq_sqrt hp]
  exact mul_le_mul (sq_le_sq.mpr (h.trans (le_abs_self _))) h3
    (mul_nonneg (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)) (sq_nonneg _)

def mix (k r : ℕ) (s : Finset α) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  K r s f X + MixedScalar.shift s.card k * K (s.card-k) s (K r s f) X

theorem adj_mix (s : Finset α) (k l : ℕ) (f g : Finset α → ℝ) :
    dot (layer l s) (mix k k s g) f = dot (layer k s) (mix k l s f) g := by
  unfold mix
  rw [add, scale, add, scale, dotK s k l, dotK s (s.card-k) l, dotK s (s.card-k) k,
    comm _ (K l s f) (K k s g)]

theorem lead_mix {r t : ℕ} (hs : 2*k < s.card) (hr : r ≤ k) (ht : t ≤ k)
    {f : Finset α → ℝ} (hf : Van s r j f)
    (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer t s) (mix k r s f) (inc B) =
      (signed t (s.card-r) B.card + MixedScalar.shift s.card k *
        (ratio t k B.card * ratio (s.card-k) (s.card-r) B.card)) *
        dot (layer r s) f (inc B) := by
  have hf' := hf.applyK (l := s.card-k) (by omega)
  unfold mix
  rw [add, scale, hf.dotK_inc (by omega) hB hc, hf'.dotK_inc (by omega) hB hc,
    hf.dotK_inc (by omega) hB hc, show s.card - (s.card-k) = k by omega]
  rw [← mul_assoc (signed _ _ _), signed, signed, signed,
    mul_mul_mul_comm ((-1:ℝ)^B.card) (ratio t k _), ← mul_pow, neg_one_mul, neg_neg, one_pow]
  ring

theorem mix_gain (hl : l ≤ k) (hs : 2*k < s.card) (hj : j ≤ l)
    {f : Finset α → ℝ} (hf : Van s l j f) (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer l s) (mix k k s (mix k l s f)) (inc B) =
      gain s.card k l B.card * dot (layer l s) f (inc B) := by
  have h : Van s k j (mix k l s f) := by
    intro C hC hd
    rw [lead_mix hs hl le_rfl hf hC hd.le, hf C hC hd, mul_zero]
  rw [lead_mix hs le_rfl hl h hB hc, lead_mix hs hl le_rfl hf hB hc,
    ratio_self (show B.card ≤ k by omega), ratio_self (show B.card ≤ s.card-k by omega)]
  unfold gain signed
  rw [← ratio_trans l (s.card-k) (show B.card ≤ k by omega),
    ← ratio_trans k (s.card-l) (show B.card ≤ s.card-k by omega)]
  ring

theorem mix_psd (hl : l ≤ k) (hs : 2*k < s.card) (f : Finset α → ℝ)
    (hf : avg (layer l s) f = 0) :
    dot (layer k s) (mix k l s f) (mix k l s f) ≤
      MixedScalar.bound s.card l k ^ 2 * dot (layer l s) f f := by
  let b := MixedScalar.bound s.card l k ^ 2
  let T := fun g X => b * g X - mix k k s (mix k l s g) X
  have he (g h : Finset α → ℝ) :
      dot (layer l s) (T g) h = b * dot (layer l s) g h -
        dot (layer k s) (mix k l s h) (mix k l s g) := by
    unfold T
    rw [sub, scale, adj_mix]
  change _ ≤ b * _
  rw [← sub_nonneg, ← he]
  refine psd T ?_ ?_ f (Van.centered hf)
  · intro g h
    rw [he, he, comm _ g h, comm (layer k s)]
  intro j hj hj' g hg
  refine ⟨_, sub_nonneg.mpr (gain_bound hl hs hj hj'),
    hg.lead (fun i => b - gain s.card k l i) ?_⟩
  intro B hB hc
  unfold T
  rw [sub, scale, mix_gain hl hs hj' hg hB hc, sub_mul]

theorem mixed_bound (hl : l ≤ k) (hs : 2*k < s.card)
    (f : Finset α → ℝ) (hf : avg (layer l s) f = 0) :
    avg (layer k s) (fun X => (avg (layer l (s \ X)) f +
      MixedScalar.shift s.card k * avg (layer l X) f)^2) ≤
      MixedScalar.bound s.card l k ^ 2 * avg (layer l s) (fun X => f X ^ 2) := by
  have h := mix_psd hl hs f hf
  simp only [sq] at h ⊢
  refine le_trans (le_of_eq ?_) h
  apply avg_congr
  intro X hX
  unfold mix
  rw [K_compl (show k ≤ s.card by omega) l f hX]
  rfl

end EK.Operator
