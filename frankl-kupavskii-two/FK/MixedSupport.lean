module
public import FK.MixedSpectral

@[expose] public section
noncomputable section
namespace FK.Mixed

open Finset EMC EMC.Spec

variable {α : Type*} [DecidableEq α] {s : Finset α} {l : ℕ}

/-- A quadratic polynomial in the disjointness kernel is positive when its
values are positive on every nonconstant multiplier. -/
private lemma kernel (hs : s.card = 2*l+1) (f : Finset α → ℝ)
    (hf : avg (layer l s) f = 0) (a b c : ℝ)
    (h : ∀ x : ℝ, |x| ≤ (l:ℝ)/(l+1) → 0 ≤ a + b*x + c*x^2) :
    0 ≤ a * dot (layer l s) f f + b * dot (layer l s) (K l s f) f +
      c * dot (layer l s) (K l s f) (K l s f) := by
  let T := fun g X => a*g X + b*K l s g X + c*K l s (K l s g) X
  have he (g u : Finset α → ℝ) :
      dot (layer l s) (T g) u = a * dot (layer l s) g u +
        b * dot (layer l s) (K l s g) u + c * dot (layer l s) (K l s u) (K l s g) := by
    unfold T
    rw [add, add, scale, scale, scale, dotK _ _ _ (K l s g)]
  rw [← he]
  refine psd T ?_ ?_ f (Van.centered hf)
  · intro g u
    rw [he, he, comm _ g u, dotK _ _ _ g u, comm _ (K l s u) (K l s g)]
  intro j hj _ g hg
  have hle : l ≤ s.card-l := by omega
  have hm : |signed l (s.card-l) j| ≤ (l:ℝ)/(l+1) := by
    rw [abs_signed]
    apply (ratio_antitone hle hj).trans
    rw [ratio_one, show s.card-l = l+1 by omega]
    simp
  refine ⟨_, h _ hm, hg.lead (fun i => a + b*signed l (s.card-l) i +
    c*(signed l (s.card-l) i)^2) ?_⟩
  intro B hB hc
  unfold T
  rw [add, add, scale, scale, scale, (hg.applyK hle).dotK_inc hle hB hc, hg.dotK_inc hle hB hc]
  ring

theorem support (hl : 0 < l) (hs : s.card = 2*l+1)
    (f g : Finset α → ℝ) (hfg : ∀ X ∈ layer l s,
      (f X = 0 ∨ f X = 1) ∧ (g X = 1 ∧ f X = 0 ∨ g X = 0 ∧ K l s f X = 0)) :
    avg (layer l s) f ≤ (l:ℝ)/(l+1) * avg (layer l s) g := by
  let p := (l:ℝ)/(l+1)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := by unfold p; rw [div_lt_one (by positivity)]; linarith
  let z := avg (layer l s) f
  have ha : (layer l s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hm : avg (layer l s) (K l s f) = z := avg_disj_marginal s l l (by omega) f
  have hf : avg (layer l s) (fun X => f X * f X) = z := by
    apply avg_congr
    intro X hX
    rcases (hfg X hX).1 with h|h <;> simp [h]
  have hk : avg (layer l s) (fun X => K l s f X * f X) = 0 := by
    rw [← avg_const ha 0]
    apply avg_congr
    intro X hX
    rcases (hfg X hX).2 with h|h <;> simp [h.2]
  let u := fun X => f X - z
  have hu : avg (layer l s) u = 0 := by simp only [u, avg_sub, avg_const ha, z, sub_self]
  have hku : ∀ X ∈ layer l s, K l s u X = K l s f X - z := by
    intro X hX
    obtain ⟨hx,hc⟩ := mem_powersetCard.mp hX
    have hne : (layer l (s \ X)).Nonempty :=
      powersetCard_nonempty.mpr (by rw [card_sdiff_of_subset hx]; omega)
    rw [K, K]; simp only [u, avg_sub, avg_const hne]
  have h₁ := kernel hs u hu p 1 0 (by
    intro x hx
    have : -p ≤ x := (abs_le.mp hx).1
    linarith)
  have h₂ := kernel hs u hu (p^2) 0 (-1) (by
    intro x hx
    have : x^2 ≤ p^2 := sq_le_sq.mpr (hx.trans (le_abs_self p))
    linarith)
  have hdot : dot (layer l s) (K l s u) u =
      avg (layer l s) (fun X => (K l s f X - z) * (f X - z)) :=
    avg_congr fun X hx => by rw [hku X hx]
  have hdot' : dot (layer l s) (K l s u) (K l s u) =
      avg (layer l s) (fun X => (K l s f X - z) * (K l s f X - z)) :=
    avg_congr fun X hx => by rw [hku X hx]
  rw [hdot,hdot'] at h₁ h₂
  have hz : avg (layer l s) f = z := rfl
  simp only [dot, u, sub_mul, mul_sub, avg_sub, avg_mul_left, avg_mul_right, hm, hf, hk,
    hz, avg_const ha] at h₁ h₂
  have he : avg (layer l s) (fun X => K l s f X * K l s f X) ≤ p*z := by
    linear_combination h₂ + (1-p)*h₁
  have hi := avg_mono (A := layer l s) (f := fun X => 2*p*K l s f X - p^2*g X)
    (g := fun X => K l s f X * K l s f X) (by
      intro X hx
      rcases (hfg X hx).2 with h|h
      · rw [h.1]
        nlinarith [sq_nonneg (K l s f X-p)]
      · rw [h.1,h.2]; simp)
  rw [avg_sub,avg_mul_left,avg_mul_left,hm] at hi
  apply le_of_mul_le_mul_left _ hp
  rw [hz]
  linarith only [hi,he]
end FK.Mixed
