module

public import Red

@[expose] public section

open Finset
noncomputable section
namespace TwoColours

/-- A price ceiling for every admissible pair of displacements. -/
def Ceiling (n : ℕ) (ρ f K : ℝ) : Prop :=
  ∀ s t M : ℝ, 0 < s → s < 1 → 0 < t → ρ*t < 1 →
    0 ≤ M → M ≤ n/(1+t)^(n+1) →
    let w := 1+ρ*s
    let u := 1-ρ*t
    let X := s/(1-s) + M*((1-(1-s)^n)/n)
    let α := t/(1+t) + M*(((1+t)^n-1)/n)
    f < α → price (1-1/w^(n+1)) (1/u-1 + 1/w^(n+1)*(1-u^n)) X α f ≤ K

theorem cubic_ceiling {ρ f : ℝ} (hρ : 0 < ρ) (hf : 0 ≤ f) : Ceiling 2 ρ f 0 := by
  intro s t M hs hs' ht ht' _ hm w u X α ha
  norm_num [α] at ha hm
  unfold w u X α
  norm_num
  simpa [mul_div_assoc] using cubic_price hρ hs hs' ht ht' hm hf (by
    simpa [mul_div_assoc] using ha)

/-- One fractional hub. The two base polynomials a,b are the contributions
avoiding the hub. A,B are the full increments at the initial probability.
The endpoint tests use linear upper bounds on the added terms. -/
theorem pivot {ι : Type} (T : Finset ι) (a b : ι → ℝ) (j : ι → ℕ)
    {n : ℕ} (hn : 0 < n) (hj : ∀ i ∈ T, j i ≤ n)
    (ha : ∀ i ∈ T, 0 ≤ a i) (hb : ∀ i ∈ T, 0 ≤ b i)
    {ρ x A B f g K : ℝ} (hρ : 0 < ρ) (hx : 0 < x) (hx' : x < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hF : (∑ i ∈ T, a i) + x*A = 1-f)
    (hG : (∑ i ∈ T, b i) + (1-x)*B = 1-g)
    (hK : Ceiling n ρ f K) (hpay : K * (x*(1-x)*A*B) ≤ g) :
    (∃ s ∈ Set.Icc (0:ℝ) 1, poly T a j (1-s) + (1-s)*A ≤ 1 ∧
      poly T b j (1+ρ*s) ≤ 1) ∨
    (∃ t ∈ Set.Icc (0:ℝ) (1/ρ), poly T a j (1+t) ≤ 1 ∧
      poly T b j (1-ρ*t) + (1-ρ*t)*B ≤ 1) := by
  by_contra! fail
  obtain ⟨failR,failB⟩ := fail
  have hX : 1 < (∑ i ∈ T, a i) + A := by
    by_contra! h
    have h' := failR 0 (by simp) (by simpa [poly] using h)
    simp [poly] at h'
    nlinarith
  have hY : 1 < (∑ i ∈ T, b i) + B := by
    have h' := failB 0 (by simp; positivity) (by simp [poly]; nlinarith)
    simpa [poly] using h'
  have hA' : 0 < A := by nlinarith
  have hB' : 0 < B := by nlinarith
  let X := (1-x)*A-f
  let α := x*A+f
  let β := (1-x)*B+g
  let Y := x*B-g
  let M := moment T a j
  have hsum : (∑ i ∈ T, a i) = 1-α := by unfold α; linarith
  have hsum' : (∑ i ∈ T, a i) + A = 1+X := by unfold X; linarith
  have hm : M ≤ n * (1-α) := by
    rw [← hsum, mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hj i hi)) (ha i hi)
  have hL : 0 < 1/ρ := by positivity
  have hfar : 1 < envelope n M (1-α) (1+1/ρ) := by
    by_contra! h
    have h' := envelope_bound T a j hn hj ha (show 0 ≤ 1+1/ρ by positivity)
    rw [hsum] at h'
    have h'' := failB (1/ρ) ⟨hL.le,le_rfl⟩ (h'.trans h)
    rw [show 1-ρ*(1/ρ) = 0 by field_simp; ring] at h''
    norm_num [poly] at h''
  obtain ⟨s,t,hs,hs',ht,ht',es,et,ex,ea,em⟩ :=
    red_secants (X := X) hn hm (by unfold X; linarith only [hF,hX]) (by unfold α; positivity)
      (show 1 < 1+1/ρ by linarith) hfar
  have ht'' : t < 1/ρ := by linarith
  have hu : ρ*t < 1 := (lt_div_iff₀' hρ).mp ht''
  have hwFail := failR s ⟨hs.le,hs'.le⟩ (by
    have h := envelope_bound T a j hn hj ha (sub_nonneg.mpr hs'.le)
    rw [← hsum'] at es
    unfold envelope at h es
    unfold M at es
    linarith only [es,h])
  have huFail := failB t ⟨ht.le,ht''.le⟩ (by
    have h := envelope_bound T a j hn hj ha (show 0 ≤ 1+t by positivity)
    rw [hsum] at h
    exact h.trans et.le)
  have hC : 0 < x*(1-x)*A*B := by have := sub_pos.mpr hx'; positivity
  have haf : f < α := by unfold α; nlinarith
  have p := endpoint_price T b (fun i => j i + 1) (n := n)
    (fun i hi => Nat.add_le_add_right (hj i hi) 1) hb
    (u := 1-ρ*t) (w := 1+ρ*s) (sub_pos.mpr hu) (by nlinarith) (by nlinarith)
    hwFail huFail (β := β) (Y := Y) (X := X) (g := g)
    (by unfold β; linarith) (by unfold Y β; ring)
    (by unfold X; nlinarith) haf hC (by unfold X Y; ring) (by unfold α β; ring)
  have hm0 : 0 ≤ M := sum_nonneg fun i hi => mul_nonneg (by positivity) (ha i hi)
  rw [ex,ea] at p
  exact (not_lt_of_ge ((le_div_iff₀ hC).mpr hpay))
    (p.trans_le (hK s t M hs hs' ht hu hm0 em (ea ▸ haf)))

end TwoColours
