module

public import FixedProof.Compose.SlackComparison
public import FixedProof.Compose.RankZeroTest
public import FixedProof.Compose.GaussianTame
public import FixedProof.Compose.TameWeight

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

open Last.Comp Last.Sc

/-- The composition bound for the difference of Gaussian tests, expressed as
a layer sum. The last term is the finite rank-zero replacement error. -/
theorem gaussian_slack_layers {r : ℕ} {A lo hi Qmax bmax C₀ : ℝ}
    (hr₃ : 3 ≤ r) (hl : 0 < lo) (hlh : lo ≤ hi) (hQmax : 0 ≤ Qmax) (hbmax : 0 ≤ bmax) :
    ∃ k C B₁ B₂ : ℝ, 0 < k ∧ 0 < C ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    ∀ {a a₁ a₂ b : ℝ}, lo ≤ a → a ≤ a₁ → a ≤ a₂ → a₁ ≤ hi → a₂ ≤ hi →
    0 ≤ b → b ≤ bmax → ∀ {n m d K L t u : ℕ}
    {S h ε U₄ : ℝ} {c : Fin n → ℝ} (U : Long r n t u d m K L c S h A)
    (f : Test n m d K ((r - 1) * L) L) (h2t : 2 ≤ t) (hQ : normSq c / m ≤ Qmax)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ (4 : ℕ)) ≤ U₄)
    (hmom : ∀ i < r, dmean n m t u (fun _ _ => 1)
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ (16 : ℕ)) ≤ A * S ^ (16 : ℕ))
    (hε : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else 1) (fun _ => 1) ≤ ε)
    {h₀ η : ℝ} {F : Finset (Finset (Fin n))} (c₀ : Cut r n t u d m K h₀ η F)
    {p₁ : ℝ} {R : ℤ}
    (hn : Num r (IU n m).card (OV n m).card ((r - 1) * L : ℕ) L K ((d : ℤ) - K) p₁ R)
    (hA : (((r - 1) * L : ℕ) : ℝ) ≤ m / (64 * r))
    (hC₀ : 0 ≤ C₀)
    (hM2 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ (2 : ℕ)) ≤ C₀ * S ^ (2 : ℕ))
    (hM5 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ (5 : ℕ)) ≤ C₀ * S ^ (5 : ℕ)),
      let p := fun y => scalarGaussian r a y -
        k * (scalarGaussian r a₁ y + b * scalarGaussian r a₂ y)
      let rate := (r : ℝ) / ((r : ℝ) - 1)
      let D := 2 * (a * rate) + k * (2 * (a₁ * rate) + b * (2 * (a₂ * rate)))
      let G := designationGap m A (A * h) 1 (fun _ => 0) c
      (r : ℝ) * MM (IU n m) (OV n m) f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L
        (gd (fun x => c x / √m) p) ≤
        C * ((r * cst r (6 * A) + r * (6 * A)) *
          (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) +
        (r : ℝ) * (√√U₄ * √(D ^ (2 : ℕ) * (2 * G + 8 * (√√(scoreEight m c) * √G)))) +
        (r : ℝ) * (40 * r * (2 * C₀ + 16) * (S ^ (2 : ℕ) / m) *
          (2 * (B₁ / √m) * √(normSq c) + 8 * (B₂ / (√(m : ℝ)) ^ (2 : ℕ)) * normSq c)) := by
  obtain ⟨k, C, hk, hC, comp⟩ :=
    gaussian_majorant_comparison (A := A) hr₃ hl hlh hQmax hbmax
  let rate := (r : ℝ) / ((r : ℝ) - 1)
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr₃
  have hr : 0 < rate := by dsimp [rate]; exact div_pos (by linarith) (by linarith)
  obtain ⟨A₁, A₂, A₃, hA₁, hA₂, hA₃, tame⟩ :=
    gaussian_tame_uniform (mul_pos hl hr) (mul_le_mul_of_nonneg_right hlh hr.le)
  let B₁ := A₁ + k * (A₁ + bmax * A₁)
  let B₂ := A₂ + k * (A₂ + bmax * A₂)
  refine ⟨k, C, B₁, B₂, hk, hC, by dsimp [B₁]; positivity, by dsimp [B₂]; positivity, ?_⟩
  intro a a₁ a₂ b hla ha₁ ha₂ hh₁ hh₂ hb hbb n m d K L t u S h ε U₄ c U f h2t hQ
    rep hrep hrep2 hU hmom hε h₀ η F c₀ p₁ R hn hA hC₀ hM2 hM5
  have comp := comp hla ha₁ ha₂ hh₁ hh₂ hb hbb U f h2t hQ hrep hrep2 hU hmom hε
  let p := fun y => scalarGaussian r a y -
    k * (scalarGaussian r a₁ y + b * scalarGaussian r a₂ y)
  have atRate {d : ℝ} (ld : lo ≤ d) (dh : d ≤ hi) :=
    tame (mul_le_mul_of_nonneg_right ld hr.le) (mul_le_mul_of_nonneg_right dh hr.le)
  obtain ⟨p₁', p₂', t₀⟩ := atRate hla (ha₁.trans hh₁)
  obtain ⟨q₁, q₂, t₁⟩ := atRate (hla.trans ha₁) hh₁
  obtain ⟨q₁', q₂', t₂⟩ := atRate (hla.trans ha₂) hh₂
  let B₃ := A₃ + k * (A₃ + b * A₃)
  have tm : Tame p (fun x => p₁' x + -k * (q₁ x + b * q₁' x))
      (fun x => p₂' x + -k * (q₂ x + b * q₂' x)) B₁ B₂ B₃ := by
    have tm := t₀.add ((t₁.add (t₂.smul b)).smul (-k))
    simp only [abs_neg, abs_of_nonneg hk.le, abs_of_nonneg hb] at tm
    refine ⟨?_, ?_, fun x => (tm.b1 x).trans ?_, fun x => (tm.b2 x).trans ?_, tm.lip⟩
    · simpa only [p, rate, scalarGaussian, ← neg_mul, neg_mul, ← sub_eq_add_neg] using tm.d1
    · exact tm.d2
    · dsimp [B₁]; gcongr
    · dsimp [B₂]; gcongr
  have P0 : 0 < √(m : ℝ) := by
    have hm : 0 < m := by have := U.frame.hm; have := U.frame.ht; omega
    exact Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have tm' := tm.div_input P0
  have rank := f.layerMeans_rank_zero c₀ U.frame hn hA U.hS hC₀ hM2 hM5 U.cen
    tm'.p1 tm'.p2 tm'.b1 (taylor_quad tm'.d1 tm'.d2 tm'.b2)
  have MM_eq :
      MM (IU n m) (OV n m) f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L
        (gd c fun y => p (y / √m)) =
      MM (IU n m) (OV n m) f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L
        (gd (fun x => c x / √m) p) := by
    congr 1
    funext X Y
    simp only [gd, ← sum_div, add_div]
  rw [MM_eq] at rank
  have r0 : 0 ≤ (r : ℝ) := by positivity
  have upper := mul_le_mul_of_nonneg_left (abs_le.mp rank).2 r0
  change (r : ℝ) * chainTestAvg f c p ≤ _ at comp
  unfold chainTestAvg at comp
  dsimp only
  change _ ≤ _ + _ + (r : ℝ) * _
  linarith [upper, comp]

end Last
