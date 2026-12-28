module

public import Joined.TrialClippedNormalizer
public import Joined.TrialClippedPartition
public import Joined.TrialSplitProfile
public import Joined.TrialStoppedMoment

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_clipped_pair {Γ Ω Δ : Type*}
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (upper : ℤ → ℝ≥0) (hupper : Antitone upper)
    (aggregates : ℤ → Finset Γ) (orders : ℤ → Γ → Finset Ω)
    (stop back : ℤ → Γ → Ω → ℤ) (d : ℤ → Γ → Ω → ℤ → ℝ)
    (drift : ℤ → ℤ → Γ → Ω → ℝ) (H : ℤ → ℤ → ℝ)
    (S A C K : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hC : 0 ≤ C) (hK : 0 < K)
    (P B C₀ C₁ : ℝ) (hP : 0 < P) (hB : 0 ≤ B) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁)
    (law : Finset Δ) (T U : Δ → ℤ) (φ : Δ → ℤ → ℝ)
    (hT : ∀ w ∈ law, T w ∈ Icc l h) (hU : ∀ w ∈ law, U w ∈ Icc l h)
    (ε L₀ C₂ E₀ : ℝ) (hε : 0 ≤ ε) (hL : 1 ≤ L₀) (h₂ : 0 ≤ C₂)
    (hbase : (𝔼 w ∈ law, φ w 0) ≤ E₀) :
    let a := l+l
    let b := h+h
    let I := Ioc l h
    let q (i : ℤ) : ℝ := if i = 0 then 1 else min 1 (A*S^4/(i.natAbs : ℝ)^4)
    let g (z : ℤ) (c : Γ) (x : Ω) (j : ℤ) := decide (j ≤ back z c x)
    let truth (z : ℤ) (c : Γ) := decide (∃ x ∈ orders z c, ∃ i ∈ Icc l h,
      z-i ∈ Icc l h ∧ i ≤ stop z c x ∧ z-i ≤ back z c x)
    let mask (z i : ℤ) (c : Γ) (x : Ω) := decide (i ≤ stop z c x) != decide (i ≤ 0)
    (∀ z ∈ Icc a b, (aggregates z).Nonempty) →
    (∀ z ∈ Icc a b, ∀ c ∈ aggregates z, (orders z c).Nonempty) →
    (∀ z ∈ Icc a b, ∀ c ∈ aggregates z, ∀ x ∈ orders z c,
      stop z c x ∈ Icc l h ∧ back z c x ∈ Icc l h) →
    (∀ z ∈ Icc a b, 2^16 * (𝔼 c ∈ aggregates z, 𝔼 x ∈ orders z c,
      (((stop z c x).natAbs : ℝ)^16 + ((back z c x).natAbs : ℝ)^16)) ≤ A^4*S^16) →
    (∀ z ∈ Icc a b, (𝔼 c ∈ aggregates z, if truth z c then (1 : ℝ) else 0) ≤ upper z) →
    (∀ z ∈ Icc a b, ∀ i ∈ I, (𝔼 c ∈ aggregates z, 𝔼 x ∈ orders z c, drift z i c x ^ 4) ≤ (C/K)^4) →
    (∀ z ∈ Icc a b, ∀ i ∈ I, ∀ c ∈ aggregates z,
      (𝔼 x ∈ orders z c, cutoffDifference (stop z c x) i * (d z c x i - d z c x (i-1))) =
      (𝔼 x ∈ orders z c, if mask z i c x then drift z i c x else 0)) →
    (∀ z ∈ Icc a b, (𝔼 c ∈ aggregates z, ((𝔼 x ∈ orders z c, d z c x 0)-1)^2) ≤
      (C₂ * (S/K + (ε + (1 + z.natAbs)/K)*S/P))^2) →
    let mass (z : ℤ) (c : Γ) (x : Ω) := d z c x (stop z c x)
    let pass (z : ℤ) (c : Γ) (x : Ω) := g z c x (z-stop z c x)
    let p (z : ℤ) (c : Γ) :=
      ∑ x ∈ orders z c, if pass z c x then trialMass (orders z c) (mass z c) x else 0
    let gain := ∑ z ∈ Icc a b, 𝔼 c ∈ aggregates z, p z c * (1 - p z c)
    (∀ z ∈ Icc a b, ∀ c ∈ aggregates z, ∀ x ∈ orders z c, 0 ≤ mass z c x ∧ mass z c x ≤ L₀) →
    let E (z : ℤ) (F : Γ → Ω → ℝ) := 𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, F a x
    let F (z i : ℤ) (a : Γ) (x : Ω) := cutoffDifference (stop z a x) i
    let L (z j : ℤ) (a : Γ) (x : Ω) := centeredSurvival (g z a x) j
    let X (i : ℤ) := E i (fun a x => F i i a x * d i a x i)
    let Y (j : ℤ) := E j (fun a x => d j a x 0 * L j j a x)
    let W (z i j : ℤ) := E z (fun a x => F z i a x * (d z a x i * L z j a x))
    let V (z i j : ℤ) := E z (fun a x => F z i a x * (d z a x (i-1) * L z j a x))
    (∀ i ∈ I, ∀ j ∈ I, |V (i+j-1) i j - H i j| ≤
      C₀ / K * (q i ^ 2 * q j ^ 2) + C₁ / K * (q i * q j)) →
    let D (w : Δ) (i : ℤ) := φ w i - φ w (i-1)
    (∀ i ∈ I, |X i - (𝔼 w ∈ law, cutoffDifference (T w) i * D w i)| ≤
      B * (i.natAbs * q i / K)) →
    (∀ j ∈ I, |Y j - (𝔼 w ∈ law, cutoffDifference (U w) j * D w j)| ≤
      B * (j.natAbs * q j / K)) →
    (∀ i ∈ I, ∀ j ∈ I, |W (i+j) i j - H i j -
      (𝔼 w ∈ law, cutoffDifference (T w) i * cutoffDifference (U w) j *
        (D w (i+j) - D w (i+j-1)))| ≤
      B * (((i.natAbs : ℝ) + j.natAbs) * q i * q j / (K * P))) →
    ∃ μ : ℤ → ℝ,
      (∀ i ∈ Icc a b, 0 ≤ μ i) ∧ (∑ i ∈ Icc a b, μ i) = 1 ∧
      (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) ≤ upper z) ∧
      (∀ h : ℝ, 0 ≤ h → h ≤ 3 →
        (∑ i ∈ Icc a b, μ i * |(i : ℝ)|^h) ≤ (192*(4*L₀*A))^(h/3)*S^h) ∧
      (𝔼 w ∈ law, φ w (T w + U w)) + gain -
        128*A*L₀*(C₂+64*A*C)*(S^2/K + ε*S^2/P + S^3/(K*P)) -
        (64*A*C*S^2/K + (C₀+C₁)*(64*A)^2*S^2/K +
          2*B*(64*A)*S^2/K + 2*B*(64*A)^2*S^3/(K*P) + E₀) ≤
        ∑ i ∈ Icc a b, (i : ℝ) * μ i := by
  intro a b I q g truth mask hagg ho hclip hmom ht hd hr hcenter
  intro mass pass p gain hm E F L X Y W V hv D hx hy hw
  obtain ⟨hq,hM,hprof⟩ := trial_split_profile (Γ := Γ) (Ω := Ω) S A hS hA
  have bound (z) (hz : z ∈ Icc a b) := hprof _ _ (stop z) (back z)
    (hagg z hz) (ho z hz) (hmom z hz)
  have hfront (z) (hz : z ∈ Icc a b) (i : ℤ) :
      (𝔼 c ∈ aggregates z, 𝔼 x ∈ orders z c, |cutoffDifference (stop z c x) i|) ≤ q i ^ 4 :=
    bound z hz i (stop z) (by simp)
  have hI : I ⊆ Icc a b := by
    intro i hi
    simp only [I,a,b,mem_Ioc,mem_Icc] at hi ⊢
    omega
  have hzsum (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      i+j ∈ Icc a b ∧ i+j-1 ∈ Icc a b := by
    simp only [I,a,b,mem_Ioc,mem_Icc] at hi hj ⊢
    omega
  have ha : a ≤ 0 := add_nonpos hl hl
  have hb : 0 ≤ b := add_nonneg hh hh
  have ha' : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl,ha.trans hb⟩
  refine trial_stopped_mean_and_moment a b ha hb upper hupper I I hI hI aggregates orders
    stop g d (fun z hz c hc x hx => clipped_support hl hh (hclip z hz c hc x hx).1)
    (fun z hz c hc x hx => clipped_survival hl hh (hclip z hz c hc x hx).2)
    drift mask S A C K q q hS hA hC hK (fun i _ => hq i) (fun i _ => hM i) ho
    (fun z hz i hi _ => hd z hz i hi) ?_ P B C₀ C₁ hP hB h₀ h₁
    (fun i _ => hq i) (fun i _ => hM i) (fun i hi j hj => (hzsum i hi j hj).1)
    (fun i hi j hj => (hzsum i hi j hj).2) H law T U φ
    (fun w h => clipped_support hl hh (hT w h)) (fun w h => clipped_support hl hh (hU w h))
    truth hagg ht ε L₀ (C₂+64*A*C) E₀ hε hL (by positivity) hbase q
    (fun i _ => hq i) (fun i _ => hM i) hm ?_ ?_ ?_ ?_ ?_ hv hx hy hw
  · intro z hz i _ _
    simpa only [mask,deviation_indicator] using hfront z hz i
  · intro z hz c hc x hxo hp
    obtain ⟨hf,hb'⟩ := hclip z hz c hc x hxo
    exact decide_eq_true ⟨x,hxo,(trial_clipped_partition l h z _ _ hf hb'
      (mem_Icc.mp hz).1).mp (of_decide_eq_true hp)⟩
  · intro c hc x hxo
    obtain ⟨hf,hb'⟩ := hclip a ha' c hc x hxo
    simp only [mem_Icc] at hf hb'
    exact decide_eq_true (show a-stop a c x ≤ back a c x by change l+l-stop a c x ≤ back a c x; omega)
  · intro z hz
    have ht' := trial_clipped_normalizer l h hl hh (aggregates z) (orders z) (stop z)
      (d z) (drift z) S A K C (C₂ * (S/K + (ε + (1 + z.natAbs)/K)*S/P)) q
      hS hA hK hC (by positivity) hq hM (ho z hz)
      (fun c hc x hxo => (hclip z hz c hc x hxo).1) (hfront z hz) (hd z hz)
      (hcenter z hz) (hr z hz)
    refine ht'.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [add_mul C₂, mul_div_assoc (64*A*C)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_add_of_nonneg_right (by positivity)
  · intro z hz
    have hs := bound z hz z (fun c x => stop z c x + back z c x) (by simp)
    simpa only [pass,g,decide_eq_true_eq,cutoffDifference,sub_le_iff_le_add,add_comm] using hs
  · intro z hz i hi _
    exact expect_congr rfl (hr z hz i hi)

end Window.Pairs
