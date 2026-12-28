module

public import Joined.NodeLawCap
public import Joined.NodeTrialDomination

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_design_law_cap {Ω : Type*} {m N n b r : ℕ}
    (s : Finset Ω) (mass : Ω → ℝ) (hmass : ∀ x ∈ s, 0 ≤ mass x)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (I : Row n) (F : Ω → Row n)
    (A : Ω → Row m) (B : Ω → Row N)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (f : Ω → ℤ → Row m → Row N → Bool) (hb : b < q)
    (hrows : 5*b ≤ 3*r) (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N)
    (hvalid : ∀ x ∈ s, NodeTrialSound (σ x) (τ x) I (F x) (modifiedRows I c K h₀ δ ε P D)
      K g L M b (A x) (B x) (f x) ∧ (A x).card = b*K ∧ (B x).card = b*g-(F x).card ∧
      4*(F x).card ≤ b*g) (μ : ℤ → ℝ) :
    let l := -(b:ℤ)*M
    let h := (b:ℤ)*L
    let O x := nodeOrder (σ x) (τ x) I c K g L M q J h₀ δ ε P D
    (∃ ν : Ω → ℤ → ℝ, (∀ x ∈ s, (∀ i ∈ Icc l h, 0 ≤ ν x i) ∧
      (∑ i ∈ Icc l h, ν x i) = 1 ∧ ∀ i ∈ Ioc l h,
        (∑ z ∈ Icc i h, ν x z) ≤ trialAtRank (A x) (B x) i (fun X U => if f x i X U then 1 else 0)) ∧
      ∀ i, μ i = ∑ x ∈ s, mass x * ν x i) →
    ∃ p : Ω → AdjacentRankCap,
      (∑ x ∈ s, mass x * nodeEval (O x) (F x) b (p x) (fun i => (i:ℝ))) =
        (∑ i ∈ Icc l h, (i:ℝ)*μ i) ∧
      ∀ t : ℝ, 1 ≤ t → (∑ x ∈ s, mass x * nodeEval (O x) (F x) b (p x) (fun i => |(i:ℝ)|^t)) ≤
        ∑ i ∈ Icc l h, μ i*|(i:ℝ)|^t := by
  intro l h O hμ
  obtain ⟨ν,hν,he⟩ := hμ
  have hh (x : Ω) (hx : x ∈ s) := by
    obtain ⟨hs,ha,hb',hf⟩ := hvalid x hx
    obtain ⟨hn,hu,hd⟩ := hν x hx
    exact node_law_cap (O x) (F x) b (ν x) hn hu (fun i hi =>
      (hd i hi).trans ((node_trial_domination (σ x) (τ x) I (F x) (A x) (B x) c
        K g L M q J h₀ δ ε P D (f x) hb hs ha hb' hrows hLM hMK hMg hI hO hf).2 i hi))
  haveI : Nonempty AdjacentRankCap := ⟨⟨0,0,by simp⟩⟩
  choose! p hp ht using hh
  refine ⟨p,?_,?_⟩
  · simp only [he,mul_sum]
    rw [sum_comm (s := Icc l h)]
    refine sum_congr rfl fun x hx => ?_
    rw [hp x hx,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · intro t ht'
    simp only [he,sum_mul]
    rw [sum_comm (s := Icc l h)]
    refine sum_le_sum fun x hx => ?_
    refine (mul_le_mul_of_nonneg_left (ht x hx t ht') (hmass x hx)).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring

end Window.Pairs
