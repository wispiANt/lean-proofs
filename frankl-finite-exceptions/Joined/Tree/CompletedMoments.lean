module

public import Joined.Tree.CompletedMerge
public import Joined.Tree.RepairMoment

@[expose] public section

open Finset Window

namespace WindowTree

variable {Ω : Type*}

/-- The centered moment of an adjacent-integer cap mixture about the
specified center. -/
noncomputable def cappedCenteredPower (S : Finset Ω) (w : Ω → ℝ)
    (X : Ω → ℕ) (cap : ℕ) (θ p center : ℝ) : ℝ :=
  (1-θ)*(∑ x ∈ S, w x*|(min (X x) (cap+1) : ℕ)-center|^p) +
    θ*(∑ x ∈ S, w x*|(min (X x) (cap+2) : ℕ)-center|^p)

/-- One common cap attains the repaired target mean and controls
every centered p-norm by that of the unmodified greedy cutoff plus
the p-th-root probability charge from the exceptional repair. -/
theorem completed_chain_moment_cap {n : ℕ} (S : Finset Ω) (w : Ω → ℝ)
    (lo mid hi : ℤ) (hlo : lo < mid) (hhi : mid ≤ hi)
    (pool : Ω → ℤ → Row n) (test : Row n → Prop) [DecidablePred test]
    (greedy : Ω → ℤ) (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1)
    (hclip : ∀ x ∈ S, greedy x ∈ Set.Icc lo hi)
    (hcert : ∀ x ∈ S, test (pool x (greedy x)) ∨ greedy x ≤ mid) :
    let X := fun x => encodeCutoff lo (lastPassing lo hi (fun z => test (pool x z)))
    let G := fun x => encodeCutoff lo (greedy x)
    let Y := fun x => if ¬test (pool x (greedy x)) ∧ ¬test (pool x mid) then 1 else G x
    let fail := ∑ x ∈ S.filter (fun x => ¬test (pool x mid)), w x
    let B := ((encodeCutoff lo hi-1 : ℕ) : ℝ)
    ∃ cap : ℕ, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let m := (1-θ)*(∑ x ∈ S, w x*(min (X x) (cap+1) : ℕ)) +
        θ*(∑ x ∈ S, w x*(min (X x) (cap+2) : ℕ))
      m = (∑ x ∈ S, w x*Y x) ∧
      (∑ x ∈ S, w x*G x) ≤ m+B*fail ∧
      ∀ p : ℝ, 1 ≤ p →
        (cappedCenteredPower S w X cap θ p m)^(1/p) ≤
          centeredPowerNorm S w p (fun x => (G x : ℝ)) + 2*B*fail^(1/p) := by
  intro X G Y fail B
  obtain ⟨cap,θ,hθ,hm,hcost,hconv⟩ := completed_chain_cap S w lo mid hi hlo hhi
    pool test greedy hw hn hclip hcert
  refine ⟨cap,θ,hθ,hm,hcost,?_⟩
  intro p hp
  let m := (1-θ)*(∑ x ∈ S, w x*(min (X x) (cap+1) : ℕ)) +
    θ*(∑ x ∈ S, w x*(min (X x) (cap+2) : ℕ))
  let f (i : ℕ) := |(i : ℝ)-m|^p
  have hconv' := hconv f (centered_power_discrete_convex m p hp)
  have hnonneg : 0 ≤ cappedCenteredPower S w X cap θ p m := by
    unfold cappedCenteredPower
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2)
      (sum_nonneg fun x hx => mul_nonneg (hw x hx) (Real.rpow_nonneg (abs_nonneg _) _)))
      (mul_nonneg hθ.1
        (sum_nonneg fun x hx => mul_nonneg (hw x hx) (Real.rpow_nonneg (abs_nonneg _) _)))
  have hY : (cappedCenteredPower S w X cap θ p m)^(1/p) ≤
      centeredPowerNorm S w p (fun x => (Y x : ℝ)) := by
    unfold centeredPowerNorm weightedPowerNorm
    rw [← hm]
    exact Real.rpow_le_rpow hnonneg hconv' (by positivity)
  have hb (x : Ω) (hx : x ∈ S) : |(Y x : ℝ)-(G x : ℝ)| ≤ B := by
    have hG₀ : 1 ≤ G x := by simp [G,encodeCutoff]
    have hG₁ : G x ≤ encodeCutoff lo hi := by
      dsimp [G,encodeCutoff]
      exact Nat.add_le_add_right (Int.toNat_le_toNat (sub_le_sub_right (hclip x hx).2 lo)) _
    have hB : (B : ℝ) = (encodeCutoff lo hi : ℝ)-1 := by
      dsimp [B]; rw [Nat.cast_sub (by simp [encodeCutoff]),Nat.cast_one]
    rw [hB]
    have hG₀' : (1 : ℝ) ≤ G x := by exact_mod_cast hG₀
    have hG₁' : (G x : ℝ) ≤ encodeCutoff lo hi := by exact_mod_cast hG₁
    by_cases hE : ¬test (pool x (greedy x)) ∧ ¬test (pool x mid)
    · have hYx : Y x = 1 := ite_eq_left hE
      rw [hYx,Nat.cast_one]
      rw [abs_of_nonpos (sub_nonpos.mpr hG₀')]
      linarith only [hG₁']
    · have hYx : Y x = G x := ite_eq_right hE
      rw [hYx,sub_self,abs_zero]
      linarith only [hG₀',hG₁']
  exact hY.trans (exceptional_repair_moment S w (fun x => (G x : ℝ))
    (fun x => (Y x : ℝ)) (fun x => ¬test (pool x mid)) p B hp (Nat.cast_nonneg _) hw hn
    (fun x _ h => by simp [Y, h]) hb)

end WindowTree
