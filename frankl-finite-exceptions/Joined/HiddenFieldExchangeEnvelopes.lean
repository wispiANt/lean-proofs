module

public import Joined.HiddenFieldTerminalExchangeEnergy
public import Joined.HiddenRectangleTerminalTransfer

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 650000 in
/-- The actual two exchange envelopes are controlled in L² over
all observations in the rectangle, with the terminal bound given
by the centered hidden input. -/
theorem hidden_field_exchange_envelopes {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (k l N M : ℕ) (hk : 0 < k+N) (hn : (k+N)+(k+N) ≤ b.m)
    (hl : l+M ≤ b.N) (hd : F.insideSize ≤ b.m)
    (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+N ≤ F.insideSize ∧ ((k+N : ℕ) : ℝ)/F.insideSize ≤ ρ)
      (k+N+F.insideSize ≤ b.m ∧ ((((k+N : ℕ) : ℝ))/(b.m-F.insideSize : ℕ))*
        ((F.insideSize : ℝ)/(b.m-(k+N) : ℕ)) ≤ ρ) F.mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l+M ≤ F.outsideSize) (l+M+F.outsideSize ≤ b.N) F.mode)
    (hF : ∀ X, |F.test X| ≤ 1)
    (hObs : ∀ U ∈ slice b.m (k+N), ∀ V ∈ slice b.N (l+M),
      (F.conditionalRows b (rankPairRow b hm (U,V))).Nonempty) :
    let φ (V : Row b.N) (U : Row b.m) := F.value b (rankPairRow b hm (U,V))
    let C := (2*((k+N : ℕ) : ℝ)*(((b.m-(k+N) : ℕ) : ℝ)+1))*
      ((∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/((k+N : ℕ) : ℝ))
    let Δ (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :=
      (range (N+1)).sup' nonempty_range_add_one (fun i =>
        (range (M+1)).sup' nonempty_range_add_one (fun j =>
          |hiddenExchangeSum (φ (orderedPrefix q (l+j))) (orderedPrefix p (k+i))|))
    let Γ (p : Equiv.Perm (Fin b.m)) (q : Equiv.Perm (Fin b.N)) :=
      (range (N+1)).sup' nonempty_range_add_one (fun i =>
        (range (M+1)).sup' nonempty_range_add_one (fun j =>
          hiddenExchangeSquares (φ (orderedPrefix q (l+j))) (orderedPrefix p (k+i))))
    Real.sqrt (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N), (Δ p q)^2) ≤
      4*C*F.deviation b ∧
    Real.sqrt (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N), (Γ p q)^2) ≤
      48*C*F.deviation b := by
  classical
  intro φ C Δ Γ
  let g (U : Row b.m) (V : Row b.N) := F.test (rankPairRow b hm (U,V))
  have hf (V : Row b.N) : φ V =
      fun U => 𝔼 A ∈ hiddenPartRows F.mode F.insideSize U,
        𝔼 B ∈ hiddenPartRows F.mode F.outsideSize V, g A B :=
    funext (fun U => hidden_field_value_coordinates b hm F (U,V))
  have hI' : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+N ≤ F.insideSize) (k+N+F.insideSize ≤ b.m) F.mode := by
    generalize F.mode = m at hI ⊢
    cases m <;> exact hI.1
  have hM : k+N ≤ b.m := by omega
  have hC₀ : 0 ≤ C := by
    have H : 0 ≤ ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j := tsum_nonneg fun _ => by positivity
    unfold C
    positivity
  have hDev : 0 ≤ F.deviation b := Real.sqrt_nonneg _
  have hRect := hidden_exchange_rectangle_from_terminal F.mode k l N M hM hl hI' hO g
  have hTerm := hidden_field_terminal_exchange_energy b hm F (k+N) (l+M) hk hn hd ρ hρ hI hO hF hObs
  have hAvg (A : Row b.N → Row b.m → ℝ) :
      (𝔼 p : Equiv.Perm (Fin b.m), 𝔼 q : Equiv.Perm (Fin b.N),
        A (orderedPrefix q (l+M)) (orderedPrefix p (k+N))) =
        𝔼 V ∈ slice b.N (l+M), 𝔼 U ∈ slice b.m (k+N), A V U := by
    have e₀ (p : Equiv.Perm (Fin b.m)) :
        (𝔼 q : Equiv.Perm (Fin b.N), A (orderedPrefix q (l+M)) (orderedPrefix p (k+N))) =
        𝔼 V ∈ slice b.N (l+M), A V (orderedPrefix p (k+N)) :=
      uniform_order_prefix hl (fun V => A V (orderedPrefix p (k+N)))
    simp only [e₀]
    rw [uniform_order_prefix hM (fun U => 𝔼 V ∈ slice b.N (l+M), A V U),expect_comm]
  constructor
  · have H := hRect (fun p q i j =>
      |hiddenExchangeSum (φ (orderedPrefix q (l+j))) (orderedPrefix p (k+i))|)
      (Or.inl (by simp only [hf]))
    refine H.trans ?_
    rw [hAvg (fun V U => (|hiddenExchangeSum (φ V) U|)^2)]
    simp only [sq_abs]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTerm.1) (by norm_num)).trans_eq ?_
    rw [← mul_pow,Real.sqrt_sq (mul_nonneg hC₀ hDev)]
    ring
  · have H := hRect (fun p q i j =>
      hiddenExchangeSquares (φ (orderedPrefix q (l+j))) (orderedPrefix p (k+i)))
      (Or.inr (by simp only [hf]))
    refine H.trans ?_
    rw [hAvg (fun V U => (hiddenExchangeSquares (φ V) U)^2)]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTerm.2) (by norm_num)).trans_eq ?_
    rw [← mul_pow,Real.sqrt_sq (mul_nonneg (by positivity : 0 ≤ 12*C) hDev)]
    ring

end WindowRanks
