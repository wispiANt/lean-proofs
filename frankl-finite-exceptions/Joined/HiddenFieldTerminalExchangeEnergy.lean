module

public import Joined.HiddenFieldCentering
public import Joined.HiddenProductTerminalExchange

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 600000 in
/-- The actual terminal swap energies depend on the prescribed
hidden deviation even when the center in the input is arbitrary.
Clamping it into the bounded test range affects no exchange. -/
theorem hidden_field_terminal_exchange_energy {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (k l : ℕ) (hk : 0 < k) (hn : k+k ≤ b.m)
    (hd : F.insideSize ≤ b.m)
    (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ F.insideSize ∧ (k : ℝ)/F.insideSize ≤ ρ)
      (k+F.insideSize ≤ b.m ∧ ((k : ℝ)/(b.m-F.insideSize : ℕ))*
        ((F.insideSize : ℝ)/(b.m-k : ℕ)) ≤ ρ) F.mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ F.outsideSize) (l+F.outsideSize ≤ b.N) F.mode)
    (hF : ∀ X, |F.test X| ≤ 1)
    (hObs : ∀ U ∈ slice b.m k, ∀ V ∈ slice b.N l,
      (F.conditionalRows b (rankPairRow b hm (U,V))).Nonempty) :
    let φ (V : Row b.N) (U : Row b.m) := F.value b (rankPairRow b hm (U,V))
    let K := (2*(k : ℝ)*(((b.m-k : ℕ) : ℝ)+1))*
      ((∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/k)
    (𝔼 V ∈ slice b.N l, 𝔼 U ∈ slice b.m k, (hiddenExchangeSum (φ V) U)^2) ≤
      K^2*(F.deviation b)^2 ∧
    (𝔼 V ∈ slice b.N l, 𝔼 U ∈ slice b.m k, (hiddenExchangeSquares (φ V) U)^2) ≤
      (12*K)^2*(F.deviation b)^2 := by
  classical
  intro φ K
  let C : HiddenField a := {F with center := max (-1 : ℝ) (min 1 F.center)}
  let g (U : Row b.m) (V : Row b.N) := C.test (rankPairRow b hm (U,V))-C.center
  let G : HiddenField a := {C with test := fun X => C.test X-C.center, center := 0}
  let ψ (V : Row b.N) (U : Row b.m) :=
    𝔼 A ∈ hiddenPartRows F.mode F.insideSize U, 𝔼 B ∈ hiddenPartRows F.mode F.outsideSize V, g A B
  have hC := hidden_field_center_clamp b F hF
  change (∀ X, |C.test X-C.center| ≤ 2) ∧ C.deviation b ≤ F.deviation b at hC
  have hInput (U : Row b.m) (V : Row b.N) : |g U V| ≤ 2 := hC.1 _
  have hVal (U : Row b.m) (hU : U ∈ slice b.m k) (V : Row b.N) (hV : V ∈ slice b.N l) :
      ψ V U = φ V U-C.center := by
    have hPop : (C.conditionalRows b (rankPairRow b hm (U,V))).Nonempty := hObs U hU V hV
    have H : G.value b (rankPairRow b hm (U,V)) = ψ V U :=
      hidden_field_value_coordinates b hm G (U,V)
    exact H.symm.trans (hidden_field_centered_value b C _ hPop)
  have hSwap (p : DistinctLabelPair b.m) (U : Row b.m) (hU : U ∈ slice b.m k) :
        U.map (Equiv.swap p.val.1 p.val.2).toEmbedding ∈ slice b.m k :=
    mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (mem_powersetCard.mp hU).2⟩
  have hInc (V : Row b.N) (hV : V ∈ slice b.N l) (U : Row b.m) (hU : U ∈ slice b.m k)
      (p : DistinctLabelPair b.m) :
      ψ V (U.map (Equiv.swap p.val.1 p.val.2).toEmbedding)-ψ V U =
        φ V (U.map (Equiv.swap p.val.1 p.val.2).toEmbedding)-φ V U := by
    rw [hVal _ (hSwap p U hU) V hV,hVal U hU V hV]
    ring
  have hSum (V : Row b.N) (hV : V ∈ slice b.N l) (U : Row b.m) (hU : U ∈ slice b.m k) :
      hiddenExchangeSum (φ V) U = hiddenExchangeSum (ψ V) U := by
    unfold hiddenExchangeSum
    exact sum_congr rfl (fun p _ => (hInc V hV U hU p).symm)
  have hSquare (V : Row b.N) (hV : V ∈ slice b.N l) (U : Row b.m) (hU : U ∈ slice b.m k) :
      hiddenExchangeSquares (φ V) U = hiddenExchangeSquares (ψ V) U := by
    unfold hiddenExchangeSquares
    exact sum_congr rfl (fun p _ => congrArg (fun x : ℝ => x^2) (hInc V hV U hU p).symm)
  have hT := hidden_product_terminal_exchange_bounds F.mode hk hn hd ρ 2 hρ (by norm_num) hI hO g hInput
  have hDev : (𝔼 U ∈ slice b.m F.insideSize, 𝔼 V ∈ slice b.N F.outsideSize, (g U V)^2) =
      (C.deviation b)^2 := (hidden_field_deviation_coordinates b hm C).symm
  have hD : (C.deviation b)^2 ≤ (F.deviation b)^2 :=
    pow_le_pow_left₀ (show 0 ≤ C.deviation b from Real.sqrt_nonneg _) hC.2 2
  constructor
  · calc
      _ = (𝔼 V ∈ slice b.N l, 𝔼 U ∈ slice b.m k, (hiddenExchangeSum (ψ V) U)^2) :=
        expect_congr rfl fun V hV => expect_congr rfl fun U hU =>
          congrArg (fun x : ℝ => x^2) (hSum V hV U hU)
      _ ≤ K^2*(𝔼 U ∈ slice b.m F.insideSize, 𝔼 V ∈ slice b.N F.outsideSize, (g U V)^2) := hT.1
      _ ≤ _ := by rw [hDev]; exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)
  · calc
      _ = (𝔼 V ∈ slice b.N l, 𝔼 U ∈ slice b.m k, (hiddenExchangeSquares (ψ V) U)^2) :=
        expect_congr rfl fun V hV => expect_congr rfl fun U hU =>
          congrArg (fun x : ℝ => x^2) (hSquare V hV U hU)
      _ ≤ (12*K)^2*(𝔼 U ∈ slice b.m F.insideSize, 𝔼 V ∈ slice b.N F.outsideSize, (g U V)^2) := by
        norm_num only [show (6 : ℝ)*2 = 12 by norm_num] at hT
        exact hT.2
      _ ≤ _ := by rw [hDev]; exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)

end WindowRanks
