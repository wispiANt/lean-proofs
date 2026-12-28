module

public import Joined.HiddenFieldTerminalExchangeEnergy

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 680000 in
/-- The outside exchange sum has the same terminal estimate as
the inside sum, with the outside population and overlap ratio. -/
theorem hidden_field_outside_exchange_energy {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (k l : ℕ) (hl : 0 < l) (hn : l+l ≤ b.N)
    (hd : F.outsideSize ≤ b.N) (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ F.outsideSize ∧ (l : ℝ)/F.outsideSize ≤ ρ)
      (l+F.outsideSize ≤ b.N ∧ ((l : ℝ)/(b.N-F.outsideSize : ℕ))*
        ((F.outsideSize : ℝ)/(b.N-l : ℕ)) ≤ ρ) F.mode)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ F.insideSize) (k+F.insideSize ≤ b.m) F.mode)
    (hF : ∀ X, |F.test X| ≤ 1)
    (hObs : ∀ U ∈ slice b.m k, ∀ V ∈ slice b.N l,
      (F.conditionalRows b (rankPairRow b hm (U,V))).Nonempty) :
    let φ (U : Row b.m) (V : Row b.N) := F.value b (rankPairRow b hm (U,V))
    let K := (2*(l : ℝ)*(((b.N-l : ℕ) : ℝ)+1))*
      ((∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/l)
    (𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l, (hiddenExchangeSum (φ U) V)^2) ≤
      K^2*(F.deviation b)^2 := by
  classical
  intro φ K
  let C : HiddenField a := {F with center := max (-1 : ℝ) (min 1 F.center)}
  let g (V : Row b.N) (U : Row b.m) := C.test (rankPairRow b hm (U,V))-C.center
  let G : HiddenField a := {C with test := fun X => C.test X-C.center, center := 0}
  let ψ (U : Row b.m) (V : Row b.N) :=
    𝔼 B ∈ hiddenPartRows F.mode F.outsideSize V, 𝔼 A ∈ hiddenPartRows F.mode F.insideSize U, g B A
  have hC := hidden_field_center_clamp b F hF
  change (∀ X, |C.test X-C.center| ≤ 2) ∧ C.deviation b ≤ F.deviation b at hC
  have hVal (U : Row b.m) (hU : U ∈ slice b.m k) (V : Row b.N) (hV : V ∈ slice b.N l) :
      ψ U V = φ U V-C.center := by
    have hPop : (C.conditionalRows b (rankPairRow b hm (U,V))).Nonempty := hObs U hU V hV
    have H := hidden_field_value_coordinates b hm G (U,V)
    change G.value b (rankPairRow b hm (U,V)) =
      𝔼 A ∈ hiddenPartRows F.mode F.insideSize U, 𝔼 B ∈ hiddenPartRows F.mode F.outsideSize V, g B A at H
    rw [expect_comm] at H
    exact H.symm.trans (hidden_field_centered_value b C _ hPop)
  have hSwap (p : DistinctLabelPair b.N) (V : Row b.N) (hV : V ∈ slice b.N l) :
      V.map (Equiv.swap p.val.1 p.val.2).toEmbedding ∈ slice b.N l :=
    mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (mem_powersetCard.mp hV).2⟩
  have hSum (U : Row b.m) (hU : U ∈ slice b.m k) (V : Row b.N) (hV : V ∈ slice b.N l) :
      hiddenExchangeSum (φ U) V = hiddenExchangeSum (ψ U) V := by
    unfold hiddenExchangeSum
    apply sum_congr rfl
    intro p _
    rw [hVal U hU _ (hSwap p V hV),hVal U hU V hV]
    ring
  have hT := hidden_product_terminal_exchange_bounds F.mode hl hn hd ρ 2 hρ (by norm_num)
    hO hI g (fun V U => hC.1 _)
  have hDev : (𝔼 V ∈ slice b.N F.outsideSize, 𝔼 U ∈ slice b.m F.insideSize, (g V U)^2) =
      (C.deviation b)^2 := by
    rw [expect_comm]
    exact (hidden_field_deviation_coordinates b hm C).symm
  have hD : (C.deviation b)^2 ≤ (F.deviation b)^2 :=
    pow_le_pow_left₀ (show 0 ≤ C.deviation b from Real.sqrt_nonneg _) hC.2 2
  calc
    _ = (𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l, (hiddenExchangeSum (ψ U) V)^2) :=
      expect_congr rfl fun U hU => expect_congr rfl fun V hV => congrArg (fun x : ℝ => x^2) (hSum U hU V hV)
    _ ≤ K^2*(𝔼 V ∈ slice b.N F.outsideSize, 𝔼 U ∈ slice b.m F.insideSize, (g V U)^2) := hT.1
    _ ≤ _ := by rw [hDev]; exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)

end WindowRanks
