module

public import Joined.ActualFieldStepBudget
public import Joined.HiddenFieldExchangeEnvelopes
public import Joined.RoundingFieldBoxGeometry
public import Joined.RoundingPartGeometry
public import Joined.RoundingUniformBudgetNorms

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 900000 in
/-- The actual summed field has uniform backward-history drift and
raw square envelopes, with L² budgets controlled by its centered
hidden input sum and both corrected population margins. -/
theorem rounding_actual_uniform_controls {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {J : Type*} [Fintype J] (F : J → HiddenField a)
    (W : ℕ) (R c c₁ : ℝ) (hc : 0 < c) (hc₁ : 0 < c₁) (hR : (W : ℝ) ≤ R)
    (hGap : c₁*(b.K : ℝ) ≤ b.g) (hK : 0 < b.K) (hg : 0 < b.g)
    (hW : 2*W ≤ b.K ∧ 2*W ≤ b.g)
    (hI : 2*(b.K+W) ≤ b.m) (hO : 2*(b.g+W) ≤ b.N)
    (hMargin : 2 ≤ c*(b.K : ℝ) ∧ 2 ≤ c*(b.g : ℝ))
    (hF : ∀ j X, |(F j).test X| ≤ 1)
    (hField : ∀ j (X : Row a.n),
      |(prefixCount b.m X : ℝ)-b.K| ≤ R →
      |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R →
      ((F j).conditionalRows b X).Nonempty ∧ HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.K : ℝ) ≤ ((F j).insideSize : ℝ)-prefixCount b.m X ∧
          c*(b.g : ℝ) ≤ ((F j).outsideSize : ℝ)-(X.card-prefixCount b.m X : ℕ))
        (c*(b.K : ℝ) ≤ (b.m : ℝ)-prefixCount b.m X-(F j).insideSize ∧
          c*(b.g : ℝ) ≤ (b.N : ℝ)-(X.card-prefixCount b.m X : ℕ)-(F j).outsideSize) (F j).mode) :
    let value (X : Row a.n) := ∑ j, (F j).value b X
    let E := ∑ j, (F j).deviation b
    let A := 192*(∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (1/(1+c/2)))^j)
    ∃ B Γ : ChainOrders b → ℝ,
    Real.sqrt (𝔼 o : ChainOrders b, (B o)^2) ≤ 2*A*E/b.K ∧
    Real.sqrt (𝔼 o : ChainOrders b, (Γ o)^2) ≤ (Fintype.card J : ℝ)*
      (4*A*E/b.K+2*(Fintype.card J : ℝ)/(c*c₁*(b.K : ℝ))) ∧
    ∀ i : ℤ, -(W : ℤ) < i → i ≤ W → ∀ p : ChainOrders b,
      |finiteHistoryAverage (fun _ => 1)
        (fun o => value ((chainOfOrders o).row (i-1))-value ((chainOfOrders o).row i))
        (backwardChainHistory i) p| ≤ B p ∧
      finiteHistoryAverage (fun _ => 1)
        (fun o => (value ((chainOfOrders o).row (i-1))-value ((chainOfOrders o).row i))^2)
        (backwardChainHistory i) p ≤ Γ p := by
  classical
  intro value E A
  let n := b.m
  let m := b.N
  let k := b.K-W
  let l := b.g-W
  let N := 2*W
  let ρ := 1/(1+c/2)
  let z := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j
  have hz : 0 ≤ z := tsum_nonneg fun _ => by positivity
  have hρ : ρ ∈ Set.Ico 0 1 :=
    ⟨by positivity,(div_lt_one (by positivity : 0 < 1+c/2)).mpr (by linarith)⟩
  have hEndI : k+N = b.K+W := by dsimp [k,N]; omega
  have hEndO : l+N = b.g+W := by dsimp [l,N]; omega
  have hI' : k+N ≤ n := by rw [hEndI]; change b.K+W ≤ b.m; omega
  have hO' : l+N ≤ m := by rw [hEndO]; change b.g+W ≤ b.N; omega
  have hPlus : 0 < k+N := by rw [hEndI]; omega
  have hnI : (k+N)+(k+N) ≤ n := by rw [hEndI]; change _ ≤ b.m; omega
  have hBox (j : J) :=
    rounding_field_box_geometry b hm (F j) W R c hR (by omega)
      (by omega) (by omega) (hField j)
  have hTerminal (j : J) := (hBox j).2 (k+N) (l+N) (by omega) (by rw [hEndI])
    (by omega) (by rw [hEndO])
  have hPartI (j : J) :
      HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.K : ℝ) ≤ ((F j).insideSize : ℝ)-(b.K+W : ℕ))
        (c*(b.K : ℝ) ≤ (n : ℝ)-(b.K+W : ℕ)-(F j).insideSize) (F j).mode := by
    have H := (hTerminal j).2
    rw [hEndI,hEndO] at H
    generalize (F j).mode = mode at H ⊢
    cases mode <;> exact H.1
  have hPartO (j : J) :
      HiddenFieldMode.rec (motive := fun _ => Prop)
        (c*(b.g : ℝ) ≤ ((F j).outsideSize : ℝ)-(b.g+W : ℕ))
        (c*(b.g : ℝ) ≤ (m : ℝ)-(b.g+W : ℕ)-(F j).outsideSize) (F j).mode := by
    have H := (hTerminal j).2
    rw [hEndI,hEndO] at H
    generalize (F j).mode = mode at H ⊢
    cases mode <;> exact H.2
  have hGeomI (j : J) :=
    rounding_part_terminal_geometry n b.K W (F j).insideSize c hc hK (by omega) hI
      (hBox j).1.1 hMargin.1 (F j).mode (hPartI j)
  have hGeomO (j : J) :=
    rounding_part_terminal_geometry m b.g W (F j).outsideSize c hc hg (by omega) hO
      (hBox j).1.2 hMargin.2 (F j).mode (hPartO j)
  let φ (j : J) (V : Row m) (U : Row n) := (F j).value b (rankPairRow b hm (U,V))
  let Δ (j : J) (o : ChainOrders b) :=
    (range (N+1)).sup' nonempty_range_add_one (fun i =>
      (range (N+1)).sup' nonempty_range_add_one (fun t =>
        |hiddenExchangeSum (φ j (orderedPrefix o.2 (l+t))) (orderedPrefix o.1 (k+i))|))
  let Γ (j : J) (o : ChainOrders b) :=
    (range (N+1)).sup' nonempty_range_add_one (fun i =>
      (range (N+1)).sup' nonempty_range_add_one (fun t =>
        hiddenExchangeSquares (φ j (orderedPrefix o.2 (l+t))) (orderedPrefix o.1 (k+i))))
  have hn₀ : 0 < n := by have hh := hnI; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hDen : ((k+N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hPlus.ne'
  let C := (2*((k+N : ℕ) : ℝ)*(((n-(k+N) : ℕ) : ℝ)+1))*(z/((k+N : ℕ) : ℝ))
  have hCeq : C = (2*((n-(k+N) : ℕ) : ℝ)+2)*z := by unfold C; field_simp <;> ring
  have hC₀ : 0 ≤ C := by rw [hCeq]; positivity
  have hC' : C ≤ 4*(n : ℝ)*z := by
    rw [hCeq]
    apply mul_le_mul_of_nonneg_right _ hz
    have H : ((n-(k+N) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
    have H' : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
    linarith only [H,H']
  have hRect (j : J) :=
    hidden_field_exchange_envelopes b hm (F j) k l N N hPlus hnI hO' (hBox j).1.1 ρ hρ
      (by rw [hEndI]; exact (hGeomI j).2.1)
      (by
        rw [hEndO]
        have H := (hGeomO j).2.1
        generalize (F j).mode = mode at H ⊢
        cases mode <;> exact H.1)
      (hF j) (hTerminal j).1
  have hΔ (j : J) : Real.sqrt (𝔼 o : ChainOrders b, (Δ j o)^2) ≤ A*(n : ℝ)*(F j).deviation b := by
    rw [← univ_product_univ,expect_product]
    have H : Real.sqrt (𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m), (Δ j (p,q))^2) ≤
        4*C*(F j).deviation b := (hRect j).1
    refine H.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    change 4*C ≤ 192*z*(n : ℝ)
    nlinarith only [hC',hC₀,mul_nonneg hnR.le hz]
  have hΓ (j : J) : Real.sqrt (𝔼 o : ChainOrders b, (Γ j o)^2) ≤ A*(n : ℝ)*(F j).deviation b := by
    rw [← univ_product_univ,expect_product]
    have H : Real.sqrt (𝔼 p : Equiv.Perm (Fin n), 𝔼 q : Equiv.Perm (Fin m), (Γ j (p,q))^2) ≤
        48*C*(F j).deviation b := (hRect j).2
    refine H.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    change 48*C ≤ 192*z*(n : ℝ)
    nlinarith only [hC']
  let D := ((b.K : ℝ)/2)*(n : ℝ)
  let η := c*c₁*(b.K : ℝ)
  have hD : 0 < D := by
    have hh : (0 : ℝ) < b.K := by exact_mod_cast hK
    unfold D
    positivity
  have hη : 0 < η := by
    have hh : (0 : ℝ) < b.K := by exact_mod_cast hK
    unfold η
    positivity
  have hNorm := rounding_uniform_budget_norms Δ Γ (fun j => (F j).deviation b) n ((b.K : ℝ)/2)
    (2*c*c₁) A hnR (div_pos (by exact_mod_cast hK) (by norm_num))
    (by positivity) (by change 0 ≤ 192*z; positivity) hΔ hΓ
  let B (o : ChainOrders b) := (∑ j, Δ j o)/D
  let Q (o : ChainOrders b) := (Fintype.card J : ℝ)*
    (2*(∑ j, Γ j o)/D+2*(Fintype.card J : ℝ)/η)
  have hB : Real.sqrt (𝔼 o : ChainOrders b, (B o)^2) ≤ 2*A*E/b.K := by
    refine hNorm.1.trans_eq ?_
    unfold E
    ring
  have hQ : Real.sqrt (𝔼 o : ChainOrders b, (Q o)^2) ≤ (Fintype.card J : ℝ)*
      (4*A*E/b.K+2*(Fintype.card J : ℝ)/(c*c₁*(b.K : ℝ))) := by
    have hEta : (2*c*c₁)*((b.K : ℝ)/2) = η := by unfold η; ring
    have H := hNorm.2
    dsimp only at H
    rw [hEta] at H
    exact H.trans_eq (by unfold E η; ring)
  refine ⟨B,Q,hB,hQ,?_⟩
  intro i hi hj p
  let s := ((b.K : ℤ)+i).toNat
  let t := ((b.g : ℤ)-i).toNat
  have hs₁ : k ≤ s := by dsimp [k,s]; omega
  have ht₁ : l ≤ t := by dsimp [l,t]; omega
  have hs₂ : s ≤ k+N := by rw [hEndI]; dsimp [s]; omega
  have ht₂ : t ≤ l+N := by rw [hEndO]; dsimp [t]; omega
  have hs : s ≤ n := hs₂.trans hI'
  have ht : t ≤ m := ht₂.trans hO'
  have hObsI (j : J) := (hGeomI j).2.2 s (by rwa [← hEndI])
  have hObsO (j : J) := (hGeomO j).2.2 t (by rwa [← hEndO])
  have Uc : (orderedPrefix p.1 s).card = s := prefix_permutation_card p.1 hs
  have Vc : (orderedPrefix p.2 t).card = t := prefix_permutation_card p.2 ht
  have hDen' : D ≤ 2*((orderedPrefix p.1 s).card : ℝ)*(((orderedPrefix p.1 s)ᶜ).card+1 : ℝ) := by
    rw [card_compl,Fintype.card_fin,Uc,Nat.cast_sub hs]
    have hsL : (b.K : ℝ)/2 ≤ s := by
      have hss : b.K ≤ 2*s := by dsimp [s]; omega
      have H : (b.K : ℝ) ≤ 2*(s : ℝ) := by exact_mod_cast hss
      linarith
    have hsU : 2*(s : ℝ) ≤ n := by
      exact_mod_cast (show 2*s ≤ n by omega)
    have hN' : (n : ℝ)/2 ≤ (n : ℝ)-s+1 := by linarith
    have H := mul_le_mul (show (b.K : ℝ) ≤ 2*(s : ℝ) by linarith) hN'
      (by positivity : 0 ≤ (n : ℝ)/2) (by positivity : 0 ≤ 2*(s : ℝ))
    unfold D
    nlinarith only [H]
  have hOut (j : J) :
      η ≤ HiddenFieldMode.rec (motive := fun _ => ℝ)
        (((F j).outsideSize-(orderedPrefix p.2 t).card : ℕ) : ℝ)
        ((m-(orderedPrefix p.2 t).card-(F j).outsideSize : ℕ) : ℝ) (F j).mode := by
    rw [Vc]
    have H := (mul_le_mul_of_nonneg_left hGap hc.le)
    have hLocal := hObsO j
    generalize (F j).mode = mode at hLocal ⊢
    cases mode <;> exact (show η ≤ c*(b.g : ℝ) by unfold η; nlinarith only [H]).trans hLocal.2
  have hDom (j : J) :
      |hiddenExchangeSum (φ j (orderedPrefix p.2 t)) (orderedPrefix p.1 s)| ≤ Δ j p ∧
      hiddenExchangeSquares (φ j (orderedPrefix p.2 t)) (orderedPrefix p.1 s) ≤ Γ j p := by
    have heS : s = k+(s-k) := by omega
    have heT : t = l+(t-l) := by omega
    have hS : s-k ∈ range (N+1) := mem_range.mpr (by omega)
    have hT : t-l ∈ range (N+1) := mem_range.mpr (by omega)
    constructor <;> nth_rw 1 [heS,heT]
    · unfold Δ
      exact (le_sup' (fun t => |hiddenExchangeSum (φ j (orderedPrefix p.2 (l+t)))
        (orderedPrefix p.1 (k+(s-k)))|) hT).trans
          (le_sup' (fun i => (range (N+1)).sup' nonempty_range_add_one (fun t =>
            |hiddenExchangeSum (φ j (orderedPrefix p.2 (l+t))) (orderedPrefix p.1 (k+i))|)) hS)
    · unfold Γ
      exact (le_sup' (fun t => hiddenExchangeSquares (φ j (orderedPrefix p.2 (l+t)))
        (orderedPrefix p.1 (k+(s-k)))) hT).trans
          (le_sup' (fun i => (range (N+1)).sup' nonempty_range_add_one (fun t =>
            hiddenExchangeSquares (φ j (orderedPrefix p.2 (l+t))) (orderedPrefix p.1 (k+i)))) hS)
  exact chain_hidden_sum_backward_step_budget hm F i (by omega) (by have := hs; omega)
    (by omega) (by have := ht; omega)
    (fun j => by
      have H := hObsI j
      generalize (F j).mode = mode at H ⊢
      cases mode <;> have Hi := H.1 <;> dsimp only [HiddenFieldMode.rec] at Hi ⊢ <;> omega)
    (fun j => by
      have H := hObsO j
      generalize (F j).mode = mode at H ⊢
      cases mode <;> exact H.1)
    hF (fun j => (hBox j).1.2) p (fun j => Δ j p) (fun j => Γ j p) D η hD hη
    hDen' hOut (fun j => (hDom j).1) (fun j => (hDom j).2)

end WindowRanks
