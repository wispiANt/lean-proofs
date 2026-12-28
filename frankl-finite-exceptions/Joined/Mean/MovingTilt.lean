module

public import Joined.NodeBiasLeaf

@[expose] public section

open Finset Window WindowTree Window.Pairs
open scoped NNReal BigOperators

namespace WindowMean

theorem modifiedRows_scale {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K : ℕ) (h₀ δ ε P : ℝ)
    (D : Family n) {s : ℝ} (hs : s ≠ 0) :
    modifiedRows I c K h₀ (s*δ) (s*ε) (P/s) D = modifiedRows I c K h₀ δ ε P D := by
  have h₁ : s*δ*(P/s) = δ*P := by field_simp
  have h₂ : -(s*ε)*(P/s) = -ε*P := by field_simp
  unfold modifiedRows
  simp only [h₁,h₂]

theorem nodeOrder_scale {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n) {s : ℝ} (hs : s ≠ 0) :
    nodeOrder σ τ I c K g L M q J h₀ (s*δ) (s*ε) (P/s) D =
      nodeOrder σ τ I c K g L M q J h₀ δ ε P D := by
  have h₁ : s*δ*(P/s) = δ*P := by field_simp
  have h₂ : -(s*ε)*(P/s) = -ε*P := by field_simp
  have h₃ (j : ℕ) : (j:ℝ)*(s*δ)*(P/s) = j*δ*P := by field_simp
  unfold nodeOrder nodePass nodeRepair repairRows
  simp only [modifiedRows_scale _ _ _ _ _ _ _ _ hs,h₂,h₃]

theorem nodeVariance_scale {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (c : Fin n → ℝ) (r P s : ℝ) :
    (nodeVariance σ τ c r (P/s) : ℝ) = s^2*(nodeVariance σ τ c r P : ℝ) := by
  unfold nodeVariance
  rw [Real.coe_toNNReal',Real.coe_toNNReal',mul_max_of_nonneg _ _ (sq_nonneg s),mul_zero]
  congr 1
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  field_simp

/-- The tilt depends only on `qv` and `qx²`. -/
theorem normalizedTilt_scale (q : ℝ) {v w : ℝ≥0} {s : ℝ} (hv : (w:ℝ) = s^2*v) (x : ℝ) :
    normalizedTilt q w (s*x) = normalizedTilt (q*s^2) v x := by
  unfold normalizedTilt
  rw [hv]
  ring_nf

theorem tripleRow_scale {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (l h : ℤ) (f : ℤ → Finset α → Finset β → Bool) (c : α → ℝ)
    (d : β → ℝ) (P q : ℝ) {v w : ℝ≥0} {s : ℝ} (hv : (w:ℝ) = s^2*v) :
    tripleRow A B l h f c d (P/s) (normalizedTilt q w) =
      tripleRow A B l h f c d P (normalizedTilt (q*s^2) v) := by
  unfold tripleRow
  have h (X : Finset α) (U : Finset β) :
      trialPartScore c d (P/s) X U = s*trialPartScore c d P X U := by
    unfold trialPartScore; rw [div_div_eq_mul_div]; ring
  simp only [h,normalizedTilt_scale q hv]

theorem scales_scale {m N r K g L M : ℕ} {P S W W₀ Y s : ℝ}
    (hs : NodeLeafScales m N r K g L M P S W W₀ Y 24) (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (hs₂ : 1 ≤ 6*s^2) (hP : 192*Y ≤ P) (hM : 384*Y*M ≤ P^2) :
    NodeLeafScales m N r K g L M (P/s) S W W₀ (6*Y) 24 := by
  simp only [NodeLeafScales,Nat.cast_ofNat] at hs ⊢
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇,h₁₈,h₁₉,h₂₀⟩ := hs
  have hP0 : 0 < P := by linarith
  have hle : P ≤ P/s := by rw [le_div_iff₀ hs₀]; exact mul_le_of_le_one_right hP0.le hs₁
  have hsq : P^2 ≤ (P/s)^2 := pow_le_pow_left₀ hP0.le hle 2
  have hsq' : (P/s)^2 ≤ 6*P^2 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hs₂ (sq_nonneg P)]
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,by linarith,by linarith,h₉,by linarith,?_,?_,?_,h₁₄,h₁₅,h₁₆,
    by linarith,by linarith,h₁₉,?_⟩
  · linarith
  · have := mul_le_mul_of_nonneg_right hsq' (Nat.cast_nonneg (α := ℝ) r); linarith
  · have := mul_le_mul_of_nonneg_right hsq' (Nat.cast_nonneg (α := ℝ) r); linarith
  · have := mul_le_mul_of_nonneg_left hsq' h₉; linarith

theorem bias_scale {Ω : Type*} [Fintype Ω] {m N n : ℕ} {mass : Ω → ℝ} (hmass : ∀ x, 0 ≤ mass x)
    (hunit : ∑ x, mass x = 1) {σ : Ω → Fin m ↪ Fin n} {τ : Ω → Fin N ↪ Fin n}
    {F : Finset ℕ → Ω → Row n} {V : Finset ℕ} {c : Fin n → ℝ} {K g L M : ℕ} {h₀ ε P D s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (h : NodeLeafBias mass σ τ F V c K g L M h₀ ε P D) :
    NodeLeafBias mass σ τ F V c K g L M h₀ (s*ε) (P/s) (1+D) := by
  intro i hi
  refine le_trans ?_ (add_le_add_right (h i hi) 1)
  rw [← hunit,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_one_add]
  refine mul_le_mul_of_nonneg_left ?_ (hmass x)
  rw [show s*ε*(P/s) = ε*P by field_simp,div_div_eq_mul_div]
  set y := (max (nodeBias (σ x) (τ x) (F {i} x) c K g (-(M:ℤ)))
    (nodeBias (σ x) (τ x) (F {i} x) c K g L)+h₀+ε*P)
  rw [show ((6:ℕ):ℝ)*(y*s/P) = s*(((6:ℕ):ℝ)*(y/P)) by ring]
  set t := ((6:ℕ):ℝ)*(y/P)
  rcases le_total 0 t with ht | ht
  · have := Real.exp_le_exp.mpr (mul_le_of_le_one_left ht hs₁); linarith
  · have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs₀.le ht)
    linarith [Real.exp_pos t]

/-- `node_bias_leaf` with constants which do not depend on the tilt `d ∈ [4,24]`. -/
theorem moving_bias_leaf (Z Y : ℝ) (hZ : 0 ≤ Z) (hY : 1 ≤ Y) :
    ∃ U V : ℝ, 0 ≤ U ∧ 1 ≤ V ∧ ∀ {Ω : Type*} [Fintype Ω] {m N n r : ℕ}
    (mass : Ω → ℝ) (hmass : ∀ x, 0 ≤ mass x)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (I : Row n) (Q : Finset ℕ → Ω → Row n)
    (u : Finset ℕ) (z : ℕ → ℕ)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hunit : ∑ x, mass x = 1) (hq : 3 < q) (S W W₀ H₀ : ℝ)
    (hs : NodeLeafScales m N r K g L M P S W W₀ Y 24) (hP : 192*Y ≤ P) (hM : 384*Y*M ≤ P^2)
    (hc : NodeScore I c) (hD : Shifted D) (hi : ∑ i ∈ I, c i = 0) (ho : ∑ i ∈ Iᶜ, c i = 0)
    (hz : ∀ i, |c i| ≤ Z) (hss : (∑ i, c i^2) ≤ r*S^2) (hδε : -ε ≤ δ)
    (D₁ : ℝ) (hbias : NodeLeafBias mass σ τ Q u c K g L M h₀ ε P D₁)
    (hu : u.card = 3) (hpool : NodeLeafPools σ τ I Q u z g r W) (hH : 0 ≤ H₀)
    (hmom : NodeLeafMoments mass σ τ Q u z K g L M (modifiedRows I c K h₀ δ ε P D) H₀ S)
    (d : ℝ) (hd : 4 ≤ d) (hd' : d ≤ 24),
    ∃ (i j t : ℕ) (A C R : Row m) (B E T : Row N), i ∈ u ∧ j ∈ u ∧ t ∈ u ∧
      i ≠ j ∧ i ≠ t ∧ j ≠ t ∧ A.card = K ∧ C.card = K ∧ R.card = K ∧
      B.card+z i = g ∧ E.card+z j = g ∧ T.card+z t = g ∧
    let row x X B' F' := tripleRow X B' (-(M:ℤ)) (L:ℤ)
      (nodeTrial (σ x) (τ x) F' M (modifiedRows I c K h₀ δ ε P D)) (nodeCentered (σ x) c)
      (nodeCentered (τ x) c) P (normalizedTilt d (nodeVariance (σ x) (τ x) c r P))
    ∃ p : Ω → AdjacentRankCap,
      (∑ x, mass x * (row x A B (Q {i} x) + row x C E (Q {j} x) + row x R T (Q {t} x))) -
          U*(1+(3*H₀+3*(1+D₁))) ≤
        ∑ x, mass x * nodeEval (nodeOrder (σ x) (τ x) I c K g L M q J h₀ δ ε P D) (Q u x) u.card
          (p x) (fun i => (i:ℝ)) ∧
      (∑ x, mass x * nodeEval (nodeOrder (σ x) (τ x) I c K g L M q J h₀ δ ε P D) (Q u x) u.card
          (p x) (fun i => |(i:ℝ)|^(16:ℝ))) ≤ V*(1+(3*H₀+3*(1+D₁)))*P^16 := by
  obtain ⟨U,V,hU,hV,h⟩ := node_bias_leaf Z (6*Y) 24 hZ (by linarith) (by norm_num)
  refine ⟨U,V*6^8,hU,by linarith,?_⟩
  intro Ω _ m N n r mass hmass σ τ I Q u z c K g L M q J h₀ δ ε P D hunit hq S W W₀ H₀ hs hP hM
    hc hD hi ho hz hss hδε D₁ hbias hu hpool hH hmom d hd hd'
  set s := √(d/24)
  have hsq : s^2 = d/24 := Real.sq_sqrt (by linarith)
  have hs₀ : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs₁ : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hs₂ : 1 ≤ 6*s^2 := by rw [hsq]; linarith
  have hP0 : 0 < P := by linarith
  obtain ⟨i,j,t,A,C,R,B,E,T,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,-,-,-,-,p,hp,hp'⟩ :=
    h mass hmass σ τ I Q u z c K g L M q J h₀ (s*δ) (s*ε) (P/s) D hunit hq S W W₀ H₀
      (scales_scale hs hs₀ hs₁ hs₂ hP hM) hc hD hi ho hz hss
      (by have := mul_le_mul_of_nonneg_left hδε hs₀.le; linarith) (1+D₁)
      (bias_scale hmass hunit hs₀ hs₁ hbias) hu hpool hH
      (by rw [modifiedRows_scale _ _ _ _ _ _ _ _ hs₀.ne']; exact hmom)
  refine ⟨i,j,t,A,C,R,B,E,T,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,p,?_,?_⟩
  · simp only [modifiedRows_scale _ _ _ _ _ _ _ _ hs₀.ne',nodeOrder_scale _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs₀.ne',
      tripleRow_scale _ _ _ _ _ _ _ _ _ (nodeVariance_scale _ _ _ _ _ _),
      show (24:ℝ)*s^2 = d by rw [hsq]; ring] at hp
    exact hp
  · simp only [nodeOrder_scale _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs₀.ne'] at hp'
    refine hp'.trans ?_
    have hD₁ : 0 ≤ D₁ := le_trans (sum_nonneg fun x _ =>
      mul_nonneg (hmass x) (Real.exp_pos _).le) (hbias i h₁)
    have h₀' : (P/s)^16 ≤ 6^8*P^16 := by
      rw [div_pow,div_le_iff₀ (by positivity)]
      have h₂' := pow_le_pow_left₀ (by norm_num) hs₂ 8
      have h₃' := mul_le_mul_of_nonneg_left h₂' (show 0 ≤ P^16 by positivity)
      calc P^16 = P^16*1^8 := by ring
        _ ≤ _ := h₃'
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left h₀' (show 0 ≤ V*(1+(3*H₀+3*(1+D₁))) by positivity)
    linarith

end WindowMean
