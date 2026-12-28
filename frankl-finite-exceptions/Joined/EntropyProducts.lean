module

public import Joined.EntropyKernel
public import Joined.EntropySampling

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

open Window

noncomputable def lawMarginal {α β : Type*} (T : Finset β) (p : α × β → ℝ) (x : α) : ℝ :=
  ∑ y ∈ T, p (x,y)

noncomputable def conditionalCost {α β : Type*} (S : Finset α) (T : Finset β)
    (p : α × β → ℝ) : ℝ :=
  ∑ x ∈ S, lawMarginal T p x * cost T (fun y => p (x,y) / lawMarginal T p x)

noncomputable def pushLaw {α β : Type*} (S : Finset α) (K : α → β → ℝ)
    (p : α → ℝ) (y : β) : ℝ :=
  ∑ x ∈ S, p x * K x y

def IsStochastic {α β : Type*} (S : Finset α) (T : Finset β) (K : α → β → ℝ) : Prop :=
  ∀ x ∈ S, IsFiniteLaw T (K x)

private theorem cost_is_relativeEntropy {α : Type*} (S : Finset α) (p : α → ℝ) :
    cost S p = relativeEntropy S p (fun _ => (S.card : ℝ)⁻¹) := by
  simp [cost, relativeEntropy, div_inv_eq_mul]

private theorem lawMarginal_nonneg {α β : Type*} {S : Finset α} {T : Finset β}
    {p : α × β → ℝ} (hp : IsFiniteLaw (S ×ˢ T) p) {x : α} (hx : x ∈ S) :
    0 ≤ lawMarginal T p x :=
  sum_nonneg fun y hy => hp.1 _ (mem_product.mpr ⟨hx,hy⟩)

private theorem marginal_is_law {α β : Type*} {S : Finset α} {T : Finset β}
    {p : α × β → ℝ} (hp : IsFiniteLaw (S ×ˢ T) p) : IsFiniteLaw S (lawMarginal T p) := by
  refine ⟨fun _ hx => lawMarginal_nonneg hp hx, ?_⟩
  exact (sum_product S T p).symm.trans hp.2

private theorem conditional_is_law {α β : Type*} {S : Finset α} {T : Finset β}
    {p : α × β → ℝ} (hp : IsFiniteLaw (S ×ˢ T) p) {x : α} (hx : x ∈ S)
    (hpos : 0 < lawMarginal T p x) :
    IsFiniteLaw T (fun y => p (x,y) / lawMarginal T p x) := by
  refine ⟨fun y hy => div_nonneg (hp.1 _ (mem_product.mpr ⟨hx,hy⟩)) hpos.le, ?_⟩
  rw [← sum_div]
  exact div_self hpos.ne'

private theorem conditionalCost_eq_relativeEntropy {α β : Type*} (S : Finset α) (T : Finset β)
    (p : α × β → ℝ) :
    conditionalCost S T p =
      relativeEntropy (S ×ˢ T) p (fun z => lawMarginal T p z.1 * (T.card : ℝ)⁻¹) := by
  rw [relativeEntropy, sum_product, conditionalCost]
  apply sum_congr rfl
  intro x _
  rw [Window.cost, mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : lawMarginal T p x = 0
  · simp [h]
  · rw [← mul_assoc, mul_div_cancel₀ _ h, div_mul_eq_div_div, div_inv_eq_mul]

theorem cost_prod_chain {α β : Type*} {S : Finset α} {T : Finset β}
    (hS : S.Nonempty) (hT : T.Nonempty) (p : α × β → ℝ)
    (hp : IsFiniteLaw (S ×ˢ T) p) :
    cost (S ×ˢ T) p = cost S (lawMarginal T p) + conditionalCost S T p := by
  have hS₀ : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hT₀ : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  let q (_ : α) (_ : β) := (S.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹
  have hq : ∀ x : α, (∑ y ∈ T, q x y) = (S.card : ℝ)⁻¹ := by
    intro x
    simp [q, nsmul_eq_mul, hT₀.ne', mul_left_comm]
  have h := entropy_chain_rule S T (fun x y => p (x,y)) q
    (fun x hx y hy => hp.1 _ (mem_product.mpr ⟨hx,hy⟩))
    (fun _ _ _ _ => by dsimp [q]; positivity)
    (fun _ _ _ _ _ => by dsimp [q]; positivity)
  have hq' (x : α) (y : β) : q x y / (S.card : ℝ)⁻¹ = (T.card : ℝ)⁻¹ := by
    unfold q
    rw [mul_comm, mul_div_cancel_right₀ _ (inv_ne_zero hS₀.ne')]
  have hqp (xy : α × β) : q xy.1 xy.2 = ((S ×ˢ T).card : ℝ)⁻¹ := by
    simp only [q, card_product, Nat.cast_mul, mul_inv_rev, mul_comm]
  dsimp only at h
  simp only [hq, hq', hqp, ← cost_is_relativeEntropy] at h
  exact h

private theorem conditionalCost_nonnegative {α β : Type*} {S : Finset α} {T : Finset β}
    (hT : T.Nonempty) (p : α × β → ℝ) (hp : IsFiniteLaw (S ×ˢ T) p) :
    0 ≤ conditionalCost S T p := by
  apply sum_nonneg
  intro x hx
  have hm := lawMarginal_nonneg hp hx
  rcases hm.eq_or_lt with h | h
  · simp [← h]
  · apply mul_nonneg h.le
    have hl := conditional_is_law hp hx h
    rw [cost_is_relativeEntropy]
    have hh := entropy_log_sum T (fun y => p (x,y) / lawMarginal T p x) (fun _ => (T.card : ℝ)⁻¹)
      hl.1 (fun _ _ => by positivity) (fun _ _ _ => by
        exact inv_pos.mpr (by exact_mod_cast hT.card_pos))
    rw [hl.2, sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hT.card_ne_zero)] at hh
    simpa using hh

theorem cost_nonnegative {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {p : α → ℝ} (hp : IsFiniteLaw S p) : 0 ≤ cost S p := by
  rw [cost_is_relativeEntropy]
  have hh := entropy_log_sum S p (fun _ => (S.card : ℝ)⁻¹) hp.1 (fun _ _ => by positivity)
    (fun _ _ _ => inv_pos.mpr (by exact_mod_cast hS.card_pos))
  rw [hp.2, sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hS.card_ne_zero)] at hh
  simpa using hh

private theorem pushLaw_is_law {α β : Type*} {S : Finset α} {T : Finset β}
    {K : α → β → ℝ} (hK : IsStochastic S T K) {p : α → ℝ} (hp : IsFiniteLaw S p) :
    IsFiniteLaw T (pushLaw S K p) := by
  refine ⟨fun y hy => sum_nonneg fun x hx => mul_nonneg (hp.1 x hx) ((hK x hx).1 y hy), ?_⟩
  unfold pushLaw
  rw [sum_comm]
  calc
    _ = ∑ x ∈ S, p x := sum_congr rfl fun x hx => by rw [← mul_sum, (hK x hx).2, mul_one]
    _ = 1 := hp.2

noncomputable def firstCoordinatePush {α β γ : Type*} (S : Finset α) (K : α → γ → ℝ)
    (p : α × β → ℝ) (zy : γ × β) : ℝ :=
  ∑ x ∈ S, p (x,zy.2) * K x zy.1

private theorem first_marginal_push {α β γ : Type*} (S : Finset α) (T : Finset β)
    (K : α → γ → ℝ) (p : α × β → ℝ) :
    lawMarginal T (firstCoordinatePush S K p) = pushLaw S K (lawMarginal T p) := by
  funext z
  unfold lawMarginal firstCoordinatePush pushLaw
  rw [sum_comm]
  exact sum_congr rfl fun x _ => (sum_mul T (fun y => p (x,y)) (K x z)).symm

private theorem first_push_is_law {α β γ : Type*} {S : Finset α} {T : Finset β} {U : Finset γ}
    {K : α → γ → ℝ} (hK : IsStochastic S U K) {p : α × β → ℝ}
    (hp : IsFiniteLaw (S ×ˢ T) p) :
    IsFiniteLaw (U ×ˢ T) (firstCoordinatePush S K p) := by
  refine ⟨fun zy hzy => ?_, ?_⟩
  · obtain ⟨hz, hy⟩ := mem_product.mp hzy
    exact sum_nonneg fun x hx => mul_nonneg (hp.1 _ (mem_product.mpr ⟨hx,hy⟩))
      ((hK _ hx).1 _ hz)
  · rw [sum_product]
    change ∑ z ∈ U, lawMarginal T (firstCoordinatePush S K p) z = 1
    rw [first_marginal_push]
    exact (pushLaw_is_law hK (marginal_is_law hp)).2

private theorem first_push_conditionalCost {α β γ : Type*} {S : Finset α} {T : Finset β}
    {U : Finset γ} {K : α → γ → ℝ} (hT : T.Nonempty) (hK : IsStochastic S U K)
    {p : α × β → ℝ} (hp : IsFiniteLaw (S ×ˢ T) p) :
    conditionalCost U T (firstCoordinatePush S K p) ≤ conditionalCost S T p := by
  classical
  let q (xy : α × β) := lawMarginal T p xy.1 * (T.card : ℝ)⁻¹
  let L (xy : α × β) (zy : γ × β) := K xy.1 zy.1 * (if xy.2 = zy.2 then 1 else 0)
  have hL (xy : α × β) (hx : xy ∈ S ×ˢ T) : ∑ zy ∈ U ×ˢ T, L xy zy = 1 := by
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    rw [sum_product]
    have he (z : γ) (hz : z ∈ U) : (∑ y ∈ T, L xy (z,y)) = K xy.1 z := by
      change (∑ y ∈ T, K xy.1 z * (if xy.2 = y then 1 else 0)) = K xy.1 z
      rw [← mul_sum]
      simp only [sum_ite_eq _ _ _, hb, ite_true, mul_one]
    rw [sum_congr rfl he, (hK _ ha).2]
  have hsupport (xy : α × β) (hx : xy ∈ S ×ˢ T) (hx₀ : 0 < p xy) : 0 < q xy := by
    have h := single_le_sum (f := fun y => p (xy.1,y))
      (fun y hy => hp.1 _ (mem_product.mpr ⟨(mem_product.mp hx).1,hy⟩))
      (mem_product.mp hx).2
    exact mul_pos (hx₀.trans_le h) (inv_pos.mpr (by exact_mod_cast hT.card_pos))
  have h := entropy_kernel_data_processing (S ×ˢ T) (U ×ˢ T) p q L hp.1
    (fun xy hx => mul_nonneg (lawMarginal_nonneg hp (mem_product.mp hx).1) (by positivity))
    (fun xy hx zy hz => mul_nonneg ((hK _ (mem_product.mp hx).1).1 _ (mem_product.mp hz).1)
      (by split_ifs <;> norm_num)) hL hsupport
  have hsum (r : α × β → ℝ) (zy : γ × β) (hzy : zy ∈ U ×ˢ T) :
      (∑ xy ∈ S ×ˢ T, r xy * L xy zy) = firstCoordinatePush S K r zy := by
    rw [sum_product, firstCoordinatePush]
    apply sum_congr rfl
    intro x _
    obtain ⟨_, hy⟩ := mem_product.mp hzy
    simp only [L, mul_ite, mul_one, mul_zero, sum_ite_eq' _ _ _, hy, ite_true]
  have hq' (zy : γ × β) : firstCoordinatePush S K q zy =
      lawMarginal T (firstCoordinatePush S K p) zy.1 * (T.card : ℝ)⁻¹ := by
    rw [first_marginal_push, pushLaw, firstCoordinatePush, sum_mul]
    exact sum_congr rfl fun x _ => by dsimp [q]; ring
  rw [conditionalCost_eq_relativeEntropy, conditionalCost_eq_relativeEntropy]
  have hc : relativeEntropy (U ×ˢ T) (fun zy => ∑ xy ∈ S ×ˢ T, p xy * L xy zy)
        (fun zy => ∑ xy ∈ S ×ˢ T, q xy * L xy zy) =
      relativeEntropy (U ×ˢ T) (firstCoordinatePush S K p)
        (fun zy => lawMarginal T (firstCoordinatePush S K p) zy.1 * (T.card : ℝ)⁻¹) := by
    unfold relativeEntropy
    exact sum_congr rfl fun zy hz => by
      dsimp only
      rw [hsum p zy hz, hsum q zy hz, hq']
  rw [← hc]
  exact h

noncomputable def secondCoordinatePush {α β γ : Type*} (T : Finset β) (L : β → γ → ℝ)
    (p : α × β → ℝ) (xw : α × γ) : ℝ :=
  ∑ y ∈ T, p (xw.1,y) * L y xw.2

private theorem second_marginal_push {α β γ : Type*} {T : Finset β}
    {V : Finset γ} {L : β → γ → ℝ} (hL : IsStochastic T V L) (p : α × β → ℝ)
    (x : α) :
    lawMarginal V (secondCoordinatePush T L p) x = lawMarginal T p x := by
  unfold lawMarginal secondCoordinatePush
  rw [sum_comm]
  exact sum_congr rfl fun y hy => by
    change (∑ w ∈ V, p (x,y) * L y w) = p (x,y)
    rw [← mul_sum, (hL _ hy).2, mul_one]

private theorem second_push_is_law {α β γ : Type*} {S : Finset α} {T : Finset β} {V : Finset γ}
    {L : β → γ → ℝ} (hL : IsStochastic T V L) {p : α × β → ℝ}
    (hp : IsFiniteLaw (S ×ˢ T) p) :
    IsFiniteLaw (S ×ˢ V) (secondCoordinatePush T L p) := by
  refine ⟨fun xw hxw => ?_, ?_⟩
  · obtain ⟨hx,hw⟩ := mem_product.mp hxw
    exact sum_nonneg fun y hy => mul_nonneg (hp.1 _ (mem_product.mpr ⟨hx,hy⟩)) ((hL _ hy).1 _ hw)
  · rw [sum_product]
    change ∑ x ∈ S, lawMarginal V (secondCoordinatePush T L p) x = 1
    simp only [second_marginal_push hL]
    exact (marginal_is_law hp).2

private theorem second_push_conditionalCost {α β γ : Type*} {S : Finset α} {T : Finset β}
    {V : Finset γ} {L : β → γ → ℝ} (hL : IsStochastic T V L)
    (c : ℝ) (hc : ∀ r, IsFiniteLaw T r → cost V (pushLaw T L r) ≤ c * cost T r)
    {p : α × β → ℝ} (hp : IsFiniteLaw (S ×ˢ T) p) :
    conditionalCost S V (secondCoordinatePush T L p) ≤ c * conditionalCost S T p := by
  unfold conditionalCost
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [second_marginal_push hL, mul_left_comm c]
  have hm := lawMarginal_nonneg hp hx
  rcases hm.eq_or_lt with h | h
  · simp [← h]
  · apply mul_le_mul_of_nonneg_left _ h.le
    have he : (fun y => secondCoordinatePush T L p (x,y) / lawMarginal T p x) =
        pushLaw T L (fun y => p (x,y) / lawMarginal T p x) := by
      funext y
      rw [secondCoordinatePush, pushLaw, sum_div]
      exact sum_congr rfl fun z _ => by ring
    rw [he]
    exact hc _ (conditional_is_law hp hx h)

/-- Entropy-contraction constants for two independently applied kernels
combine by taking their maximum, even for a dependent input law. -/
theorem entropy_tensor_contraction {α β γ δ : Type*} {S : Finset α} {T : Finset β}
    {U : Finset γ} {V : Finset δ}
    (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty)
    {K : α → γ → ℝ} {L : β → δ → ℝ}
    (hK : IsStochastic S U K) (hL : IsStochastic T V L) (c₁ c₂ : ℝ) (h₂ : 0 ≤ c₂)
    (hc₁ : ∀ p, IsFiniteLaw S p → cost U (pushLaw S K p) ≤ c₁ * cost S p)
    (hc₂ : ∀ p, IsFiniteLaw T p → cost V (pushLaw T L p) ≤ c₂ * cost T p)
    (p : α × β → ℝ) (hp : IsFiniteLaw (S ×ˢ T) p) :
    cost (U ×ˢ V) (secondCoordinatePush T L (firstCoordinatePush S K p)) ≤
      max c₁ c₂ * cost (S ×ˢ T) p := by
  let a := firstCoordinatePush S K p
  let b := secondCoordinatePush T L a
  have ha : IsFiniteLaw (U ×ˢ T) a := first_push_is_law hK hp
  have hb : IsFiniteLaw (U ×ˢ V) b := second_push_is_law hL ha
  rw [cost_prod_chain hU hV b hb, cost_prod_chain hS hT p hp,
    show lawMarginal V b = lawMarginal T a from funext (second_marginal_push hL a),
    show lawMarginal T a = pushLaw S K (lawMarginal T p) from first_marginal_push S T K p]
  have ha₁ := hc₁ _ (marginal_is_law hp)
  have hb₁ := second_push_conditionalCost hL c₂ hc₂ ha
  have ha₂ := mul_le_mul_of_nonneg_left (first_push_conditionalCost hT hK hp) h₂
  have hm := cost_nonnegative hS (marginal_is_law hp)
  have hc := conditionalCost_nonnegative hT p hp
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hm
  have h₂' := mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hc
  rw [mul_add]
  exact add_le_add (ha₁.trans h₁) ((hb₁.trans ha₂).trans h₂')

end WindowCompare
