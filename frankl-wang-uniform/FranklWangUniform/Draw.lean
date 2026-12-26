module

public import FranklWangUniform.PivotGain

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section
variable {n : ℕ}

structure DrawSpace (p : EndpointParameters) (Q : Finset (Fin n)) : Prop where
  lower : 5 ≤ Q.card
  upper : Q.card < p.q

abbrev Draw (n : ℕ) := ℕ × Option (Fin n)

namespace DrawSpace
open scoped Classical
variable {p : EndpointParameters} {Q : Finset (Fin n)} (s : DrawSpace p Q)
include s

def theta (p : EndpointParameters) (m : ℕ) :=
  if m/2 < p.l then 2 * u p (m/2) else 0

theorem theta_bounds : 0 ≤ theta p Q.card ∧ theta p Q.card ≤ 1 := by
  have := s.lower
  rw [theta]
  split
  · next h =>
    obtain ⟨a,b,c,_⟩ := middle_prob (by omega : 2 ≤ Q.card/2) h
    constructor <;> linarith
  norm_num

def Valid (p : EndpointParameters) (Q : Finset (Fin n)) (d : Draw n) :=
  d.1 < p.q-Q.card ∧ ∀ x, d.2 = some x → x ∈ Q

def mean (_ : DrawSpace p Q) : (Draw n → ℚ) →ₗ[ℚ] ℚ where
  toFun f := (∑ k ∈ range (p.q-Q.card), ∑ x ∈ Q,
    (theta p Q.card * f (k,some x) + (1-theta p Q.card) * f (k,none))) /
      ((↑(p.q-Q.card : ℕ) : ℚ) * Q.card)
  map_add' f g := by
    simp only [Pi.add_apply,mul_add,add_add_add_comm (theta p Q.card * f _)
      (theta p Q.card * g _),sum_add_distrib,add_div]
  map_smul' c f := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_div_assoc',mul_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro x _
    ring

theorem mean_const (c : ℚ) : s.mean (fun _ => c) = c := by
  have h := s.lower
  have h' := s.upper
  have h₁ : (0 : ℚ) < Q.card := by exact_mod_cast (by omega : 0 < Q.card)
  have h₂ : (0 : ℚ) < ↑(p.q-Q.card : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h'
  simp only [mean,LinearMap.coe_mk,AddHom.coe_mk,sum_const,nsmul_eq_mul,card_range]
  field_simp
  ring

theorem mean_mono {f g : Draw n → ℚ} (h : ∀ d, Valid p Q d → f d ≤ g d) :
    s.mean f ≤ s.mean g := by
  obtain ⟨ht,ht'⟩ := s.theta_bounds
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro k hk
  apply sum_le_sum
  intro x hx
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ ⟨mem_range.mp hk,by simpa⟩) ht)
    (mul_le_mul_of_nonneg_left (h _ ⟨mem_range.mp hk,by simp⟩) (sub_nonneg.mpr ht'))

theorem exists_ge (f : Draw n → ℚ) : ∃ d, Valid p Q d ∧ s.mean f ≤ f d := by
  let choices := (range (p.q-Q.card)).product (insert none (Q.image some))
  have hn : choices.Nonempty := by
    exact ⟨(0,none),mem_product.mpr ⟨mem_range.mpr (Nat.sub_pos_of_lt s.upper),mem_insert_self _ _⟩⟩
  have eq (d : Draw n) : d ∈ choices ↔ Valid p Q d := by
    rcases d with ⟨k,_|x⟩ <;> simp [choices,Valid]
  obtain ⟨d,hd,hmax⟩ := exists_max_image choices f hn
  exact ⟨d,(eq _).mp hd,(s.mean_mono (g := fun _ => f d)
    (fun d' h => hmax _ ((eq _).mpr h))).trans_eq (s.mean_const _)⟩

theorem mean_sum {α : Type*} (S : Finset α) (f : α → Draw n → ℚ) :
    s.mean (fun d => ∑ x ∈ S, f x d) = ∑ x ∈ S, s.mean (f x) := by
  rw [← map_sum]
  congr 1
  ext d
  simp

theorem mean_sub (f g : Draw n → ℚ) :
    s.mean (fun d => f d - g d) = s.mean f - s.mean g := map_sub _ _ _
theorem mean_mul (c : ℚ) (f : Draw n → ℚ) :
    s.mean (fun d => c*f d) = c*s.mean f := s.mean.map_smul c f
theorem mean_add (f g : Draw n → ℚ) :
    s.mean (fun d => f d + g d) = s.mean f + s.mean g := map_add _ _ _

def Promote (p : EndpointParameters) (Q : Finset (Fin n)) (r : ℕ) (U : Finset (Fin n))
    (d : Draw n) : Prop :=
  DistinctPromotion p.q (Q.card+1) 1 p.l d.1 r ∨
    (2*r = Q.card ∧ r < p.l ∧ ∃ x, d.2 = some x ∧ x ∉ U)

open scoped Classical in
def bit (P : Prop) : ℚ := if P then 1 else 0

omit s in
@[simp] theorem bit_true {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
omit s in
@[simp] theorem bit_false {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]

theorem mean_distinct {r : ℕ} (hr : r ≤ Q.card) (hne : 2*r ≠ Q.card) (U : Finset (Fin n)) :
    s.mean (fun d => bit (Promote p Q r U d)) = portion p Q.card p.l r := by
  have hl := s.lower
  have hu := s.upper
  have h₁ : (0 : ℚ) < Q.card := by exact_mod_cast (by omega : 0 < Q.card)
  have h₂ : (0 : ℚ) < ↑(p.q-Q.card : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hu
  let P (k : ℕ) := @decide (DistinctPromotion p.q (Q.card+1) 1 p.l k r)
    (by unfold DistinctPromotion; infer_instance) = true
  have hc : ((range (p.q-Q.card)).filter P).card = promotionCount p.l r (p.q-Q.card) := by
    have e := distinct_promotion_card (M := p.q) (a := p.l) (m := Q.card+1) (t := 1)
      (by omega : r ≠ Q.card+1+1-2-r)
    have h : p.q-(Q.card+1)+1 = p.q-Q.card := by omega
    exact (congrArg (fun b => ((range b).filter P).card) h.symm).trans
      (e.trans (congrArg (promotionCount p.l r) h))
  have he (k w) : bit (Promote p Q r U (k,w)) = if P k then 1 else 0 := by
    by_cases h : P k
    · rw [ite_eq_left h,bit_true]
      left; simpa only [P,decide_eq_true_eq] using h
    rw [ite_eq_right h,bit_false]
    simpa [Promote,hne,P] using h
  change (∑ k ∈ range (p.q-Q.card), ∑ x ∈ Q, (theta p Q.card * bit (Promote p Q r U (k,some x)) + (1-theta p Q.card) * bit (Promote p Q r U (k,none)))) / _ = _
  simp only [he,sum_const,nsmul_eq_mul]
  simp_rw [← add_mul,add_sub_cancel,one_mul,← mul_sum,sum_boole,hc,portion]
  field_simp

theorem mean_middle {r : ℕ} (hr : 2*r = Q.card) (hl : r < p.l) {U : Finset (Fin n)}
    (hU : U ⊆ Q) :
    s.mean (fun d => bit (Promote p Q r U d)) =
      (↑(Q.card-U.card : ℕ) : ℚ) * u p r / r := by
  have h₁ := s.lower
  have h₂ := s.upper
  have a : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  have b : (0 : ℚ) < ↑(p.q-Q.card : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h₂
  have e (k w) : Promote p Q r U (k,w) ↔ ∃ x, w = some x ∧ x ∉ U := by
    simp [Promote,DistinctPromotion,hr,hl,show Q.card-r = r by omega]
  have some' (k x) : bit (Promote p Q r U (k,some x)) = if x ∉ U then 1 else 0 := by
    simp [bit,e]
  have none' (k) : bit (Promote p Q r U (k,none)) = 0 := bit_false (by simp [e])
  change (∑ k ∈ range (p.q-Q.card), ∑ x ∈ Q, (theta p Q.card * bit (Promote p Q r U (k,some x)) +
    (1-theta p Q.card) * bit (Promote p Q r U (k,none)))) / _ = _
  simp only [some',none',mul_zero,add_zero,sum_const,nsmul_eq_mul,card_range,← mul_sum,sum_boole,
    ← sdiff_eq_filter,card_sdiff_of_subset hU,theta,show Q.card/2 = r by omega,ite_eq_left hl]
  have hc : (Q.card : ℚ) = 2*r := by exact_mod_cast hr.symm
  rw [hc]
  field_simp

omit s in
theorem middle_drop {r : ℕ} (hr : 2*r = Q.card) (hl : p.l ≤ r)
    (U : Finset (Fin n)) (d : Draw n) : ¬Promote p Q r U d := by
  simp [Promote,DistinctPromotion,show Q.card-r = r by omega,not_lt.mpr hl]

theorem mean_single {S : Finset (Fin n)} (hs : S ⊆ Q) :
    s.mean (fun d => bit (Promote p Q S.card S d)) = promotion p Q.card S.card := by
  rw [promotion]
  split
  · next h =>
    rw [s.mean_middle h.1 h.2 hs,show Q.card-S.card = S.card by omega]
    have := s.lower
    have : (0 : ℚ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
    field_simp
  next h =>
    by_cases he : 2*S.card = Q.card
    · have hl : p.l ≤ S.card := by omega
      simp_rw [bit_false (middle_drop he hl S _)]
      rw [s.mean_const,portion,promotionCount,Nat.sub_eq_zero_of_le hl]
      simp
    exact s.mean_distinct (card_le_card hs) he _

open scoped Classical in
def selected (p : EndpointParameters) (Q : Finset (Fin n)) (F : Family n) (v : Fin n)
    (d : Draw n) := Q.powerset.filter fun S => Pivotal F v S ∧ Promote p Q S.card S d

def update (p : EndpointParameters) (Q : Finset (Fin n)) (F : Family n) (v : Fin n)
    (d : Draw n) := resolve Q F (selected p Q F v d)

omit s in
theorem update_mem {F : Family n} {v : Fin n} {S : Finset (Fin n)} (hs : S ⊆ Q) (d : Draw n) :
    S ∈ update p Q F v d ↔ S ∈ F ∨ (Pivotal F v S ∧ Promote p Q S.card S d) := by
  simp [update,resolve,selected,hs]

omit s in
theorem update_sub (p : EndpointParameters) (Q : Finset (Fin n)) (F : Family n) (v : Fin n)
    (d : Draw n) : update p Q F v d ⊆ Q.powerset :=
  union_subset inter_subset_right (filter_subset _ _)

theorem update_ok {F : Family n} {v : Fin n} {d : Draw n} (hd : Valid p Q d)
    (hv : v ∉ Q) (ho : ∀ x ∈ Q, x < v) (hs : ShiftedIn (insert v Q) F)
    (hm : IncreasingOn (insert v Q) F) (hi : PairwiseIntersecting 1 F) :
    IncreasingOn Q (update p Q F v d) ∧ PairwiseIntersecting 1 (update p Q F v d) := by
  have hu := s.upper
  have hl := p.l_lt_d
  have hq : p.q = p.d+p.l := rfl
  refine joint_resolution p.q p.l d.1 d.2 hd.2 (by omega) (by omega) le_rfl hv ho hs hm hi ?_
  intro S h
  obtain ⟨hS,hp,he⟩ := mem_filter.mp h
  refine ⟨mem_powerset.mp hS,hp,?_⟩
  rcases he with he|⟨he,_,hx⟩
  · exact Or.inl he
  exact Or.inr ⟨by omega,hx⟩

end DrawSpace
end
end FranklWangUniform.Local
