module

public import Joined.Mean.CellBounds
public import Joined.Mean.DesignMoment

@[expose] public section

/-! The second moment of `Δ` for one row: `E Δ² = O((1+αS²)²)` (33.1). -/

open Finset Window WindowTree Window.Pairs
open scoped BigOperators Pointwise

namespace WindowMean

variable {a : Parameters} {b : Split a}

theorem Design.sum_mass_snd (D : Design b) (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y)
    (f : Equiv.Perm (Fin b.N) → ℝ) :
    ∑ x : D.Outcome, D.mass x*f x.2 = (𝔼 ρ, D.repeatWeight ρ*f ρ)/(𝔼 ρ, D.repeatWeight ρ) := by
  rw [D.sum_mass hw hv fun _ ρ => f ρ]
  unfold Design.tilted
  simp only [mul_assoc,← mul_expect,← expect_mul]
  have : 0 < 𝔼 π, D.holeWeight π := expect_pos (fun _ _ => prod_pos fun x _ => hw x) univ_nonempty
  exact mul_div_mul_left _ _ this.ne'

theorem Design.part_moment (D : Design b) (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y)
    (E Y : Row b.N) (hY : Y ⊆ E) (hE : E = D.T ∨ Disjoint E D.T) (c : Fin b.N → ℝ) :
    ∑ x : D.Outcome, D.mass x*(∑ y ∈ Y, c (x.2 y))^2 ≤
      2*((Y.card:ℝ)/E.card)^2*(∑ x : D.Outcome, D.mass x*(∑ y ∈ E, c (x.2 y))^2) +
        4*((Y.card:ℝ)/E.card)*∑ x : D.Outcome, D.mass x*∑ y ∈ E, c (x.2 y)^2 := by
  have hG : ∀ ρ, 0 ≤ D.repeatWeight ρ := fun _ => prod_nonneg fun y _ => (hv y).le
  have hinv : ∀ κ : Equiv.Perm (Fin b.N), (∀ x ∉ E, κ x = x) →
      ∀ ρ, D.repeatWeight (ρ*κ) = D.repeatWeight ρ := by
    intro κ hκ ρ
    have : κ • D.T = D.T := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_smul_finset])
      obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hy
      change κ x ∈ D.T
      rcases hE with h | h
      · by_contra hn
        have := κ.injective (hκ _ (h ▸ hn))
        exact hn (by rw [this]; exact hx)
      · rwa [hκ x (disjoint_right.mp h hx)]
    unfold Design.repeatWeight
    rw [mul_smul,this]
  have h := group_part E Y hY c D.repeatWeight hG hinv
  rw [D.sum_mass_snd hw hv fun ρ => (∑ y ∈ Y, c (ρ y))^2,
    D.sum_mass_snd hw hv fun ρ => (∑ y ∈ E, c (ρ y))^2,
    D.sum_mass_snd hw hv fun ρ => ∑ y ∈ E, c (ρ y)^2]
  refine (div_le_div_of_nonneg_right h (expect_nonneg fun ρ _ => hG ρ)).trans (le_of_eq ?_)
  rw [expect_congr rfl fun ρ _ => mul_add _ _ _,expect_add_distrib]
  simp only [mul_left_comm (D.repeatWeight _),← mul_expect]
  ring

/-- The marked repeats are few or all repeats are marked. -/
def Design.Sorted (D : Design b) : Prop := D.T.card ≤ a.r ∨ D.T = univ.map D.label

/-- The slots of one row and of the marks in it. -/
structure RowShare (D : Design b) (Q : Row b.N) : Prop where
  sub : Q ⊆ univ.map D.label
  all : a.r*Q.card ≤ 3*D.slots+a.r
  marks : a.r*(D.T ∩ Q).card ≤ 3*D.T.card+a.r

/-- The two bounds which `group_moments` gives for the designated labels. -/
structure GroupBounds (D : Design b) (X : Parts b) (c : Fin a.n → ℝ) (U : ℝ) : Prop where
  pos : 1 ≤ U
  holes : ∑ x : D.Outcome, D.mass x*(∑ y ∈ D.A, c (X.φ (x.1 y)))^2 ≤ (a.r*U)^2
  holes_sq : ∑ x : D.Outcome, D.mass x*(∑ y ∈ D.A, c (X.φ (x.1 y))^2) ≤ a.r*U
  slots : ∑ x : D.Outcome, D.mass x*(∑ y ∈ univ.map D.label, c (X.ψ (x.2 y)))^2 ≤ (a.r*U)^2
  slots_sq : ∑ x : D.Outcome, D.mass x*(∑ y ∈ univ.map D.label, c (X.ψ (x.2 y))^2) ≤ a.r*U
  marks : ∑ x : D.Outcome, D.mass x*(∑ y ∈ D.T, c (X.ψ (x.2 y)))^2 ≤ (a.r*U)^2

theorem share_bound {r q e : ℕ} {U A B : ℝ} (hr : 0 < r) (hq : r*q ≤ 5*e) (hU : 1 ≤ U)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : A ≤ 4*(r*U)^2) (hB' : B ≤ r*U) :
    2*((q:ℝ)/e)^2*A+4*((q:ℝ)/e)*B ≤ 220*U^2 := by
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hf : (q:ℝ)/e ≤ 5/r := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp; positivity
    rw [div_le_div_iff₀ (by exact_mod_cast he) hrR,mul_comm]
    exact_mod_cast hq
  have hf₀ : 0 ≤ (q:ℝ)/e := by positivity
  calc _ ≤ 2*(5/r)^2*(4*(r*U)^2)+4*(5/r)*(r*U) := by gcongr
    _ = 200*U^2+20*U := by field_simp; ring
    _ ≤ _ := by nlinarith

theorem prescribed_moment (D : Design b) (X : Parts b) (hw : ∀ x, 0 < D.w x)
    (hv : ∀ y, 0 < D.v y) (hm : ∑ x : D.Outcome, D.mass x = 1) (hm' : ∀ x, 0 ≤ D.mass x)
    (hT : D.T ⊆ univ.map D.label) (hs : D.Sorted) {Q : Row b.N} (hQ : RowShare D Q)
    (hr : 0 < a.r) (c : Fin a.n → ℝ) {C U : ℝ} (hC : 1 ≤ C) (hc : ∀ x, |c x| ≤ C)
    (hU : GroupBounds D X c U) :
    ∑ x : D.Outcome, D.mass x*(∑ y ∈ Q, c (X.ψ (x.2 y)))^2 ≤ 1000*C^2*U^2 := by
  classical
  have hU₁ := hU.pos
  have hbig : 1 ≤ C^2*U^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hU₁)
  have hUC : U^2 ≤ C^2*U^2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hC)
  have few (Y : Row b.N) (h : Y.card ≤ 13) :
      ∑ x : D.Outcome, D.mass x*(∑ y ∈ Y, c (X.ψ (x.2 y)))^2 ≤ 220*(C^2*U^2) := by
    have hpt (x : D.Outcome) : (∑ y ∈ Y, c (X.ψ (x.2 y)))^2 ≤ (13*C)^2 := by
      refine sq_le_sq' ?_ ?_ <;>
      · have h₁ : |∑ y ∈ Y, c (X.ψ (x.2 y))| ≤ 13*C := by
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ C fun y _ => hc _).trans ?_)
          rw [nsmul_eq_mul]
          have : (Y.card:ℝ) ≤ 13 := by exact_mod_cast h
          gcongr
        linarith [abs_le.mp h₁]
    calc _ ≤ ∑ x : D.Outcome, D.mass x*(13*C)^2 :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hm' x)
      _ = 169*C^2 := by rw [← sum_mul,hm]; ring
      _ ≤ _ := by
        have : C^2 ≤ C^2*U^2 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hU₁)
        linarith [sq_nonneg C]
  have part (E Y : Row b.N) (hY : Y ⊆ E) (hE : E = D.T ∨ Disjoint E D.T) (hEs : E ⊆ univ.map D.label)
      (hsum : ∑ x : D.Outcome, D.mass x*(∑ y ∈ E, c (X.ψ (x.2 y)))^2 ≤ 4*(a.r*U)^2)
      (hcard : a.r*Y.card ≤ 5*E.card) :
      ∑ x : D.Outcome, D.mass x*(∑ y ∈ Y, c (X.ψ (x.2 y)))^2 ≤ 220*(C^2*U^2) := by
    refine (D.part_moment hw hv E Y hY hE fun y => c (X.ψ y)).trans ?_
    refine (share_bound hr hcard hU₁ (sum_nonneg fun x _ => mul_nonneg (hm' x) (sq_nonneg _))
      (sum_nonneg fun x _ => mul_nonneg (hm' x) (sum_nonneg fun _ _ => sq_nonneg _)) hsum ?_).trans
        (by linarith)
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hm' x)) hU.slots_sq
    exact sum_le_sum_of_subset_of_nonneg hEs fun _ _ _ => sq_nonneg _
  have hscard : (univ.map D.label).card = D.slots := by rw [card_map,card_univ,Fintype.card_fin]
  have hsq : 0 ≤ ((a.r:ℝ)*U)^2 := sq_nonneg _
  obtain ⟨hQs,hQa,hQm⟩ := hQ
  have h₁ : ∑ x : D.Outcome, D.mass x*(∑ y ∈ Q ∩ D.T, c (X.ψ (x.2 y)))^2 ≤ 220*(C^2*U^2) := by
    rw [inter_comm] at hQm
    by_cases h : D.T.card ≤ a.r
    · refine few _ ?_
      have : a.r*(Q ∩ D.T).card ≤ a.r*4 := by omega
      have := Nat.le_of_mul_le_mul_left this hr
      omega
    · exact part D.T _ inter_subset_right (Or.inl rfl) hT (by linarith [hU.marks]) (by omega)
  have h₂ : ∑ x : D.Outcome, D.mass x*(∑ y ∈ Q \ D.T, c (X.ψ (x.2 y)))^2 ≤ 220*(C^2*U^2) := by
    have hle : (Q \ D.T).card ≤ Q.card := card_le_card sdiff_subset
    rcases hs with h | h
    · by_cases h4 : D.slots ≤ 4*a.r
      · refine few _ ?_
        have : a.r*Q.card ≤ a.r*13 := by omega
        have := Nat.le_of_mul_le_mul_left this hr
        omega
      · refine part (univ.map D.label \ D.T) _ (sdiff_subset_sdiff hQs subset_rfl)
          (Or.inr sdiff_disjoint) sdiff_subset ?_ ?_
        · have hpt (x : D.Outcome) : D.mass x*(∑ y ∈ univ.map D.label \ D.T, c (X.ψ (x.2 y)))^2 ≤
              2*(D.mass x*(∑ y ∈ univ.map D.label, c (X.ψ (x.2 y)))^2) +
              2*(D.mass x*(∑ y ∈ D.T, c (X.ψ (x.2 y)))^2) := by
            have e := sum_sdiff (f := fun y => c (X.ψ (x.2 y))) hT
            have : (∑ y ∈ univ.map D.label \ D.T, c (X.ψ (x.2 y)))^2 ≤
                2*(∑ y ∈ univ.map D.label, c (X.ψ (x.2 y)))^2 +
                2*(∑ y ∈ D.T, c (X.ψ (x.2 y)))^2 := by
              rw [← e]
              nlinarith [sq_nonneg ((∑ y ∈ univ.map D.label \ D.T, c (X.ψ (x.2 y))) +
                2*(∑ y ∈ D.T, c (X.ψ (x.2 y))))]
            nlinarith [mul_le_mul_of_nonneg_left this (hm' x)]
          refine (sum_le_sum fun x _ => hpt x).trans ?_
          rw [sum_add_distrib,← mul_sum,← mul_sum]
          linarith [hU.slots,hU.marks]
        · rw [card_sdiff_of_subset hT,hscard]
          have := Nat.mul_le_mul_left a.r hle
          omega
    · rw [h,sdiff_eq_empty_iff_subset.mpr hQs]
      simp only [sum_empty]
      norm_num
      positivity
  have hpt (x : D.Outcome) : D.mass x*(∑ y ∈ Q, c (X.ψ (x.2 y)))^2 ≤
      2*(D.mass x*(∑ y ∈ Q ∩ D.T, c (X.ψ (x.2 y)))^2) +
      2*(D.mass x*(∑ y ∈ Q \ D.T, c (X.ψ (x.2 y)))^2) := by
    rw [← sum_inter_add_sum_sdiff Q D.T fun y => c (X.ψ (x.2 y))]
    have := mul_nonneg (hm' x) (sq_nonneg ((∑ y ∈ Q ∩ D.T, c (X.ψ (x.2 y))) -
      ∑ y ∈ Q \ D.T, c (X.ψ (x.2 y))))
    nlinarith
  refine (sum_le_sum fun x _ => hpt x).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith

/-- **The second moment of `Δ`.** -/
theorem delta_moment (D : Design b) (X : Parts b) (hw : ∀ x, 0 < D.w x)
    (hv : ∀ y, 0 < D.v y) (hm : ∑ x : D.Outcome, D.mass x = 1) (hm' : ∀ x, 0 ≤ D.mass x)
    (hT : D.T ⊆ univ.map D.label) (hs : D.Sorted) {Q : Row b.N} (hQ : RowShare D Q)
    (hr : 0 < a.r) (c : Fin a.n → ℝ) {C U : ℝ} (hC : 1 ≤ C) (hc : ∀ x, |c x| ≤ C)
    (hU : GroupBounds D X c U)
    (h₁ : a.r*b.K ≤ 2*D.Aᶜ.card) (h₂ : a.r*b.g ≤ 2*(univ.map D.label)ᶜ.card) :
    ∑ x : D.Outcome, D.mass x*(rowDelta D X c Q hQ.sub (D.marks x.1 x.2))^2 ≤ 3024*C^2*U^2 := by
  have hrR : (0:ℝ) < a.r := by exact_mod_cast hr
  have frac (k q : ℕ) (h : a.r*k ≤ 2*q) : ((k:ℝ)/q)^2 ≤ 4/(a.r:ℝ)^2 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp; positivity
    have : (k:ℝ)/q ≤ 2/a.r := by
      rw [div_le_div_iff₀ (by exact_mod_cast hq) hrR,mul_comm]; exact_mod_cast h
    calc _ ≤ (2/(a.r:ℝ))^2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  have f₁ := frac b.K D.Aᶜ.card h₁
  have f₂ := frac (b.g-Q.card) (univ.map D.label)ᶜ.card
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans h₂)
  set u := (b.K:ℝ)/D.Aᶜ.card
  set v := ((b.g-Q.card:ℕ):ℝ)/(univ.map D.label)ᶜ.card
  have hpt (x : D.Outcome) : D.mass x*(rowDelta D X c Q hQ.sub (D.marks x.1 x.2))^2 ≤
      3*(D.mass x*(∑ y ∈ Q, c (X.ψ (x.2 y)))^2) +
      3*u^2*(D.mass x*(∑ y ∈ D.A, c (X.φ (x.1 y)))^2) +
      3*v^2*(D.mass x*(∑ y ∈ univ.map D.label, c (X.ψ (x.2 y)))^2) := by
    have e : rowDelta D X c Q hQ.sub (D.marks x.1 x.2) = (∑ y ∈ Q, c (X.ψ (x.2 y))) -
        u*(∑ y ∈ D.A, c (X.φ (x.1 y))) - v*∑ y ∈ univ.map D.label, c (X.ψ (x.2 y)) := by
      unfold rowDelta Design.marks
      rw [← sum_coe_sort Q fun y => c (X.ψ (x.2 y)),← sum_coe_sort D.A fun y => c (X.φ (x.1 y)),
        ← sum_coe_sort (univ.map D.label) fun y => c (X.ψ (x.2 y))]
    rw [e]
    have three (p q s : ℝ) : (p-u*q-v*s)^2 ≤ 3*p^2+3*u^2*q^2+3*v^2*s^2 := by
      nlinarith [sq_nonneg (p+u*q),sq_nonneg (p+v*s),sq_nonneg (u*q-v*s)]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left (three _ _ _) (hm' x)
      _ = _ := by ring
  refine (sum_le_sum fun x _ => hpt x).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have g₁ := prescribed_moment D X hw hv hm hm' hT hs hQ hr c hC hc hU
  have key (t s : ℝ) (ht : t ≤ 4/(a.r:ℝ)^2) (ht₀ : 0 ≤ t) (hs₀ : s ≤ (a.r*U)^2) :
      3*t*s ≤ 12*U^2 := by
    calc 3*t*s ≤ 3*t*(a.r*U)^2 := by gcongr
      _ ≤ 3*(4/(a.r:ℝ)^2)*(a.r*U)^2 := by gcongr
      _ = _ := by field_simp; ring
  have g₂ := key _ _ f₁ (sq_nonneg _) hU.holes
  have g₃ := key _ _ f₂ (sq_nonneg _) hU.slots
  have hUC : U^2 ≤ C^2*U^2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hC)
  linarith

/-- **The designs satisfy the group bounds**, with one constant for all designs. -/
theorem group_bounds (C β : ℝ) (hC : 1 ≤ C) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {a : Parameters} {b : Split a} (D : Design b) (X : Parts b)
      (c : Fin a.n → ℝ) (S α : ℝ) (_ : 0 < a.r) (_ : 96 ≤ b.K) (_ : 96 ≤ b.g)
      (_ : 19*(a.r*b.K) ≤ 20*b.m) (_ : 19*(a.r*b.g) ≤ 20*b.N) (_ : 0 ≤ α) (_ : 1 ≤ S)
      (_ : α ≤ 1/36) (_ : (D.A.card:ℝ)+a.r ≤ α*(a.r*b.K)) (_ : (D.slots:ℝ)+a.r ≤ α*(a.r*b.g))
      (_ : D.M ⊆ D.A) (_ : D.T ⊆ univ.map D.label)
      (_ : NodeWeights a.r b.K D.M.card S β D.w fun x => c (X.φ x))
      (_ : NodeWeights a.r b.g D.T.card S β D.v fun x => c (X.ψ x))
      (_ : ∀ x, |c x| ≤ C) (_ : ∑ x ∈ initialSegment a.n b.m, c x = 0)
      (_ : ∑ x ∈ (initialSegment a.n b.m)ᶜ, c x = 0) (_ : ∑ x, c x^2 ≤ a.r*S^2),
      (∀ x, 0 < D.w x) ∧ (∀ y, 0 < D.v y) ∧ (∑ x : D.Outcome, D.mass x = 1) ∧
        (∀ x, 0 ≤ D.mass x) ∧ GroupBounds D X c (R*(1+α*S^2)) := by
  obtain ⟨R₀,-,choice⟩ := node_design_choice C β (by linarith) hβ hβ'
  obtain ⟨R,hR,mom⟩ := group_moments β C hβ hC
  refine ⟨R+1,by linarith,?_⟩
  intro a b D X c S α hr hK hg hm hN hα hS hα' hA hs hM hT hw hv hc hin hout hss
  have hsum {k : ℕ} (e : Fin k ↪ Fin a.n) : ∑ x, c (e x)^2 ≤ a.r*S^2 := by
    refine le_trans ?_ hss
    rw [← sum_map univ e fun x => c x^2]
    exact sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hsc : (univ.map D.label).card = D.slots := by rw [card_map,card_univ,Fintype.card_fin]
  have hMA := card_le_card hM
  have hTs := card_le_card hT
  rw [hsc] at hTs
  obtain ⟨pw,dw,-⟩ := choice (M := 0) (a := D.M.card) (b := D.A.card-D.M.card) hr hK (by omega) hm
    α S hα hS hα' (by rw [Nat.cast_sub hMA]; linarith) D.w _ hw (fun x => hc _)
    (by rw [← sum_map univ X.φ fun x => c x,X.map_φ]; exact hin) (hsum _)
  obtain ⟨pv,dv,-⟩ := choice (M := 0) (a := D.T.card) (b := D.slots-D.T.card) hr hg (by omega) hN
    α S hα hS hα' (by rw [Nat.cast_sub hTs]; linarith) D.v _ hv (fun x => hc _)
    (by rw [← sum_map univ X.ψ fun x => c x,X.map_ψ]; exact hout) (hsum _)
  obtain ⟨hm₀,hm₁,-⟩ := node_design_mass D.holeWeight D.repeatWeight
    (fun _ => prod_pos fun x _ => pw x) (fun _ => prod_pos fun y _ => pv y)
  obtain ⟨l₁,l₂⟩ := node_design_marginals D.A D.M (univ.map D.label) D.T hM hT D.w D.v pw pv
  obtain ⟨-,l₃⟩ := node_design_marginals D.A D.M D.T D.T hM subset_rfl D.w D.v pw pv
  rw [hsc] at l₂
  rw [Nat.sub_self] at l₃
  have g₁ := mom D.mass hm₀ hm₁ (fun x => x.1 • D.A) _ _ D.w _ a.r S α hr hS hα
    (fun x => by rw [card_smul_finset]; omega) dw l₁
  have g₂ := mom D.mass hm₀ hm₁ (fun x => x.2 • univ.map D.label) _ _ D.v _ a.r S α hr hS hα
    (fun x => by rw [card_smul_finset]; omega) dv l₂
  have g₃ := mom D.mass hm₀ hm₁ (fun x => x.2 • D.T) _ _ D.v _ a.r S α hr hS hα
    (fun x => by rw [card_smul_finset]; omega) (DesignationData.scale dv le_rfl (by omega)) l₃
  have hU : 0 ≤ α*S^2 := by positivity
  have e {n : ℕ} (π : Equiv.Perm (Fin n)) (Y : Row n) (f : Fin n → ℝ) :
      ∑ y ∈ π • Y, f y = ∑ y ∈ Y, f (π y) := by
    rw [← image_smul]; exact sum_image fun x _ y _ h => π.injective h
  simp only [e] at g₁ g₂ g₃
  have hle : R*(a.r*(1+α*S^2)) ≤ a.r*((R+1)*(1+α*S^2)) := by
    have : 0 ≤ (a.r:ℝ)*(1+α*S^2) := by positivity
    linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ R*(a.r*(1+α*S^2))) hle 2
  exact ⟨pw,pv,hm₁,hm₀,⟨by nlinarith,g₁.1.trans hsq,g₁.2.trans hle,g₂.1.trans hsq,
    g₂.2.trans hle,g₃.1.trans hsq⟩⟩

end WindowMean
