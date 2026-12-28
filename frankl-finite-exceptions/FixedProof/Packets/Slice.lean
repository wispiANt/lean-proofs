module

public import FixedProof.Packets.Levels
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-!
# Invariant forms on a slice

For a linear map `L` on functions of `d`-sets the form `Σ_π ‖L (f ∘ π)‖²` is determined, on the part orthogonal to the
functions of level `a`, by its values at the products `∏ (1_{x_l ∈ X} - 1_{y_l ∈ X})`.
-/

open Finset
open scoped RealInnerProductSpace

namespace Packets

section
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}

/-- the slice of `d`-sets -/
abbrev Sl (Λ : Type*) (d : ℕ) := {X : Finset Λ // X.card = d}
/-- functions on the slice -/
abbrev Fs (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (d : ℕ) := EuclideanSpace ℝ (Sl Λ d)

/-- a permutation of the labels, on sets -/
def mv (π : Equiv.Perm Λ) (X : Sl Λ d) : Sl Λ d := ⟨X.1.map π.toEmbedding, by rw [card_map, X.2]⟩

lemma mem_mv (π : Equiv.Perm Λ) (X : Sl Λ d) (z : Λ) : π z ∈ (mv π X).1 ↔ z ∈ X.1 := by simp [mv]
lemma mv_mul (π ρ : Equiv.Perm Λ) (X : Sl Λ d) : mv (π * ρ) X = mv π (mv ρ X) := by
  apply Subtype.ext; ext z; simp only [mv, mem_map_equiv]; exact Iff.rfl
lemma mv_one (X : Sl Λ d) : mv 1 X = X := by apply Subtype.ext; ext z; simp only [mv, mem_map_equiv]; exact Iff.rfl

/-- the permutation of the slice -/
def mvE (π : Equiv.Perm Λ) : Sl Λ d ≃ Sl Λ d := ⟨mv π, mv π⁻¹, fun X => by rw [← mv_mul, inv_mul_cancel, mv_one], fun X => by rw [← mv_mul, mul_inv_cancel, mv_one]⟩

/-- composition with a permutation -/
def Rt (π : Equiv.Perm Λ) : Fs Λ d →ₗ[ℝ] Fs Λ d where
  toFun f := WithLp.toLp 2 fun X => f (mv π X)
  map_add' f g := by ext X; simp
  map_smul' c f := by ext X; simp

@[simp] lemma Rt_apply (π : Equiv.Perm Λ) (f : Fs Λ d) (X : Sl Λ d) : Rt π f X = f (mv π X) := rfl
lemma Rt_mul (π ρ : Equiv.Perm Λ) (f : Fs Λ d) : Rt π (Rt ρ f) = Rt (ρ * π) f := by ext X; simp [mv_mul]

lemma inner_eq (f g : Fs Λ d) : ⟪f, g⟫ = ∑ X, f X * g X := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun X _ => by simp [mul_comm]
lemma norm_eq (f : Fs Λ d) : ‖f‖ ^ 2 = ∑ X, f X ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; exact sum_congr rfl fun X _ => by ring

/-- indicator of `J ⊆ X` -/
noncomputable def one (J : Finset Λ) : Fs Λ d := WithLp.toLp 2 fun X => if J ⊆ X.1 then 1 else 0
@[simp] lemma one_apply (J : Finset Λ) (X : Sl Λ d) : one J X = if J ⊆ X.1 then 1 else 0 := rfl

/-- functions of level at most `j` -/
noncomputable def Lv (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (d j : ℕ) : Submodule ℝ (Fs Λ d) :=
  Submodule.span ℝ {f | ∃ J : Finset Λ, J.card ≤ j ∧ f = one J}

lemma one_mem {J : Finset Λ} {j : ℕ} (h : J.card ≤ j) : (one J : Fs Λ d) ∈ Lv Λ d j := Submodule.subset_span ⟨J, h, rfl⟩
lemma Lv_mono : Monotone (Lv Λ d) := fun _ _ h => Submodule.span_mono fun _ ⟨J, h1, h2⟩ => ⟨J, h1.trans h, h2⟩

lemma one_eq_single (X : Sl Λ d) : (one X.1 : Fs Λ d) = EuclideanSpace.single X 1 := by
  ext Y
  have : X.1 ⊆ Y.1 ↔ Y = X := ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (by rw [X.2, Y.2])).symm, fun h => by rw [h]⟩
  simp [this]

lemma Lv_top : Lv Λ d d = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have : f = ∑ X, f X • (one X.1 : Fs Λ d) := by
    ext Y; simp only [one_eq_single]; simp [Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun X _ => Submodule.smul_mem _ _ (one_mem X.2.le)

/-- the test functions -/
noncomputable def gf {j : ℕ} (x y : Fin j → Λ) : Fs Λ d :=
  WithLp.toLp 2 fun X => ∏ l, ((if x l ∈ X.1 then (1 : ℝ) else 0) - if y l ∈ X.1 then 1 else 0)
lemma gf_apply {j : ℕ} (x y : Fin j → Λ) (X : Sl Λ d) :
    gf x y X = ∏ l, ((if x l ∈ X.1 then (1 : ℝ) else 0) - if y l ∈ X.1 then 1 else 0) := rfl

lemma gf_mem {j : ℕ} (x y : Fin j → Λ) : (gf x y : Fs Λ d) ∈ Lv Λ d j := by
  have e : (gf x y : Fs Λ d) = ∑ t ∈ (univ : Finset (Fin j)).powerset, ((-1 : ℝ) ^ (univ \ t).card) • one (t.image x ∪ (univ \ t).image y) := by
    ext X
    rw [gf_apply]; simp only [sub_eq_add_neg, prod_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_neg, one_apply, mul_left_comm]; congr 1
    rw [prod_boole, prod_boole]
    simp only [union_subset_iff, image_subset_iff]
    split_ifs <;> simp_all
  rw [e]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (one_mem ?_)
  refine (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans ?_)
  rw [card_sdiff_of_subset (subset_univ t), card_univ, Fintype.card_fin]
  have := card_le_univ t; rw [Fintype.card_fin] at this; omega

lemma gf_swap {j : ℕ} {x y : Fin j → Λ} (h : Function.Injective (Sum.elim x y)) (l : Fin j) (X : Sl Λ d) :
    gf x y (mv (Equiv.swap (x l) (y l)) X) = -gf x y X := by
  have mem : ∀ z, z ∈ (mv (Equiv.swap (x l) (y l)) X).1 ↔ Equiv.swap (x l) (y l) z ∈ X.1 := fun z => by
    have := mem_mv (Equiv.swap (x l) (y l)) X (Equiv.swap (x l) (y l) z)
    rwa [Equiv.swap_apply_self] at this
  rw [gf_apply, gf_apply, ← mul_prod_erase univ _ (mem_univ l), ← mul_prod_erase univ _ (mem_univ l), ← neg_mul]
  congr 1
  · simp only [mem, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  · refine prod_congr rfl fun i hi => ?_
    have hi' := ne_of_mem_erase hi
    have a1 : x i ≠ x l := fun e => hi' (Sum.inl_injective (h (a₁ := Sum.inl i) (a₂ := Sum.inl l) e))
    have a2 : x i ≠ y l := fun e => Sum.inl_ne_inr (h (a₁ := Sum.inl i) (a₂ := Sum.inr l) e)
    have a3 : y i ≠ x l := fun e => Sum.inr_ne_inl (h (a₁ := Sum.inr i) (a₂ := Sum.inl l) e)
    have a4 : y i ≠ y l := fun e => hi' (Sum.inr_injective (h (a₁ := Sum.inr i) (a₂ := Sum.inr l) e))
    simp only [mem, Equiv.swap_apply_of_ne_of_ne a1 a2, Equiv.swap_apply_of_ne_of_ne a3 a4]

lemma gf_orth_one {j : ℕ} {x y : Fin j → Λ} (h : Function.Injective (Sum.elim x y)) {J : Finset Λ} (hJ : J.card < j) :
    ⟪(gf x y : Fs Λ d), one J⟫ = 0 := by
  obtain ⟨l, h1, h2⟩ : ∃ l, x l ∉ J ∧ y l ∉ J := by
    by_contra hc
    push Not at hc
    have : univ.card ≤ J.card := card_le_card_of_injOn (s := (univ : Finset (Fin j))) (fun l => if x l ∈ J then x l else y l)
      (fun l _ => by beta_reduce; split_ifs with c <;> [exact c; exact hc l c]) (fun i _ k _ e => by
        beta_reduce at e
        split_ifs at e
        · exact Sum.inl_injective (h (a₁ := Sum.inl i) (a₂ := Sum.inl k) e)
        · exact (Sum.inl_ne_inr (h (a₁ := Sum.inl i) (a₂ := Sum.inr k) e)).elim
        · exact (Sum.inr_ne_inl (h (a₁ := Sum.inr i) (a₂ := Sum.inl k) e)).elim
        · exact Sum.inr_injective (h (a₁ := Sum.inr i) (a₂ := Sum.inr k) e))
    rw [card_univ, Fintype.card_fin] at this; omega
  rw [inner_eq]
  have e : ∑ X : Sl Λ d, gf x y X * one J X = ∑ X : Sl Λ d, gf x y (mv (Equiv.swap (x l) (y l)) X) * one J (mv (Equiv.swap (x l) (y l)) X) :=
    (Equiv.sum_comp (mvE (Equiv.swap (x l) (y l))) fun X => gf x y X * one J X).symm
  have e2 : ∀ X : Sl Λ d, one J (mv (Equiv.swap (x l) (y l)) X) = (one J X : ℝ) := fun X => by
    rw [one_apply, one_apply]
    have : J ⊆ (mv (Equiv.swap (x l) (y l)) X).1 ↔ J ⊆ X.1 := by
      refine forall₂_congr fun z hz => ?_
      have := mem_mv (Equiv.swap (x l) (y l)) X z
      rwa [Equiv.swap_apply_of_ne_of_ne (fun e : z = x l => h1 (e ▸ hz)) (fun e : z = y l => h2 (e ▸ hz))] at this
    simp only [this]
  simp only [e2, gf_swap h, neg_mul, sum_neg_distrib] at e
  linarith

lemma orth_Lv {f : Fs Λ d} {j : ℕ} (h : ∀ J : Finset Λ, J.card ≤ j → ⟪f, one J⟫ = 0) : ∀ u ∈ Lv Λ d j, ⟪f, u⟫ = 0 := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨J, h1, rfl⟩ := hu; exact h J h1
  | zero => exact inner_zero_right _
  | add u v _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
  | smul c u _ h1 => rw [inner_smul_right, h1, mul_zero]

/-- the test functions do not vanish -/
lemma gf_ne {j : ℕ} {x y : Fin j → Λ} (h : Function.Injective (Sum.elim x y)) (h1 : j ≤ d) (h2 : d + j ≤ Fintype.card Λ) : (gf x y : Fs Λ d) ≠ 0 := by
  have hx : Function.Injective x := fun i k e => Sum.inl_injective (h (a₁ := Sum.inl i) (a₂ := Sum.inl k) e)
  have hy : Function.Injective y := fun i k e => Sum.inr_injective (h (a₁ := Sum.inr i) (a₂ := Sum.inr k) e)
  have hs : univ.image x ⊆ (univ.image y)ᶜ := fun z hz => by
    rw [mem_image] at hz; obtain ⟨i, _, rfl⟩ := hz
    rw [mem_compl, mem_image]; rintro ⟨k, _, e⟩
    exact Sum.inr_ne_inl (h (a₁ := Sum.inr k) (a₂ := Sum.inl i) e)
  obtain ⟨X, a1, a2, a3⟩ := exists_subsuperset_card_eq hs (n := d) (by rw [card_image_of_injective _ hx]; simpa using h1)
    (by rw [card_compl, card_image_of_injective _ hy]; simp; omega)
  intro e
  have e2 : (gf x y : Fs Λ d) ⟨X, a3⟩ = 0 := by rw [e]; rfl
  rw [gf_apply] at e2
  have : ∀ l, ((if x l ∈ X then (1 : ℝ) else 0) - if y l ∈ X then 1 else 0) = 1 := fun l => by
    rw [ite_eq_left (a1 (mem_image_of_mem x (mem_univ l))), ite_eq_right fun hc => (mem_compl.1 (a2 hc)) (mem_image_of_mem y (mem_univ l))]; norm_num
  simp only [this, prod_const_one] at e2; norm_num at e2
end

/-! ### the invariant operator -/

section
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : Fs Λ d →ₗ[ℝ] F)

/-- the operator of the form -/
noncomputable def Tq : Fs Λ d →ₗ[ℝ] Fs Λ d := ∑ π : Equiv.Perm Λ, (LinearMap.adjoint (L ∘ₗ Rt π)) ∘ₗ (L ∘ₗ Rt π)

lemma Tq_inner (f g : Fs Λ d) : ⟪f, Tq L g⟫ = ∑ π : Equiv.Perm Λ, ⟪L (Rt π f), L (Rt π g)⟫ := by
  unfold Tq; rw [LinearMap.sum_apply, inner_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]; rfl

lemma Tq_symm (f g : Fs Λ d) : ⟪Tq L f, g⟫ = ⟪f, Tq L g⟫ := by
  rw [real_inner_comm, Tq_inner, Tq_inner]; exact sum_congr rfl fun π _ => real_inner_comm _ _

lemma Tq_inv (ρ : Equiv.Perm Λ) (f g : Fs Λ d) : ⟪Rt ρ f, Tq L (Rt ρ g)⟫ = ⟪f, Tq L g⟫ := by
  rw [Tq_inner, Tq_inner]; simp only [Rt_mul]
  exact Equiv.sum_comp (Equiv.mulLeft ρ) fun π => ⟪L (Rt π f), L (Rt π g)⟫

lemma Rt_one (ρ : Equiv.Perm Λ) (J : Finset Λ) : Rt ρ (one (J.map ρ.toEmbedding) : Fs Λ d) = one J := by
  ext X; simp only [Rt_apply, one_apply]
  have : J.map ρ.toEmbedding ⊆ (mv ρ X).1 ↔ J ⊆ X.1 := map_subset_map
  simp only [this]

lemma Tq_val (J : Finset Λ) (X : Sl Λ d) : Tq L (one J) X = ⟪(one X.1 : Fs Λ d), Tq L (one J)⟫ := by
  rw [one_eq_single, EuclideanSpace.inner_single_left]; simp

lemma Tq_dep {J J' : Finset Λ} {X X' : Sl Λ d} (h1 : J.card = J'.card) (h2 : (X.1 ∩ J).card = (X'.1 ∩ J').card) :
    Tq L (one J) X = Tq L (one J') X' := by
  obtain ⟨ρ, hρ⟩ := exists_perm (fun z => (decide (z ∈ X.1), decide (z ∈ J))) (fun z => (decide (z ∈ X'.1), decide (z ∈ J'))) (by
    have cX := X.2; have cX' := X'.2
    have k : ∀ (X J : Finset Λ) (i : Bool × Bool), (univ.filter fun z => (decide (z ∈ X), decide (z ∈ J)) = i).card =
        if i.1 then (if i.2 then (X ∩ J).card else X.card - (X ∩ J).card) else (if i.2 then J.card - (X ∩ J).card else Fintype.card Λ - (X.card + J.card - (X ∩ J).card)) := by
      rintro X J ⟨a, b⟩
      have c1 := card_inter_add_card_union X J
      have c2 := card_inter_add_card_sdiff X J; have c3 := card_inter_add_card_sdiff J X
      rw [inter_comm J X] at c3
      have c4 := card_compl (X ∪ J)
      cases a <;> cases b <;> simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true, ite_true, ite_false]
      · rw [show (univ.filter fun z => z ∉ X ∧ z ∉ J) = (X ∪ J)ᶜ by ext; simp]; omega
      · rw [show (univ.filter fun z => z ∉ X ∧ z ∈ J) = J \ X by ext; simp [and_comm]]; omega
      · rw [show (univ.filter fun z => z ∈ X ∧ z ∉ J) = X \ J by ext; simp]; omega
      · rw [show (univ.filter fun z => z ∈ X ∧ z ∈ J) = X ∩ J by ext; simp]
    intro i; rw [k, k, h1, h2, cX, cX'])
  simp only [Prod.mk.injEq, decide_eq_decide] at hρ
  have eJ : J.map ρ.toEmbedding = J' := by
    ext z; obtain ⟨z, rfl⟩ := ρ.surjective z; rw [(hρ z).2]; simp
  have eX : X.1.map ρ.toEmbedding = X'.1 := by
    ext z; obtain ⟨z, rfl⟩ := ρ.surjective z; rw [(hρ z).1]; simp
  rw [Tq_val, Tq_val, ← eJ, ← eX, ← Tq_inv L ρ (one _) (one (J.map _)), Rt_one, Rt_one]

/-- the operator is a scalar on levels -/
lemma Tq_level (j : ℕ) : ∃ μ : ℝ, ∀ f ∈ Lv Λ d (j + 1), Tq L f - μ • f ∈ Lv Λ d j := by
  classical
  -- the value depends on sizes only
  let φ : ℕ → ℕ → ℝ := fun c i => if h : ∃ q : Finset Λ × Sl Λ d, q.1.card = c ∧ (q.2.1 ∩ q.1).card = i then Tq L (one h.choose.1) h.choose.2 else 0
  have hφ : ∀ (J : Finset Λ) (X : Sl Λ d), Tq L (one J) X = φ J.card (X.1 ∩ J).card := fun J X => by
    have h : ∃ q : Finset Λ × Sl Λ d, q.1.card = J.card ∧ (q.2.1 ∩ q.1).card = (X.1 ∩ J).card := ⟨(J, X), rfl, rfl⟩
    simp only [φ]; rw [dite_eq_left h]
    exact Tq_dep L h.choose_spec.1.symm h.choose_spec.2.symm
  have exp : ∀ J : Finset Λ, ∀ a : ℕ → ℝ, (∀ i ≤ J.card, φ J.card i = ∑ k ∈ range (J.card + 1), a k * (i.choose k : ℝ)) →
      Tq L (one J) = ∑ k ∈ range (J.card + 1), a k • ∑ I ∈ J.powersetCard k, (one I : Fs Λ d) := by
    intro J a ha
    ext X
    rw [hφ, ha _ (card_le_card inter_subset_right)]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    simp only [one_apply]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← card_powersetCard]
    congr 2; ext I; simp only [mem_powersetCard, mem_filter, subset_inter_iff]; tauto
  obtain ⟨a, ha⟩ := newton (φ (j + 1)) (j + 1)
  refine ⟨a (j + 1), fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨J, hJ, rfl⟩ := hf
    rcases Nat.lt_or_ge j J.card with h | h
    · have hc : J.card = j + 1 := by omega
      rw [exp J a (by rw [hc]; exact ha), hc, sum_range_succ, ← hc, powersetCard_self, sum_singleton, hc, add_sub_cancel_right]
      refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I hI => one_mem ?_)
      rw [(mem_powersetCard.1 hI).2]; rw [mem_range] at hk; omega
    · obtain ⟨a', ha'⟩ := newton (φ J.card) J.card
      rw [exp J a' ha']
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I hI => one_mem ?_)) (Submodule.smul_mem _ _ (one_mem h))
      rw [(mem_powersetCard.1 hI).2]; rw [mem_range] at hk; omega
  | zero => simp
  | add u v _ _ h1 h2 => rw [map_add, smul_add, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
  | smul c u _ h1 => rw [map_smul, smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ h1

lemma Tq_zero : ∀ f ∈ Lv Λ d 0, Tq L f ∈ Lv Λ d 0 := by
  have h : ∀ X X' : Sl Λ d, Tq L (one ∅) X = Tq L (one ∅) X' := fun X X' => Tq_dep L rfl (by simp)
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨J, hJ, rfl⟩ := hf
    obtain rfl : J = ∅ := card_eq_zero.1 (Nat.le_zero.1 hJ)
    rcases isEmpty_or_nonempty (Sl Λ d) with he | ⟨⟨X0⟩⟩
    · have : Tq L (one ∅ : Fs Λ d) = 0 := by ext X; exact (he.false X).elim
      rw [this]; exact Submodule.zero_mem _
    · have : Tq L (one ∅) = (Tq L (one ∅) X0) • (one ∅ : Fs Λ d) := by ext X; simp [h X X0]
      rw [this]; exact Submodule.smul_mem _ _ (one_mem hJ)
  | zero => simp
  | add u v _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c u _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

/-- **Invariant forms are controlled by the test functions** -/
theorem form_le {a : ℕ} {ε : ℝ} (had : a ≤ d) (hd : 2 * d ≤ Fintype.card Λ)
    (hε : ∀ j, a < j → j ≤ d → ∀ x y : Fin j → Λ, Function.Injective (Sum.elim x y) →
      ∑ π : Equiv.Perm Λ, ‖L (Rt π (gf x y))‖ ^ 2 ≤ ε * ‖(gf x y : Fs Λ d)‖ ^ 2)
    {h k : Fs Λ d} (hh : h ∈ Lv Λ d a) (hk : ∀ u ∈ Lv Λ d a, ⟪k, u⟫ = 0) :
    ∑ π : Equiv.Perm Λ, ‖L (Rt π (h + k))‖ ^ 2 ≤ ∑ π : Equiv.Perm Λ, ‖L (Rt π h)‖ ^ 2 + ε * ‖k‖ ^ 2 := by
  have q : ∀ f, ∑ π : Equiv.Perm Λ, ‖L (Rt π f)‖ ^ 2 = ⟪f, Tq L f⟫ := fun f => by
    rw [Tq_inner]; exact sum_congr rfl fun π _ => (real_inner_self_eq_norm_sq _).symm
  choose μ' hμ using Tq_level L (Λ := Λ) (d := d)
  let μ : ℕ → ℝ := fun j => μ' (j - 1)
  have stab : Tq L h ∈ Lv Λ d a → True := fun _ => trivial
  have h0 : ∀ f ∈ Lv Λ d a, Tq L f ∈ Lv Λ d a := by
    intro f hf
    cases a with
    | zero => exact Tq_zero L f hf
    | succ a =>
      have := Submodule.add_mem _ (Lv_mono (Nat.le_succ a) (hμ a f hf)) (Submodule.smul_mem _ (μ' a) hf)
      rwa [sub_add_cancel] at this
  rw [q, q]
  refine lvl_add (Tq_symm L) Lv_mono (μ := μ) h0 (fun j _ _ f hf => hμ j f hf) (fun j hj hjd => ?_) had Lv_top hh hk
  -- the scalar is read off from a test function
  have hc : Fintype.card (Fin (j + 1) ⊕ Fin (j + 1)) ≤ Fintype.card Λ := by simp; omega
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hc
  set x : Fin (j + 1) → Λ := fun l => i (Sum.inl l)
  set y : Fin (j + 1) → Λ := fun l => i (Sum.inr l)
  have hi : Function.Injective (Sum.elim x y) := by
    have : Sum.elim x y = i := by funext s; cases s <;> rfl
    rw [this]; exact i.injective
  have ne := gf_ne (d := d) hi (by omega) (by omega)
  have h1 := hε (j + 1) (by omega) (by omega) x y hi
  have h2 := orth_Lv (fun J hJ => gf_orth_one hi (d := d) (J := J) (by omega)) _ (hμ j _ (gf_mem x y))
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, sub_eq_zero] at h2
  rw [q, h2] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)
end
end Packets
