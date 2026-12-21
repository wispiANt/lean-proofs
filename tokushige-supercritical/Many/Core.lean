module

-- Apache-2.0. Extracts from Many.Defs, Union, Weight, Single and Bias.
-- Trimmed to the complement, ball and single-family arguments.
public import Many.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


open Finset
namespace EF
variable {n r t u l : ℕ}
def omissions (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (C \ X).card ≤ a
def S {R : Type} [CommSemiring R] (w : R) (m a : ℕ) : R :=
  ∑ j ∈ range (a+1), (m.choose j : R) * w^j
def single {R : Type} [CommSemiring R] (w : R) (r n t a : ℕ) : R :=
  (1+w)^(n-t-r*a) * S w (t+r*a) a
def Shape (r t a : ℕ) (F : Family n) : Prop :=
  ∃ C : PointSet n, C.card = t+r*a ∧ F = omissions C a
def UnionBound (u : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) → (univ.biUnion X).card ≤ u

def dual (F : Family n) : Family n := F.image (fun X => Xᶜ)

@[simp] theorem mem_dual {X : PointSet n} {F : Family n} : X ∈ dual F ↔ Xᶜ ∈ F := by
  simp only [dual, mem_image]
  exact ⟨fun ⟨Y,hy,e⟩ => by rw [← e,compl_compl]; exact hy,
    fun h => ⟨_,h,compl_compl _⟩⟩

@[simp] theorem dual_dual (F : Family n) : dual (dual F) = F := by ext; simp

@[simp] theorem card_dual (F : Family n) : (dual F).card = F.card :=
  card_image_of_injective _ (fun X Y h => by simpa using congrArg (fun Z : PointSet n => Zᶜ) h)

theorem cross_iff (ht : t ≤ n) (F : Fin r → Family n) :
    Cross t F ↔ UnionBound (n-t) (fun i => dual (F i)) := by
  constructor
  · intro h X hx
    have hh := h (fun i => (X i)ᶜ) (fun i => mem_dual.mp (hx i))
    rw [show (univ.filter fun x => ∀ i, x ∈ (X i)ᶜ) = (univ.biUnion X)ᶜ by ext; simp,
      card_compl, Fintype.card_fin] at hh
    have := card_finset_fin_le (univ.biUnion X)
    omega
  · intro h X hx
    have hh := h (fun i => (X i)ᶜ) (fun i => by simpa using hx i)
    rw [show (univ.filter fun x => ∀ i, x ∈ X i) =
      (univ.biUnion fun i => (X i)ᶜ)ᶜ by ext; simp, card_compl, Fintype.card_fin]
    omega

def ball (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (X ∩ C).card ≤ a

@[simp] theorem mem_ball {X C : PointSet n} {a : ℕ} :
    X ∈ ball C a ↔ (X ∩ C).card ≤ a := by simp [ball]

@[simp] theorem dual_omissions (C : PointSet n) (a : ℕ) :
    dual (omissions C a) = ball C a := by
  ext X
  simp [omissions, Finset.sdiff_eq_inter_compl, inter_comm]

theorem balls_union (C : PointSet n) (a : Fin r → ℕ)
    (h : n-C.card + ∑ i, a i ≤ u) : UnionBound u (fun i => ball C (a i)) := by
  intro X hx
  have sub : univ.biUnion X ⊆ Cᶜ ∪ univ.biUnion (fun i => X i ∩ C) := by
    intro x he
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp he
    by_cases hc : x ∈ C
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hm,hc⟩⟩))
    exact mem_union.mpr (.inl (mem_compl.mpr hc))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (le_trans ?_ h))
  rw [card_compl, Fintype.card_fin]
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun i _ => mem_ball.mp (hx i))) _

variable {n r t l : ℕ} {C X : PointSet n} {a : ℕ}
variable {R : Type} [CommSemiring R]

def weight (w : R) (F : Family n) := ∑ X ∈ F, w^X.card

@[simp] theorem weight_one (F : Family n) : weight (1 : ℕ) F = F.card := by
  simp [weight]

def low (C : Finset (Fin n)) (a : ℕ) :=
  (range (a+1)).biUnion fun j => C.powersetCard j

theorem mem_low : X ∈ low C a ↔ X ⊆ C ∧ X.card ≤ a := by
  simp only [low,mem_biUnion,mem_range,mem_powersetCard]
  exact ⟨fun ⟨_,h,d,e⟩ => ⟨d,by omega⟩,fun ⟨d,h⟩ => ⟨_,Nat.lt_succ_iff.mpr h,d,rfl⟩⟩

theorem weight_low (w : R) (C : PointSet n) (a : ℕ) :
    weight w (low C a) = S w C.card a := by
  unfold weight low S
  rw [sum_biUnion (fun i _ j _ h => pairwise_disjoint_powersetCard C h)]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _X ∈ C.powersetCard i, w^i :=
      sum_congr rfl fun X hx => by rw [(mem_powersetCard.mp hx).2]
    _ = _ := by simp

theorem weight_ball (w : R) (C : PointSet n) (a : ℕ) :
    weight w (ball C a) = (1+w)^(n-C.card) * S w C.card a := by
  have free : weight w Cᶜ.powerset = (1+w)^(n-C.card) := by
    simpa [weight,card_compl,add_comm] using sum_pow_mul_eq_add_pow w 1 Cᶜ
  rw [← weight_low, ← free]
  unfold weight
  rw [sum_mul_sum]
  rw [← sum_product']
  apply sum_bij' (fun X _ => (X ∩ Cᶜ, X ∩ C)) (fun p _ => p.1 ∪ p.2)
  · intro X h
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_low.mpr ⟨inter_subset_right,mem_ball.mp h⟩⟩
  · rintro ⟨Y,Z⟩ h
    obtain ⟨hy,hz⟩ := mem_product.mp h
    have hy := mem_powerset.mp hy
    obtain ⟨hz,hc⟩ := mem_low.mp hz
    apply mem_ball.mpr
    change ((Y ∪ Z) ∩ C).card ≤ a
    exact (card_le_card (show (Y ∪ Z) ∩ C ⊆ Z from fun x hx => by
      obtain ⟨hu,hc⟩ := mem_inter.mp hx
      exact (mem_union.mp hu).resolve_left fun h => mem_compl.mp (hy h) hc)).trans hc
  · intro X _
    ext
    simp only [mem_union,mem_inter,mem_compl]
    tauto
  · rintro ⟨Y,Z⟩ h
    obtain ⟨hy,hz⟩ := mem_product.mp h
    have hy : Y ⊆ Cᶜ := mem_powerset.mp hy
    have hz : Z ⊆ C := (mem_low.mp hz).1
    apply Prod.ext <;> ext x <;> simp only [mem_union,mem_inter,mem_compl]
    all_goals
      have hm : x ∈ Y → x ∉ C := fun h => mem_compl.mp (hy h)
      have hn : x ∈ Z → x ∈ C := fun h => hz h
      tauto
  · intro X _
    change w^X.card = w^(X ∩ Cᶜ).card * w^(X ∩ C).card
    rw [← pow_add, ← sdiff_eq_inter_compl, add_comm, card_inter_add_card_sdiff]

variable {n r t u a : ℕ} {F : Family n}

theorem Shape.cross (hs : Shape r t a F) (ht : t ≤ n) : Cross t (fun _ : Fin r => F) := by
  obtain ⟨C,hc,rfl⟩ := hs
  apply (cross_iff ht _).mpr
  simp only [dual_omissions]
  apply balls_union
  have h := card_finset_fin_le C
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hc]
  omega

theorem Shape.weight {R : Type} [CommSemiring R] (hs : Shape r t a F) (w : R) :
    EF.weight w (dual F) = single w r n t a := by
  obtain ⟨C,hc,rfl⟩ := hs
  rw [dual_omissions,weight_ball,hc,single,Nat.sub_add_eq]

variable {n r t l : ℕ} {p : ℝ}

theorem measure_dual (hp : 0 < p) (F : Family n) :
    μ p F = p^n * weight (odds p) (dual F) := by
  unfold μ weight dual
  rw [sum_image (fun X _ Y _ he => by
    simpa using congrArg (fun Z : PointSet n => Zᶜ) he), mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [card_compl, Fintype.card_fin, odds, div_pow]
  conv_rhs =>
    lhs
    rw [← Nat.add_sub_of_le (card_finset_fin_le X), pow_add]
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]

theorem Shape.measure {F : Family n} {a : ℕ} (hs : Shape r t a F) (hp : 0 < p) :
    μ p F = p^n * single (odds p) r n t a := by rw [measure_dual hp,hs.weight]

end EF
