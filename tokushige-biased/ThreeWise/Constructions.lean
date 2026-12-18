module

public import ThreeWise.Statements
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace ThreeWise
variable {n t u a b c l : ℕ} {C X : Finset (Fin n)} {F G H : Family n}

@[simp] theorem mem_ball : X ∈ ball C a ↔ (X ∩ C).card ≤ a := by simp [ball]

@[simp] theorem mem_radii : a ∈ radii n t ↔ 3*a ≤ n-t := by
  simp only [radii,mem_filter,mem_range]
  omega

@[simp] theorem mem_params : (l,a,b,c) ∈ params u ↔
    l+a+b+c = u ∧ max a (max b c) ≤ min a (min b c) + 1 := by
  simp only [params,mem_filter,mem_product,mem_range,Balanced]
  omega

def dual (F : Family n) : Family n := F.image (fun X => Xᶜ)

@[simp] theorem mem_dual : X ∈ dual F ↔ Xᶜ ∈ F := by
  simp only [dual,mem_image]
  exact ⟨fun ⟨Y,hy,e⟩ => by rw [← e,compl_compl]; exact hy,
    fun h => ⟨_,h,compl_compl _⟩⟩

@[simp] theorem dual_dual (F : Family n) : dual (dual F) = F := by ext; simp

@[simp] theorem card_dual (F : Family n) : (dual F).card = F.card :=
  card_image_of_injective _ (fun X Y h => by simpa using congrArg (fun Z : Finset (Fin n) => Zᶜ) h)

theorem intersection_iff (ht : t ≤ n) (F : Family n) :
    Intersects t F ↔ Cross (n-t) (dual F) (dual F) (dual F) := by
  constructor
  · intro h X hx Y hy Z hz
    have hh := h _ (mem_dual.mp hx) _ (mem_dual.mp hy) _ (mem_dual.mp hz)
    rw [← compl_union, ← compl_union,card_compl,Fintype.card_fin] at hh
    have := card_finset_fin_le (X ∪ Y ∪ Z)
    omega
  · intro h X hx Y hy Z hz
    have hh := h Xᶜ (by simpa using hx) Yᶜ (by simpa using hy) Zᶜ (by simpa using hz)
    rw [← compl_inter, ← compl_inter,card_compl,Fintype.card_fin] at hh
    omega

@[simp] theorem dual_omissions (C : Finset (Fin n)) (a : ℕ) :
    dual (omissions C a) = ball C a := by
  ext X
  simp [omissions,Finset.sdiff_eq_inter_compl,inter_comm]

private def low (C : Finset (Fin n)) (a : ℕ) :=
  (range (a+1)).biUnion fun j => C.powersetCard j

private theorem mem_low : X ∈ low C a ↔ X ⊆ C ∧ X.card ≤ a := by
  simp only [low,mem_biUnion,mem_range,mem_powersetCard]
  exact ⟨fun ⟨_,h,d,e⟩ => ⟨d,by omega⟩,fun ⟨d,h⟩ => ⟨_,Nat.lt_succ_iff.mpr h,d,rfl⟩⟩

private theorem card_low (C : Finset (Fin n)) (a : ℕ) :
    (low C a).card = S C.card a := by
  unfold low S
  rw [card_biUnion (fun i _ j _ h => pairwise_disjoint_powersetCard C h)]
  simp

theorem card_ball (C : Finset (Fin n)) (a : ℕ) :
    (ball C a).card = 2^(n-C.card) * S C.card a := by
  rw [← card_low]
  have eq : Cᶜ.card = n-C.card := by rw [card_compl,Fintype.card_fin]
  rw [← eq, ← card_powerset, ← card_product]
  apply card_bij' (fun X _ => (X ∩ Cᶜ, X ∩ C)) (fun p _ => p.1 ∪ p.2)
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

theorem rank_zero (C : Finset (Fin n)) : ball C 0 = Cᶜ.powerset := by
  ext X
  simp only [mem_ball,Nat.le_zero,card_eq_zero,mem_powerset,Finset.subset_iff,
    ← disjoint_iff_inter_eq_empty,Finset.disjoint_left,mem_compl]

theorem balls_cross (h : n-C.card+a+b+c ≤ u) :
    Cross u (ball C a) (ball C b) (ball C c) := by
  intro X hx Y hy Z hz
  have hsub : X ∪ Y ∪ Z ⊆ Cᶜ ∪ (X ∩ C) ∪ (Y ∩ C) ∪ (Z ∩ C) := by
    intro x
    simp only [mem_union,mem_inter,mem_compl]
    tauto
  have h1 := card_le_card hsub
  have h2 := card_union_le (Cᶜ ∪ (X ∩ C) ∪ (Y ∩ C)) (Z ∩ C)
  have h3 := card_union_le (Cᶜ ∪ (X ∩ C)) (Y ∩ C)
  have h4 := card_union_le Cᶜ (X ∩ C)
  rw [card_compl,Fintype.card_fin] at h4
  simp only [mem_ball] at hx hy hz
  omega

theorem radius_attains (ht : t ≤ n) (ha : a ∈ radii n t) (hc : C.card = t+3*a) :
    Intersects t (omissions C a) ∧ (omissions C a).card = value n t a := by
  have := mem_radii.mp ha
  rw [intersection_iff ht, ← card_dual (omissions C a), dual_omissions, card_ball, hc]
  exact ⟨balls_cross (by omega), by unfold value; rw [Nat.sub_sub]⟩

theorem optimal_attains (ht : t ≤ n) (h : OptimalForm t F) :
    Intersects t F ∧ F.card = D n t := by
  obtain ⟨a,ha,e,C,hc,rfl⟩ := h
  rw [← e]
  exact radius_attains ht ha hc

theorem attainment (ht : t ≤ n) : ∃ F : Family n, Intersects t F ∧ F.card = D n t := by
  obtain ⟨a,ha,e⟩ := exists_mem_eq_sup (radii n t) ⟨0, by simp⟩ (value n t)
  have := mem_radii.mp ha
  obtain ⟨C,hc⟩ := powersetCard_nonempty.mpr
    (show t+3*a ≤ (univ : Finset (Fin n)).card by rw [card_fin]; omega)
  exact ⟨_,optimal_attains ht ⟨a,ha,e.symm,C,(mem_powersetCard.mp hc).2,rfl⟩⟩

theorem product_attains (hu : u < n) (hp : (l,a,b,c) ∈ params u) (hc : C.card = n-l) :
    Admissible u (ball C a) (ball C b) (ball C c) ∧
    (ball C a).card * (ball C b).card * (ball C c).card = productValue n (l,a,b,c) := by
  have := (mem_params.mp hp).1
  refine ⟨⟨⟨∅,by simp⟩,⟨∅,by simp⟩,⟨∅,by simp⟩,balls_cross (by omega)⟩,?_⟩
  simp only [card_ball,hc,show n-(n-l) = l by omega,productValue,
    show (8:ℕ) = 2^3 by decide, ← pow_mul, Nat.mul_comm 3 l]
  rw [pow_mul]
  ring

theorem canonical_attains (hu : u < n) (h : Canonical u F G H) :
    Admissible u F G H ∧ F.card*G.card*H.card = M n u := by
  obtain ⟨l,a,b,c,hp,e,C,hc,rfl,rfl,rfl⟩ := h
  rw [← e]
  exact product_attains hu hp hc

theorem product_attainment (hu : u < n) :
    ∃ F G H : Family n, Admissible u F G H ∧ F.card*G.card*H.card = M n u := by
  obtain ⟨⟨l,a,b,c⟩,hp,e⟩ := exists_mem_eq_sup (params u) ⟨(u,0,0,0), by simp⟩ (productValue n)
  obtain ⟨C,hc⟩ := powersetCard_nonempty.mpr
    (show n-l ≤ (univ : Finset (Fin n)).card by rw [card_fin]; omega)
  exact ⟨_,_,_,canonical_attains hu ⟨l,a,b,c,hp,e.symm,C,(mem_powersetCard.mp hc).2,rfl,rfl,rfl⟩⟩

end ThreeWise
