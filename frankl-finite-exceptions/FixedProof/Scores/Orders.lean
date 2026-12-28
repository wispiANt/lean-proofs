module

public import Joined.Last.Avg
public import Joined.Last.Levels
public import Joined.Last.LevelsB
public import Joined.Last.LevelsD
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Joined.Last.LevelsF
public import Joined.Last.LevelsE
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Uniform orders of a finite set

`Od U` is the type of the orders of the finite set `U`. The image of a fixed set of positions under a uniform order is a uniform
subset, two disjoint sets of positions give a uniform pair of disjoint subsets, and two sets of positions with one common position
give a uniform pair with one common label. `decor` is the resulting form of Lemma 24 (c).
-/

open Finset
open scoped BigOperators

namespace Last
open Lev

variable {α : Type*} [DecidableEq α]

/-- the orders of `U` -/
abbrev Od (U : Finset α) := Fin U.card ≃ U

instance (U : Finset α) : Nonempty (Od U) := ⟨U.equivFin.symm⟩

/-- the labels at the positions `P` -/
def Od.im {U : Finset α} (w : Od U) (P : Finset (Fin U.card)) : Finset α := P.image fun i => (w i : α)

variable {U : Finset α}

theorem Od.inj (w : Od U) : Function.Injective fun i => (w i : α) := fun _ _ h => w.injective (Subtype.ext h)

theorem Od.im_sub (w : Od U) (P : Finset (Fin U.card)) : w.im P ⊆ U := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  exact (w i).2

theorem Od.card_im (w : Od U) (P : Finset (Fin U.card)) : (w.im P).card = P.card := card_image_of_injective _ w.inj

theorem Od.im_mem (w : Od U) (P : Finset (Fin U.card)) : w.im P ∈ powersetCard P.card U :=
  mem_powersetCard.2 ⟨w.im_sub P, w.card_im P⟩

theorem Od.im_inter (w : Od U) (P Q : Finset (Fin U.card)) : w.im (P ∩ Q) = w.im P ∩ w.im Q := image_inter _ _ w.inj

theorem Od.im_union (w : Od U) (P Q : Finset (Fin U.card)) : w.im (P ∪ Q) = w.im P ∪ w.im Q := image_union _ _

theorem Od.im_sdiff (w : Od U) (P Q : Finset (Fin U.card)) : w.im (P \ Q) = w.im P \ w.im Q := image_sdiff _ _ w.inj

theorem Od.im_univ (w : Od U) : w.im univ = U := by
  apply eq_of_subset_of_card_le (w.im_sub _)
  rw [w.card_im, card_univ, Fintype.card_fin]

theorem Od.mem_im (w : Od U) {P : Finset (Fin U.card)} {i : Fin U.card} : (w i : α) ∈ w.im P ↔ i ∈ P := by
  constructor
  · intro h
    obtain ⟨j, hj, h⟩ := mem_image.1 h
    rwa [← w.inj h]
  · exact fun h => mem_image_of_mem _ h

/-- two colourings with the same numbers of each colour differ by a bijection -/
theorem exists_equiv_colour {A B ι : Type*} [Fintype A] [Fintype B] [DecidableEq ι] (c : A → ι) (c' : B → ι)
    (h : ∀ i, Fintype.card {a // c a = i} = Fintype.card {b // c' b = i}) : ∃ e : A ≃ B, ∀ a, c' (e a) = c a := by
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight fun i => Fintype.equivOfCardEq (h i)).trans (Equiv.sigmaFiberEquiv c')), fun a => ?_⟩
  simp only [Equiv.trans_apply]
  exact ((Fintype.equivOfCardEq (h (c a))) ⟨a, rfl⟩).2

/-- two pairs of subsets with the same sizes are images of each other -/
theorem exists_perm_pair {X Y X' Y' : Finset α} (hX : X ⊆ U) (hY : Y ⊆ U) (hX' : X' ⊆ U) (hY' : Y' ⊆ U)
    (h1 : X.card = X'.card) (h2 : Y.card = Y'.card) (h3 : (X ∩ Y).card = (X' ∩ Y').card) :
    ∃ g : Equiv.Perm U, ∀ a : U, ((g a : α) ∈ X' ↔ (a : α) ∈ X) ∧ ((g a : α) ∈ Y' ↔ (a : α) ∈ Y) := by
  have key : ∀ (S : Finset α) (p : α → Prop) [DecidablePred p], (∀ x, p x ∧ x ∈ U ↔ x ∈ S) →
      Fintype.card {a : U // p a} = S.card := by
    intro S p _ hS
    rw [Fintype.card_subtype, ← card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
    rw [← hS]
  obtain ⟨g, hg⟩ := exists_equiv_colour (fun a : U => (decide ((a : α) ∈ X), decide ((a : α) ∈ Y)))
    (fun a : U => (decide ((a : α) ∈ X'), decide ((a : α) ∈ Y'))) (by
      have e1 := card_sdiff_add_card_inter X Y
      have e2 := card_sdiff_add_card_inter X' Y'
      have e3 := card_sdiff_add_card_inter Y X
      have e4 := card_sdiff_add_card_inter Y' X'
      rw [inter_comm] at e3 e4
      have e5 := card_union_add_card_inter X Y
      have e6 := card_union_add_card_inter X' Y'
      have e7 := card_sdiff_add_card_eq_card (union_subset hX hY)
      have e8 := card_sdiff_add_card_eq_card (union_subset hX' hY')
      have mk : ∀ (X Y : Finset α), X ⊆ U → Y ⊆ U → ∀ i : Bool × Bool,
          Fintype.card {a : U // (decide ((a : α) ∈ X), decide ((a : α) ∈ Y)) = i} =
            (match i with
              | (true, true) => X ∩ Y | (true, false) => X \ Y | (false, true) => Y \ X | (false, false) => U \ (X ∪ Y)).card := by
        intro X Y hX hY i
        apply key _ fun x => (decide (x ∈ X), decide (x ∈ Y)) = i
        intro x
        have := @hX x
        have := @hY x
        rcases i with ⟨_ | _, _ | _⟩ <;> simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, mem_inter, mem_sdiff,
          mem_union] <;> tauto
      intro i
      rw [mk X Y hX hY, mk X' Y' hX' hY']
      rcases i with ⟨_ | _, _ | _⟩ <;> simp only <;> omega)
  refine ⟨g, fun a => ?_⟩
  have := hg a
  simp only [Prod.mk.injEq, decide_eq_decide] at this
  exact this

theorem im_trans (w : Od U) (g : Equiv.Perm U) {P : Finset (Fin U.card)} {X' : Finset α} (hX' : X' ⊆ U)
    (h : ∀ a : U, (g a : α) ∈ X' ↔ (a : α) ∈ w.im P) : Od.im (w.trans g) P = X' := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact (h (w i)).2 (w.mem_im.2 hi)
  · intro hx
    obtain ⟨i, hi⟩ := (w.trans g).surjective ⟨x, hX' hx⟩
    have e : ((w.trans g) i : α) = x := by rw [hi]
    rw [← e]
    apply (Od.mem_im (w.trans g)).2
    apply w.mem_im.1
    apply (h (w i)).1
    show ((w.trans g) i : α) ∈ X'
    rwa [e]

/-- the pairs of subsets of sizes `p`, `q` with `c` common labels -/
def pairs (U : Finset α) (p q c : ℕ) : Finset (Finset α × Finset α) :=
  (powersetCard p U ×ˢ powersetCard q U).filter fun Z => (Z.1 ∩ Z.2).card = c

/-- the joint law of the labels at two sets of positions -/
theorem expect_pair (P Q : Finset (Fin U.card)) (f : Finset α → Finset α → ℝ) :
    𝔼 w : Od U, f (w.im P) (w.im Q) = 𝔼 Z ∈ pairs U P.card Q.card (P ∩ Q).card, f Z.1 Z.2 := by
  classical
  have mem : ∀ w : Od U, (w.im P, w.im Q) ∈ pairs U P.card Q.card (P ∩ Q).card := by
    intro w
    refine mem_filter.2 ⟨mem_product.2 ⟨w.im_mem P, w.im_mem Q⟩, ?_⟩
    rw [← w.im_inter, w.card_im]
  let w₀ : Od U := U.equivFin.symm
  refine expect_fiber (U := (univ : Finset (Od U))) (V := pairs U P.card Q.card (P ∩ Q).card) (fun w => (w.im P, w.im Q)) (fun w _ => mem w)
    (q := (univ.filter fun w : Od U => (w.im P, w.im Q) = (w₀.im P, w₀.im Q)).card) ?_ ?_ (fun Z => f Z.1 Z.2)
  · exact card_pos.2 ⟨w₀, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  · intro Z hZ
    obtain ⟨hZ1, hZ2⟩ := mem_filter.1 hZ
    obtain ⟨h1, h2⟩ := mem_product.1 hZ1
    obtain ⟨a1, a2⟩ := mem_powersetCard.1 h1
    obtain ⟨b1, b2⟩ := mem_powersetCard.1 h2
    obtain ⟨g, hg⟩ := exists_perm_pair (U := U) (X := w₀.im P) (Y := w₀.im Q) (X' := Z.1) (Y' := Z.2) (w₀.im_sub _) (w₀.im_sub _) a1 b1
      (by rw [w₀.card_im, a2]) (by rw [w₀.card_im, b2]) (by rw [← w₀.im_inter, w₀.card_im, hZ2])
    symm
    refine card_bij (fun w _ => w.trans g) ?_ ?_ ?_
    · intro w hw
      have hw := (mem_filter.1 hw).2
      simp only [Prod.mk.injEq] at hw
      refine mem_filter.2 ⟨mem_univ _, Prod.ext ?_ ?_⟩
      · exact im_trans w g a1 (fun a => by rw [hw.1]; exact (hg a).1)
      · exact im_trans w g b1 (fun a => by rw [hw.2]; exact (hg a).2)
    · intro w _ w' _ h
      ext i
      have := congrArg (fun e : Od U => g.symm (e i)) h
      simpa using this
    · intro w hw
      have hw := (mem_filter.1 hw).2
      refine ⟨w.trans g.symm, mem_filter.2 ⟨mem_univ _, ?_⟩, by ext i; simp⟩
      have e1 : w.im P = Z.1 := congrArg Prod.fst hw
      have e2 : w.im Q = Z.2 := congrArg Prod.snd hw
      refine Prod.ext ?_ ?_
      · refine im_trans w g.symm (w₀.im_sub _) (fun a => ?_)
        rw [e1, ← (hg (g.symm a)).1, Equiv.apply_symm_apply]
      · refine im_trans w g.symm (w₀.im_sub _) (fun a => ?_)
        rw [e2, ← (hg (g.symm a)).2, Equiv.apply_symm_apply]

/-- one set of positions -/
theorem expect_im (P : Finset (Fin U.card)) (f : Finset α → ℝ) :
    𝔼 w : Od U, f (w.im P) = 𝔼 X ∈ powersetCard P.card U, f X := by
  classical
  let w₀ : Od U := U.equivFin.symm
  refine expect_fiber (U := (univ : Finset (Od U))) (V := powersetCard P.card U) (fun w => w.im P) (fun w _ => w.im_mem P)
    (q := (univ.filter fun w : Od U => w.im P = w₀.im P).card) ?_ ?_ f
  · exact card_pos.2 ⟨w₀, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  · intro Z hZ
    obtain ⟨a1, a2⟩ := mem_powersetCard.1 hZ
    obtain ⟨g, hg⟩ := exists_perm_pair (U := U) (X := w₀.im P) (Y := w₀.im P) (X' := Z) (Y' := Z) (w₀.im_sub _) (w₀.im_sub _) a1 a1
      (by rw [w₀.card_im, a2]) (by rw [w₀.card_im, a2]) (by rw [inter_self, inter_self, w₀.card_im, a2])
    symm
    refine card_bij (fun w _ => w.trans g) ?_ ?_ ?_
    · intro w hw
      have hw := (mem_filter.1 hw).2
      exact mem_filter.2 ⟨mem_univ _, im_trans w g a1 (fun a => by rw [hw]; exact (hg a).1)⟩
    · intro w _ w' _ h
      ext i
      have := congrArg (fun e : Od U => g.symm (e i)) h
      simpa using this
    · intro w hw
      have hw := (mem_filter.1 hw).2
      refine ⟨w.trans g.symm, mem_filter.2 ⟨mem_univ _, ?_⟩, by ext i; simp⟩
      refine im_trans w g.symm (w₀.im_sub _) (fun a => ?_)
      rw [hw, ← (hg (g.symm a)).1, Equiv.apply_symm_apply]

/-- the number of `q`-subsets with `c` labels in a fixed `p`-subset -/
theorem card_meet {X : Finset α} {p q c : ℕ} (hX : X ∈ powersetCard p U) {X' : Finset α} (hX' : X' ∈ powersetCard p U) :
    ((powersetCard q U).filter fun Y => (X ∩ Y).card = c).card = ((powersetCard q U).filter fun Y => (X' ∩ Y).card = c).card := by
  obtain ⟨a1, a2⟩ := mem_powersetCard.1 hX
  obtain ⟨b1, b2⟩ := mem_powersetCard.1 hX'
  obtain ⟨g, hg⟩ := exists_perm_pair (U := U) (X := X) (Y := X) (X' := X') (Y' := X') a1 a1 b1 b1 (by omega) (by omega)
    (by rw [inter_self, inter_self]; omega)
  let G : Equiv.Perm α := g.ofSubtype
  have hG : ∀ a (h : a ∈ U), G a = (g ⟨a, h⟩ : α) := fun a h => Equiv.Perm.ofSubtype_apply_of_mem g h
  have hGU : U.image G = U := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      rw [hG a ha]
      exact (g _).2
    · rw [card_image_of_injective _ G.injective]
  have hGX : X.image G = X' := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      rw [hG a (a1 ha)]
      exact (hg ⟨a, a1 ha⟩).1.2 ha
    · rw [card_image_of_injective _ G.injective]; omega
  refine card_bij (fun Y _ => Y.image G) ?_ (fun Y _ Y' _ h => image_injective G.injective h) ?_
  · intro Y hY
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, by rw [card_image_of_injective _ G.injective, h4]⟩, ?_⟩
    · rw [← hGU]; exact image_subset_image h3
    · rw [← hGX, ← image_inter _ _ G.injective, card_image_of_injective _ G.injective, h2]
  · intro Y hY
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    have e : (Y.image G.symm).image G = Y := by
      rw [image_image]; simp
    refine ⟨Y.image G.symm, mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, by rw [card_image_of_injective _ G.symm.injective, h4]⟩, ?_⟩, e⟩
    · have := image_subset_image (f := G.symm) (h3.trans hGU.ge)
      rwa [image_image, Equiv.symm_comp_self, image_id] at this
    · rw [← card_image_of_injective _ G.injective, image_inter _ _ G.injective, e, hGX, h2]

/-- the joint law as an iterated mean -/
theorem expect_pair' (P Q : Finset (Fin U.card)) (f : Finset α → Finset α → ℝ) :
    𝔼 w : Od U, f (w.im P) (w.im Q) =
      𝔼 X ∈ powersetCard P.card U, 𝔼 Y ∈ (powersetCard Q.card U).filter (fun Y => (X ∩ Y).card = (P ∩ Q).card), f X Y := by
  classical
  have h₀ : Od.im (U := U) U.equivFin.symm P ∈ powersetCard P.card U := Od.im_mem _ P
  rw [expect_pair, expect_sigma_const _ (fun X => (powersetCard Q.card U).filter fun Y => (X ∩ Y).card = (P ∩ Q).card)
    (fun X hX => card_meet hX h₀) fun x => f x.1 x.2]
  refine expect_bij' (fun Z _ => ⟨Z.1, Z.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro Z hZ
    simp only [pairs, mem_filter, mem_product] at hZ
    simp only [mem_sigma, mem_filter]
    tauto
  · intro Z hZ
    simp only [mem_sigma, mem_filter] at hZ
    simp only [pairs, mem_filter, mem_product]
    tauto

theorem filter_disjoint {X : Finset α} (q : ℕ) :
    (powersetCard q U).filter (fun Y => (X ∩ Y).card = 0) = powersetCard q (U \ X) := by
  ext Y
  simp only [mem_filter, mem_powersetCard, card_eq_zero, subset_sdiff, ← disjoint_iff_inter_eq_empty]
  rw [disjoint_comm]; tauto

/-- disjoint positions -/
theorem expect_dis {P Q : Finset (Fin U.card)} (h : Disjoint P Q) (f : Finset α → Finset α → ℝ) :
    𝔼 w : Od U, f (w.im P) (w.im Q) = 𝔼 X ∈ powersetCard P.card U, 𝔼 Y ∈ powersetCard Q.card (U \ X), f X Y := by
  rw [expect_pair', disjoint_iff_inter_eq_empty.1 h]
  refine expect_congr rfl fun X _ => ?_
  rw [card_empty, ← filter_disjoint]

/-- one common position -/
theorem expect_one {P Q : Finset (Fin U.card)} (h : (P ∩ Q).card = 1) (f : Finset α → ℝ) (g : Finset α → ℝ) :
    𝔼 w : Od U, f (w.im P) * g (w.im Q) = 𝔼 X ∈ powersetCard P.card U, f X * oneMean U Q.card g X := by
  rw [expect_pair' P Q fun X Y => f X * g Y, h]
  exact expect_congr rfl fun X _ => by rw [oneMean, ← expect_eq_sum_div_card, mul_expect]

theorem expect_dis_mul {P Q : Finset (Fin U.card)} (h : Disjoint P Q) (f : Finset α → ℝ) (g : Finset α → ℝ) :
    𝔼 w : Od U, f (w.im P) * g (w.im Q) = 𝔼 X ∈ powersetCard P.card U, f X * disMean U Q.card g X := by
  rw [expect_dis h fun X Y => f X * g Y]
  exact expect_congr rfl fun X _ => by rw [disMean, ← expect_eq_sum_div_card, mul_expect]

/-- Cauchy's inequality for averages -/
theorem expect_mul_sq_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (𝔼 i ∈ s, f i * g i) ^ 2 ≤ (𝔼 i ∈ s, f i ^ 2) * 𝔼 i ∈ s, g i ^ 2 := by
  simp only [expect_eq_sum_div_card]
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq s f g) (sq_nonneg _)

theorem abs_expect_mul_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |𝔼 i ∈ s, f i * g i| ≤ √(𝔼 i ∈ s, f i ^ 2) * √(𝔼 i ∈ s, g i ^ 2) := by
  rw [← Real.sqrt_mul (expect_nonneg fun i _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (expect_mul_sq_le s f g)

/-- **Decorrelation.** The mean of `φ` at the positions `P` times `ψ` at the positions `Q` changes by `O(1/|U|)` if `Q` is replaced by a set
of positions that shares one position with `P`. -/
theorem decor {p₁ : ℝ} (hp : 0 < p₁) (hU : 0 < U.card) {P Q Q' : Finset (Fin U.card)} (h : Disjoint P Q) (h' : (P ∩ Q').card = 1)
    (hQ : Q'.card = Q.card) (hP1 : p₁ * U.card ≤ P.card) (hQ1 : p₁ * U.card ≤ Q.card)
    (hPQ : (P.card : ℝ) + Q.card + p₁ * U.card ≤ U.card) (φ ψ : Finset α → ℝ) :
    |𝔼 w : Od U, φ (w.im P) * (ψ (w.im Q') - ψ (w.im Q))| ≤
      1 / (p₁ ^ 4 * U.card) * (√(𝔼 w : Od U, φ (w.im P) ^ 2) * √(𝔼 w : Od U, ψ (w.im Q) ^ 2)) := by
  have e : 𝔼 w : Od U, φ (w.im P) * (ψ (w.im Q') - ψ (w.im Q)) =
      𝔼 X ∈ powersetCard P.card U, φ X * (oneMean U Q.card ψ X - disMean U Q.card ψ X) := by
    simp only [mul_sub, expect_sub_distrib]
    rw [expect_one h', expect_dis_mul h, hQ]
  rw [e, expect_im P fun X => φ X ^ 2, expect_im Q fun X => ψ X ^ 2]
  refine (abs_expect_mul_le _ _ _).trans ?_
  have hc := one_sub_dis hp hP1 hQ1 hU hPQ ψ
  rw [← oneMean_eq, ← disMean_eq] at hc
  have c0 : 0 ≤ 1 / (p₁ ^ 4 * U.card) := by positivity
  have hc' : √(𝔼 X ∈ powersetCard P.card U, (oneMean U Q.card ψ X - disMean U Q.card ψ X) ^ 2) ≤
      1 / (p₁ ^ 4 * U.card) * √(𝔼 X ∈ powersetCard Q.card U, ψ X ^ 2) := by
    rw [← Real.sqrt_sq c0, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hc
  calc _ ≤ √(𝔼 X ∈ powersetCard P.card U, φ X ^ 2) * (1 / (p₁ ^ 4 * U.card) * √(𝔼 X ∈ powersetCard Q.card U, ψ X ^ 2)) :=
        mul_le_mul_of_nonneg_left hc' (Real.sqrt_nonneg _)
    _ = _ := by ring

end Last
