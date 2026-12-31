module
public import AsymmetricCovering.ProductMove
public import AsymmetricCovering.Transfer
import Mathlib.Tactic.Abel
set_option synthInstance.maxSize 4096

/-! Compare distinct frozen outputs to actual upward labels pointwise. -/
@[expose] public section
namespace AsymmetricCovering
open Finset Recode Prefix
noncomputable section

theorem pack_insert {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    (x y : Blocks D n) (h : reaches x y 1) :
    ∃ i ∉ pack x, pack y = insert i (pack x) := by
  obtain ⟨hs,hc⟩ := pack_reaches h
  have ne : pack y ≠ pack x := by
    intro he
    have hp := (Fintype.bijective_iff_surjective_and_card pack).mpr
      ⟨pack_surj (t := n) (D := D),by rw [blocks_card]; simp [Word]⟩
    have : y = x := hp.injective he
    subst y
    simpa using h.2
  have hn : (pack y \ pack x).Nonempty :=
    sdiff_nonempty.mpr (fun he => ne (Subset.antisymm he hs))
  obtain ⟨i,hi⟩ := card_eq_one.mp (le_antisymm hc (card_pos.mpr hn))
  have he := sdiff_union_of_subset hs
  rw [hi,singleton_union] at he
  exact ⟨i,(mem_sdiff.mp (hi.symm ▸ mem_singleton_self i)).2,he.symm⟩

namespace Geometry.Tower
variable {F I K U : Type} [Field F] [Field I] [Field K] [AddCommGroup U]
  [DecidableEq I] [DecidableEq K] [DecidableEq F] [DecidableEq U]
  [Fintype I] [Fintype K] [Fintype Fˣ] [Fintype U]
variable {n Q L H : ℕ} (T : Tower F I K) (e : Fin Q ≃ F) (g : Fin L ≃ U)
  (f : Word n → Fin Q × Fin L) (s : I × K → Seed F U)
  (B : I × K → Word n → Set (Move F U))
  (Φ : State I K U → Exclusions F I K U → Fin H)
  (ω : State I K U)

def tableAt (x : Blocks (I × K) n) : Exclusions F I K U := fun b => B b (x b)

def prodLabel (x : Blocks (I × K) n) : Fin Q × Fin H :=
  (e.symm (codeSum e f s x),Φ (ω + T.stateSum e g f s x) (tableAt B x))

def unpack : Word (Fintype.card (I × K)*n) → Blocks (I × K) n :=
  Function.surjInv pack_surj

def cubeLabel := T.prodLabel e g f s B Φ ω ∘ unpack

omit [DecidableEq U] [DecidableEq F] [Fintype Fˣ] [Fintype U] in
theorem cube_pack (x : Blocks (I × K) n) :
    T.cubeLabel e g f s B Φ ω (pack x) = T.prodLabel e g f s B Φ ω x := by
  have hp := (Fintype.bijective_iff_surjective_and_card pack).mpr
    ⟨pack_surj (t := n) (D := I × K),by rw [blocks_card]; simp [Word]⟩
  exact congrArg _ (hp.injective (Function.surjInv_eq pack_surj (pack x)))

def translated (X : State I K U) (a : (I × K) × Move F U) :=
  X + T.delta (T.act a.1 a.2)

def frozen (X : State I K U) (E : Exclusions F I K U) (a : (I × K) × Move F U) :=
  (a.2.1,Φ (T.translated X a) E)

def exceptions (query : State I K U → Finset (I × K)) (X : State I K U) :=
  univ.filter fun a : (I × K) × Move F U => a.1 ∈ query (T.translated X a)

theorem frozen_bound (x : Blocks (I × K) n) (P : Finset ((I × K) × Move F U))
    (hP : ∀ a ∈ P, a.2 ∈ available e g f (x a.1) (s a.1))
    (query : State I K U → Finset (I × K))
    (hΦ : ∀ X E E', (∀ b ∈ query X, E b = E' b) → Φ X E = Φ X E') :
    let X := ω + T.stateSum e g f s x
    (P.image (T.frozen Φ X (tableAt B x))).card ≤
      (Labeling.distinctUp (T.cubeLabel e g f s B Φ ω) (pack x)).card +
      (T.exceptions query X).card := by
  intro X
  let Fz := T.frozen Φ X (tableAt B x)
  let C := T.cubeLabel e g f s B Φ ω
  let p := codeSum e f s x
  let out : Fˣ × Fin H → Fin Q × Fin H := fun a => (e.symm (p+a.1),a.2)
  have ho : Function.Injective out := by
    intro a b h
    exact Prod.ext (Units.ext (add_left_cancel (e.symm.injective (congrArg Prod.fst h))))
      (congrArg (fun v : Fin Q × Fin H => v.2) h)
  have hs : (P.image Fz).image out ⊆
      Labeling.distinctUp C (pack x) ∪ (T.exceptions query X).image (out ∘ Fz) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    by_cases hb : a.1 ∈ query (T.translated X a)
    · exact mem_union_right _ (mem_image_of_mem (out ∘ Fz) (mem_filter.mpr ⟨mem_univ _,hb⟩))
    obtain ⟨z,hz,hp,hst,hlocal⟩ := T.product_move e g f s x a.1 a.2 (hP a ha)
    obtain ⟨i,hi,hiz⟩ := pack_insert x z hz
    have ht : Φ (T.translated X a) (tableAt B z) = Φ (T.translated X a) (tableAt B x) := by
      refine hΦ _ _ _ fun b h => ?_
      exact congrArg (B b) (hlocal b (fun he => hb (he ▸ h)))
    apply mem_union_left
    apply mem_filter.mpr
    constructor
    · refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,?_⟩
      rw [← hiz]
      unfold C
      rw [cube_pack,prodLabel,hp,hst,← add_assoc]
      exact Prod.ext rfl ht
    · unfold C
      rw [cube_pack]
      change e.symm (p + (a.2.1:F)) ≠ e.symm p
      exact e.symm.injective.ne (by simp)
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [card_image_of_injective _ ho] at hh
  exact hh

variable (query : State I K U → Finset (I × K))

omit [DecidableEq F] [DecidableEq U] in
theorem total_exceptions :
    ∑ X, (T.exceptions query X).card =
      Fintype.card (Move F U) * ∑ Y, (query Y).card := by
  have h := shift_count (fun b a => Equiv.addRight (T.delta (T.act b a))) query
  rw [← h]
  refine sum_congr rfl fun X _ => ?_
  unfold exceptions
  rw [card_filter,Fintype.sum_prod_type]
  rfl

omit [DecidableEq F] [DecidableEq U] in
theorem shift_exceptions (Z : State I K U) :
    ∑ w, (T.exceptions query (w+Z)).card =
      Fintype.card (Move F U) * ∑ Y, (query Y).card :=
  (Equiv.sum_comp (Equiv.addRight Z) (fun X => (T.exceptions query X).card)).trans
    (T.total_exceptions query)

def frozenNum (P : Blocks (I × K) n → Finset ((I × K) × Move F U))
    (x : Blocks (I × K) n) : ℝ :=
  ((P x).image (T.frozen Φ (ω + T.stateSum e g f s x) (tableAt B x))).card

theorem shift_loss (P : Blocks (I × K) n → Finset ((I × K) × Move F U))
    (hP : ∀ x, ∀ a ∈ P x, a.2 ∈ available e g f (x a.1) (s a.1))
    (hΦ : ∀ X E E', (∀ b ∈ query X, E b = E' b) → Φ X E = Φ X E')
    (x : Blocks (I × K) n) :
    (∑ w, (T.frozenNum e g f s B Φ w P x -
      ((Labeling.distinctUp (T.cubeLabel e g f s B Φ w) (pack x)).card:ℝ))) ≤
      Fintype.card (Move F U) * ∑ Y, ((query Y).card:ℝ) := by
  calc
    _ ≤ ∑ w, ((T.exceptions query (w + T.stateSum e g f s x)).card:ℝ) := by
      refine sum_le_sum fun w _ => sub_le_iff_le_add'.mpr ?_
      unfold frozenNum
      exact_mod_cast T.frozen_bound e g f s B Φ w x (P x) (hP x) query hΦ
    _ = _ := by exact_mod_cast T.shift_exceptions query (T.stateSum e g f s x)

end Geometry.Tower
end
end AsymmetricCovering
