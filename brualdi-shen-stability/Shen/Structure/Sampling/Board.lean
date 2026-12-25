module

public import Shen.Structure.Sampling.Zip
public import Shen.Structure.Sampling.Cells
public import Shen.Skew
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling
open Finset Equiv Staircase Separation Crossing
open scoped Classical

/-! The column law read on an actual board. -/

variable {r c s d : ℕ} {A : Board r c}

theorem near_symm {U V : Word s d} (h : Near U V) : Near V U := by
  obtain ⟨t,h⟩ := h
  exact ⟨t,fun u hu => (h u hu).symm⟩

theorem near_card (U : Word s d) (hs : 0 < s) (hd : 0 < d) :
    Fintype.card {V // Near U V} = 1 + s * (d - 1) := by
  let F : Option (Σ t : Fin s, {a : Fin d // a ≠ U t}) → {V // Near U V} := fun q =>
    match q with
    | none => ⟨U,⟨0,hs⟩,fun _ _ => rfl⟩
    | some z => ⟨Function.update U z.1 z.2.1,z.1,fun u hu => by
        rw [Function.update_of_ne hu]⟩
  have hF : Function.Bijective F := by
    constructor
    · intro a b hab
      have hab := congrArg Subtype.val hab
      rcases a with _ | ⟨t,a,ha⟩ <;> rcases b with _ | ⟨t',b,hb⟩
      · rfl
      · exfalso
        have := congrFun hab t'
        simp only [F,Function.update_self] at this
        exact hb this.symm
      · exfalso
        have := congrFun hab t
        simp only [F,Function.update_self] at this
        exact ha this
      · simp only [F] at hab
        have ht : t = t' := by
          by_contra hn
          have := congrFun hab t
          rw [Function.update_self,Function.update_of_ne hn] at this
          exact ha this
        subst ht
        have := congrFun hab t
        rw [Function.update_self,Function.update_self] at this
        subst this
        rfl
    · rintro ⟨V,t,h⟩
      by_cases k : V t = U t
      · refine ⟨none,Subtype.ext ?_⟩
        funext u
        by_cases hu : u = t
        · rw [hu]; exact k.symm
        · exact h u hu
      · refine ⟨some ⟨t,V t,k⟩,Subtype.ext ?_⟩
        funext u
        by_cases hu : u = t
        · subst hu; exact Function.update_self _ _ _
        · exact (Function.update_of_ne hu _ _).trans (h u hu)
  rw [← Fintype.card_of_bijective hF,Fintype.card_option,Fintype.card_sigma]
  have e (t : Fin s) : Fintype.card {a : Fin d // a ≠ U t} = d - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  simp only [e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

/-- Members of a cell with a fixed sign. -/
abbrev Side (A : Board r c) (cell : Fin r → Word s d) (x : Fin c) (z : ℤ) (U : Word s d) : Type :=
  {i : Fin r // cell i = U ∧ A i x = z}

abbrev Row (A : Board r c) (cell : Fin r → Word s d) (x : Fin c) (z : ℤ) : Type :=
  Σ U, Side A cell x z U

variable {cell : Fin r → Word s d} {x : Fin c} {z : ℤ}

/-! The laws of Column and Zip use classical equality on abstract types.
These instances make the concrete types agree with them. -/

@[reducible] instance (priority := 10000) Side.dec {U : Word s d} :
    DecidableEq (Side A cell x z U) := fun a b => Classical.propDecidable (a = b)

@[reducible] instance (priority := 10000) Row.dec : DecidableEq (Row A cell x z) :=
  @Sigma.instDecidableEqSigma _ _ (fun a b => Classical.propDecidable (a = b))
    (fun _ a b => Classical.propDecidable (a = b))

def Row.mk (cell : Fin r → Word s d) (i : Fin r) (h : A i x = z) : Row A cell x z :=
  ⟨cell i,⟨i,rfl,h⟩⟩

def Row.val (i : Row A cell x z) : Fin r := i.2.1

theorem Row.sign (i : Row A cell x z) : A i.val x = z := i.2.2.2
theorem Row.cell_eq (i : Row A cell x z) : cell i.val = i.1 := i.2.2.1

theorem Row.inj {i j : Row A cell x z} (h : i.val = j.val) : i = j := by
  obtain ⟨U,i,rfl,hi⟩ := i
  obtain ⟨V,j,rfl,hj⟩ := j
  change i = j at h
  subst h
  rfl

@[simp] theorem Row.val_mk (i : Fin r) (h : A i x = z) : (Row.mk cell i h).val = i := rfl

theorem side_card (U : Word s d) :
    Fintype.card (Side A cell x z U) = (signed A cell U x z).card :=
  Fintype.card_subtype _

theorem sum_row (f : Fin r → ℝ) (hf : ∀ i, A i x ≠ z → f i = 0) :
    ∑ i : Row A cell x z, f i.val = ∑ i, f i := by
  let e : Row A cell x z ≃ {i // A i x = z} :=
    ⟨fun i => ⟨i.val,i.sign⟩,fun i => Row.mk cell i.1 i.2,fun i => Row.inj rfl,fun i => rfl⟩
  have h1 : ∑ i : Row A cell x z, f i.val = ∑ i : {i // A i x = z}, f i.1 :=
    e.sum_comp (fun i : {i // A i x = z} => f i.1)
  rw [h1,← Fintype.sum_subtype_add_sum_subtype (p := fun i => A i x = z) f,
    sum_eq_zero (s := (univ : Finset {i // ¬ A i x = z})) fun i _ => hf i.1 i.2,add_zero]

abbrev Pairing (A : Board r c) (cell : Fin r → Word s d) (x : Fin c) :=
  Row A cell x 1 ≃ Row A cell x (-1)

/-- Read a column pairing as an involution of all rows. -/
def mate (e : Pairing A cell x) (i : Fin r) : Fin r :=
  if h : A i x = 1 then (e (Row.mk cell i h)).val
  else if h : A i x = -1 then (e.symm (Row.mk cell i h)).val else i

theorem mate_pos (e : Pairing A cell x) (i : Row A cell x 1) : mate e i.val = (e i).val := by
  unfold mate
  rw [dif_pos i.sign]
  congr 2
  exact Row.inj rfl

theorem mate_neg (e : Pairing A cell x) (j : Row A cell x (-1)) :
    mate e j.val = (e.symm j).val := by
  unfold mate
  have h : ¬ A j.val x = 1 := by rw [j.sign]; norm_num
  rw [dif_neg h,dif_pos j.sign]
  congr 2
  exact Row.inj rfl

theorem mate_iff (e : Pairing A cell x) {i j : Fin r} (hi : A i x = 1) (hj : A j x = -1) :
    mate e i = j ↔ e (Row.mk cell i hi) = Row.mk cell j hj := by
  rw [show mate e i = _ from mate_pos e (Row.mk cell i hi)]
  constructor
  · intro h; exact Row.inj h
  · intro h; exact congrArg Row.val h

/-- Matchings of all columns from independently drawn pairings. -/
def assemble (h : Balanced A) (e : ∀ x, Pairing A cell x) : Matching A where
  mate x := mate (e x)
  inv x i := by
    rcases h.signs i x with k | k
    · rw [show i = (Row.mk cell i k).val from rfl,mate_pos,mate_neg,Equiv.symm_apply_apply]
    · rw [show i = (Row.mk cell i k).val from rfl,mate_neg,mate_pos,Equiv.apply_symm_apply]
  flip x i := by
    rcases h.signs i x with k | k
    · rw [show mate (e x) i = _ from mate_pos (e x) (Row.mk cell i k),k]
      exact Row.sign _
    · rw [show mate (e x) i = _ from mate_neg (e x) (Row.mk cell i k),k]
      exact (Row.sign _).trans (by norm_num)

theorem assemble_mate (h : Balanced A) (e : ∀ x, Pairing A cell x) (x : Fin c) :
    (assemble h e).mate x = mate (e x) := rfl

theorem weight_eq (h : Balanced A) (e : ∀ x, Pairing A cell x) (i j : Fin r) (x : Fin c) :
    ((assemble h e).weight i j x : ℝ) =
      (if k : A i x = 1 ∧ A j x = -1 then
        ind (e x (Row.mk cell i k.1) = Row.mk cell j k.2) else 0) -
      (if k : A j x = 1 ∧ A i x = -1 then
        ind (e x (Row.mk cell j k.1) = Row.mk cell i k.2) else 0) := by
  have flip := (assemble h e).flip x i
  have rev := (assemble h e).reverse x i j
  unfold Matching.weight
  rw [assemble_mate] at *
  rcases h.signs i x with a | a <;> rcases h.signs j x with b | b
  · have : ¬ mate (e x) i = j := by rintro rfl; omega
    simp [this,a,b]
  · by_cases m : mate (e x) i = j
    · have := (mate_iff (e x) a b).mp m
      simp [m,a,b,this]
    · have := mt (mate_iff (e x) a b).mpr m
      simp [m,a,b,this]
  · by_cases m : mate (e x) i = j
    · have := (mate_iff (e x) b a).mp (rev.mp m)
      simp [m,a,b,this]
    · have := mt (mate_iff (e x) b a).mpr (mt rev.mpr m)
      simp [m,a,b,this]
  · have : ¬ mate (e x) i = j := by rintro rfl; omega
    simp [this,a,b]

theorem mem_rest {H H' : Type} [Fintype H] [Fintype H'] {α : H → Type} {β : H' → Type}
    [∀ U, Fintype (α U)] [∀ V, Fintype (β V)] {near : H → H' → Prop} {n : ℕ}
    (D : Slots α β near n) {U : H} {a : α U} (h : ∀ z, D.f U z ≠ a) : a ∈ D.rest U := by
  unfold Slots.rest
  rw [mem_compl,mem_map]
  rintro ⟨z,-,hz⟩
  exact h z hz

section block
variable {n : ℕ} (D : Slots (Side A cell x 1) (Side A cell x (-1)) Near n)

/-- Positive rows matched from U to V, for one pairing. -/
def edges (e : Pairing A cell x) (U V : Word s d) : Finset (Fin r) :=
  univ.filter fun p => A p x = 1 ∧ cell p = U ∧ cell (mate e p) = V

/-- The count of any property over a block differs from the sampled score
by at most the number of unsampled rows of the source cell. -/
theorem edges_count {z : (Slots.Left (Side A cell x 1) × Slots.Left (Side A cell x (-1))) ×
      Pairing A cell x} (hz : D.Zipped z) {U V : Word s d} (h : Near U V)
    (Q : Fin r → Fin r → Prop) :
    ∃ m : ℕ, m ≤ (D.rest U).card ∧
      D.score h (fun p q => ind (Q p.1 q.1)) z.1 ≤
        (((edges z.2 U V).filter fun p => Q p (mate z.2 p)).card : ℝ) ∧
      (((edges z.2 U V).filter fun p => Q p (mate z.2 p)).card : ℝ) ≤
        D.score h (fun p q => ind (Q p.1 q.1)) z.1 + m ∧
      ((edges z.2 U V).card : ℝ) = n + m := by
  let p : Fin n → Fin r := fun a => (z.1.1 U (D.lane h a)).1
  have pU (a) : cell (p a) = U := (z.1.1 U (D.lane h a)).2.1
  have pA (a) : A (p a) x = 1 := (z.1.1 U (D.lane h a)).2.2
  have pm (a) : mate z.2 (p a) =
      (z.1.2 V (D.flip.lane (U := V) (V := U) h a)).1 := by
    have := congrArg Row.val (hz U V h a)
    rw [← mate_pos] at this
    exact this
  have pinj : Function.Injective p := fun a b e =>
    (D.lane h).injective ((z.1.1 U).injective (Subtype.ext e))
  let I : Finset (Fin r) := univ.image p
  have hI : I ⊆ edges z.2 U V := by
    intro i hi
    obtain ⟨a,-,rfl⟩ := mem_image.mp hi
    refine mem_filter.mpr ⟨mem_univ _,pA a,pU a,?_⟩
    rw [pm]
    exact (z.1.2 V _).2.1
  have hrest : (edges z.2 U V \ I).card ≤ (D.rest U).card := by
    rw [← shift_card (D.rest U) (z.1.1 U)]
    refine card_le_card_of_surjOn (fun i : Side A cell x 1 U => i.1) ?_
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨-,ha,hu,hv⟩ := mem_filter.mp hi
    let i' : Side A cell x 1 U := ⟨i,hu,ha⟩
    refine ⟨i',?_,rfl⟩
    refine mem_coe.mpr (mem_map_equiv.mpr ?_)
    refine mem_rest D ?_
    rintro ⟨⟨W,hW⟩,a⟩ hq
    have e1 : z.1.1 U (D.lane hW a) = i' := by
      have := congrArg (z.1.1 U) hq
      rw [Equiv.apply_symm_apply] at this
      exact this
    have e2 := congrArg Row.val (hz U W hW a)
    rw [← mate_pos] at e2
    have e3 : Row.val (⟨U,z.1.1 U (D.lane hW a)⟩ : Row A cell x 1) = i := congrArg Subtype.val e1
    rw [e3] at e2
    have e4 : cell (mate z.2 i) = W := by
      rw [e2]; exact (z.1.2 W _).2.1
    have : W = V := e4.symm.trans hv
    subst this
    exact hn (mem_image.mpr ⟨a,mem_univ _,congrArg Subtype.val e1⟩)
  have cI : I.card = n := by
    rw [card_image_of_injective _ pinj,card_univ,Fintype.card_fin]
  have sc : D.score h (fun p q => ind (Q p.1 q.1)) z.1 =
      ((I.filter fun p => Q p (mate z.2 p)).card : ℝ) := by
    rw [← ind_card,sum_image pinj.injOn]
    unfold Slots.score
    refine sum_congr rfl fun a _ => ?_
    rw [pm]
  refine ⟨(edges z.2 U V \ I).card,hrest,?_,?_,?_⟩
  · rw [sc]
    exact_mod_cast card_le_card (filter_subset_filter _ hI)
  · rw [sc]
    have : (edges z.2 U V).filter (fun p => Q p (mate z.2 p)) ⊆
        (I.filter fun p => Q p (mate z.2 p)) ∪ (edges z.2 U V \ I) := by
      intro i hi
      obtain ⟨hi,hq⟩ := mem_filter.mp hi
      by_cases k : i ∈ I
      · exact mem_union_left _ (mem_filter.mpr ⟨k,hq⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,k⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  · have := card_sdiff_add_card_eq_card hI
    rw [cI] at this
    rw [← this]; push_cast; ring

end block
end BrualdiShen.Sampling
