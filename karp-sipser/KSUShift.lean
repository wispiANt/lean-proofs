module
public import KSUtest
@[expose] public section
namespace Pin
open Finset KS KSRandom
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def smooth (f : Net V → Finset V) :=
  ∀ (E : Net V) (i : V), |((f (erase E i)).card:ℝ) - (f E).card| ≤ 6*shift E i

omit [Fintype V] in
private theorem small {A B : Finset V} {z : ℝ}
    (h : ((A \ B).card:ℝ) + (B \ A).card ≤ z) : |(A.card:ℝ)-B.card| ≤ z := by
  have a := card_sdiff_add_card A B
  have b := card_sdiff_add_card B A
  rw [union_comm] at b
  have e : ((A \ B).card:ℝ) + B.card = (B \ A).card + (A.card:ℝ) := by
    exact_mod_cast a.trans b.symm
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A \ B).card,Nat.cast_nonneg (α := ℝ) (B \ A).card]

theorem bounds (E : Net V) (i : V) :
    let H := erase E i
    |((D H).card:ℝ) - (D E).card| ≤ shift E i ∧
    |((Y H).card:ℝ) - (Y E).card| ≤ shift E i ∧
    |((both H).card:ℝ) - (both E).card| ≤ shift E i ∧
    |((wide H).card:ℝ) - (wide E).card| ≤ shift E i := by
  have b := card_bound E i
  have a := shift_ge E i
  have r : (cost E i:ℝ) ≤ shift E i := by linarith [Nat.cast_nonneg (α := ℝ) (cost E i)]
  have q (F H : Net V) : (both H \ both F).card ≤ (D H \ D F).card + (Y H \ Y F).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro j hj
    simp only [both,mem_inter,mem_sdiff,mem_union] at *
    tauto
  refine ⟨small (le_trans ?_ r),small (le_trans ?_ r),small (le_trans ?_ r),?_⟩
  · exact_mod_cast (show (D (erase E i) \ D E).card + (D E \ D (erase E i)).card ≤ cost E i by omega)
  · exact_mod_cast (show (Y (erase E i) \ Y E).card + (Y E \ Y (erase E i)).card ≤ cost E i by omega)
  · have h := q E (erase E i)
    have g := q (erase E i) E
    exact_mod_cast (show (both (erase E i) \ both E).card + (both E \ both (erase E i)).card ≤ cost E i by omega)
  · rw [abs_le]
    unfold shift at *
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (cost E i)]

theorem sx : smooth (V := V) D := fun E i => by linarith [(bounds E i).1,shift_nn E i]
theorem sy : smooth (V := V) Y := fun E i => by linarith [(bounds E i).2.1,shift_nn E i]
theorem sb : smooth (V := V) both := fun E i => by linarith [(bounds E i).2.2.1,shift_nn E i]
theorem sw : smooth (V := V) wide := fun E i => by linarith [(bounds E i).2.2.2,shift_nn E i]

def joint (E : Net V) := free E ∩ free (rev E)
def touched (E : Net V) := nbr E (D E)
theorem free_rev_count (E : Net V) :
    (free (rev E)).card + (D E).card = (wide E).card + (both E).card := by
  have h := free_count (rev E)
  rwa [wide_rev,show both (rev E) = both E from inter_comm _ _] at h

theorem joint_count (E : Net V) :
    (joint E).card + (either E).card = (wide E).card + (both E).card := by
  have a := card_union_add_card_inter (free E) (free (rev E))
  rw [free_cover] at a
  have b := card_union_add_card_inter (D E) (Y E)
  have d := free_count E
  have e := free_rev_count E
  unfold both at *
  unfold joint either
  omega

theorem su : smooth (V := V) either := by
  intro E i
  obtain ⟨x,y,b,_⟩ := bounds E i
  rw [abs_le] at x y b ⊢
  have a (F : Net V) : ((either F).card:ℝ) + (both F).card = (D F).card + ((Y F).card:ℝ) := by
    exact_mod_cast card_union_add_card_inter (D F) (Y F)
  constructor <;> linarith [a E,a (erase E i),shift_nn E i]

theorem others {f g : Net V → Finset V}
    (e : ∀ E, (f E).card + (g E).card = (wide E).card + (both E).card)
    (a : ∀ E i, |((g (erase E i)).card:ℝ) - (g E).card| ≤ shift E i) :
    smooth f := by
  intro E i
  obtain ⟨_,_,b,w⟩ := bounds E i
  have r := a E i
  rw [abs_le] at r b w ⊢
  have h (F : Net V) : ((f F).card:ℝ) + (g F).card = (wide F).card + ((both F).card:ℝ) := by
    exact_mod_cast e F
  constructor <;> linarith [h E,h (erase E i),shift_nn E i]

theorem sf : smooth (V := V) free := others (g := Y) free_count (fun E i => (bounds E i).2.1)
theorem sg : smooth (V := V) (fun E => free (rev E)) :=
  others (g := D) free_rev_count (fun E i => (bounds E i).1)
theorem sj : smooth (V := V) joint := by
  intro E i
  obtain ⟨x,y,b,w⟩ := bounds E i
  rw [abs_le] at x y b w ⊢
  have a (F : Net V) : ((joint F).card:ℝ) + (D F).card + (Y F).card =
      (wide F).card + 2*((both F).card:ℝ) := by
    have z := joint_count F
    have q := card_union_add_card_inter (D F) (Y F)
    unfold either both at *
    exact_mod_cast (show (joint F).card + (D F).card + (Y F).card =
      (wide F).card + 2*(D F ∩ Y F).card by omega)
  constructor <;> linarith [a E,a (erase E i),shift_nn E i]

theorem st : smooth (V := V) touched := by
  intro E i
  have a (F : Net V) : ((D F).card:ℝ) + nu F = Fintype.card V + ((touched F).card:ℝ) := by
    exact_mod_cast deficit F
  have m := nu_dropCol E i
  have k := nu_dropCol (rev (dropCol E i)) i
  rw [nu_rev,← show nu (erase E i) = nu (dropCol (rev (dropCol E i)) i) from nu_rev _] at k
  have b : |(nu E:ℝ)-nu (erase E i)| ≤ 2 := by
    rw [abs_le]
    have y : (nu E:ℝ) ≤ nu (erase E i) + (2:ℝ) := by
      exact_mod_cast (show nu E ≤ nu (erase E i) + 2 by omega)
    have x : (nu (erase E i):ℝ) ≤ nu E := by exact_mod_cast k.1.trans m.1
    constructor <;> linarith
  have h := (bounds E i).1
  have r := shift_ge E i
  unfold cost at r
  push_cast at r
  rw [abs_le] at b h ⊢
  constructor <;> linarith [a E,a (erase E i),Nat.cast_nonneg (α := ℝ) (loss E i),
    Nat.cast_nonneg (α := ℝ) (loss (rev E) i)]
end
end Pin
