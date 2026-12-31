module
public import CameronGreedy.Defs

@[expose] public section
namespace CameronGreedy
open Finset Equiv
variable {n r : ℕ} (B : Finset (Point n r))

def column (i : Fin n) := B.filter fun x => i ∈ x.val

theorem column_eq (i j : Fin n) :
    column B i = column B j ↔ ∀ x ∈ B, i ∈ x.val ↔ j ∈ x.val := by
  constructor
  · intro h x hx
    simpa [column, hx] using (Finset.ext_iff.mp h x)
  · intro h
    ext x
    by_cases hx : x ∈ B
    · simp [column, hx, h x hx]
    · simp [column, hx]

theorem column_swap {i j : Fin n} (hij : column B i = column B j) :
    swap i j ∈ stabilizer (sym n) B := by
  intro x hx k
  change swap i j k ∈ x.val ↔ _
  rw [swap_apply_def]
  split
  · subst k; exact ((column_eq B i j).mp hij x hx).symm
  · split
    · subst k; exact (column_eq B i j).mp hij x hx
    · rfl

theorem sym_base_iff :
    IsBase (sym n) B ↔ Function.Injective (column B) := by
  rw [IsBase, Subgroup.eq_bot_iff_forall]
  constructor
  · intro h i j hij
    have e := column_swap B hij
    simpa using (congrArg (fun g : Perm (Fin n) => g i) (h _ e)).symm
  · intro h g hg
    exact Perm.ext fun i => h ((column_eq B (g i) i).mpr fun x hx => hg x hx i)

theorem sym_count (h : IsBase (sym n) B) : n ≤ 2 ^ B.card := by
  have k := card_le_card_of_injOn (s := (univ : Finset (Fin n))) (t := B.powerset)
    (column B) (fun _ _ => mem_powerset.mpr (filter_subset _ _))
    ((sym_base_iff B).mp h).injOn
  simpa using k

theorem min_attained {G : Type} [Group G] {ρ : G →* Perm (Fin n)}
    {seq : List (Point n r)} (h : IsGreedySequence ρ seq) :
    ∃ D : Finset (Point n r), IsBase ρ D ∧ D.card = minBaseSize ρ r :=
  Nat.sInf_mem (s := {k | ∃ D : Finset (Point n r), IsBase ρ D ∧ D.card = k})
    ⟨_, seq.toFinset, h.1, rfl⟩

theorem alt_base_off (h : IsBase (alt n) B) (i j : Fin n) (hne : i ≠ j)
    (he : column B i = column B j) :
    Set.InjOn (column B) (↑(univ.erase i) : Set (Fin n)) := by
  intro a ha b hb hab
  by_contra hne'
  let g : alternatingGroup (Fin n) :=
    ⟨swap i j * swap a b, Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨i,j,hne,rfl⟩ ⟨a,b,hne',rfl⟩⟩
  have hg : g ∈ stabilizer (alt n) B :=
    (stabilizer (sym n) B).mul_mem (column_swap B he) (column_swap B hab)
  rw [IsBase] at h
  rw [h, Subgroup.mem_bot] at hg
  have e := congrArg (fun f : alternatingGroup (Fin n) => f.val i) hg
  have ha' := (mem_erase.mp ha).1
  have hb' := (mem_erase.mp hb).1
  exact hne (by simpa [g, swap_apply_def, Ne.symm ha', Ne.symm hb'] using e.symm)

theorem alt_count (h : IsBase (alt n) B) : n ≤ 2 ^ B.card + 1 := by
  by_cases hi : Function.Injective (column B)
  · exact (sym_count B ((sym_base_iff B).mpr hi)).trans (Nat.le_succ _)
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,he,hne⟩ := hi
  have k := card_le_card_of_injOn (t := B.powerset) (column B)
    (fun _ _ => mem_powerset.mpr (filter_subset _ _)) (alt_base_off B h i j hne he)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, card_powerset] at k
  omega

theorem alt_of_off (i : Fin n)
    (h : ∀ a b, a ≠ i → b ≠ i → column B a = column B b → a = b) :
    IsBase (alt n) B := by
  rw [IsBase, Subgroup.eq_bot_iff_forall]
  intro g hg
  have hc (a : Fin n) : column B (g.val a) = column B a :=
    (column_eq B _ _).mpr fun x hx => hg x hx a
  by_cases e : g.val i = i
  · apply Subtype.ext
    apply Perm.ext
    intro a
    by_cases ha : a = i
    · subst a; exact e
    exact h _ _ (fun eq => ha (g.val.injective (eq.trans e.symm))) ha (hc a)
  have eq : g.val = swap i (g.val i) := by
    apply Perm.ext
    intro a
    rw [swap_apply_def]
    split
    · next ha => rw [ha]
    · next ha =>
      split
      · next ha' =>
        by_contra hne
        exact ha (g.val.injective ((h _ _ hne ha (hc a)).trans ha'))
      · next ha' =>
        exact h _ _ (fun he => ha' (h _ _ ha e
          ((hc a).symm.trans ((congrArg _ he).trans (hc i).symm)))) ha (hc a)
  have hs := Perm.mem_alternatingGroup.mp g.property
  rw [eq, Perm.sign_swap (Ne.symm e)] at hs
  exact absurd hs (by decide)

end CameronGreedy
