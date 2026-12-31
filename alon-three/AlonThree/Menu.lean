module

public import AlonThree.Directory

@[expose] public section

/-! # The finite menu of exterior losses for a retained child -/
namespace AlonThree
open Finset
open scoped Classical
noncomputable section

theorem Frame.Success.shrink {X P V : Type} [Fintype X] [Fintype P] [Fintype V]
    {F : Frame X P V} {s L k : ℕ} {E E' : Finset X} {D D' : Finset P}
    (h : F.Success s L k E D) (he : E' ⊆ E) (hd : D' ⊆ D) : F.Success s L k E' D' := by
  obtain ⟨I,U,A,hi,hE,hD,count,avoid⟩ := h
  exact ⟨I,U,A,hi,Disjoint.mono_right he hE,Disjoint.mono_right hd hD,count,avoid⟩

namespace Descent
open Slots Nested ShortClauses
variable {S K C X V J I R : Type} [Fintype C] [Fintype K] [Fintype X] [Fintype V]
    [Fintype J] {s L loss D d k cost : ℕ} {G : SimpleGraph V}
    (B : Block V G s L loss) (a : Placement.Layout S C K X (Fin D))
    (child : Frame X (Fin D) V)
    (hc : ∀ ⦃u v⦄, child.exterior.Adj u v → a.color u ≠ a.color v)
    (ht : ∀ u p v, child.contact u p v → a.color u ≠ B.color v)
    (P : Packing a.geo J d) (spl : X → I) (addr : V ↪ I)
    (b : Roster C R Unit) (m : Marking R (Name C (Fin 3) J K) I k cost)

variable (g : Quota C)
local notation "W" => Record (P.directory.data b g m)
local notation "M" => physicalMask a P spl addr b m

def menu (I : Type) [Fintype I] (cost : ℕ) :=
  univ.filter fun f : Fin 3 → Finset I => ∀ y, (f y).card ≤ 2*cost

theorem menu_size (I : Type) [Fintype I] (cost : ℕ) :
    (menu I cost).card ≤ 2^(3*Fintype.card I) := by
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_finset,← pow_mul,mul_comm]

def enlarged (w : W) (E : Finset (K × X)) : Finset (K × X) :=
  univ.filter fun z => z ∈ E ∨ ∃ c, w.active c ∧ M c (.inl z)

def lostPlus (w : W) (lost : Finset (C × Fin D)) : Finset (C × Fin D) :=
  univ.filter fun p => p ∈ lost ∨ p.1 ∉ w.kept

def presented (E : Finset (K × X)) (σ : S) (c : C) (f : Fin 3 → Finset I) :=
  univ.filter fun x => a.put σ c x ∈ E ∨ spl (a.perm σ c x) ∈ f (a.color x)

def selectedLoss (lost : Finset (C × Fin D)) (σ : S) (c : C) :=
  univ.filter fun i => (c,a.slot σ c i) ∈ lost

variable [Fintype I]

omit [Fintype V] in
theorem presentation (w : W) (light : P.directory.light b g m w)
    (E : Finset (K × X)) (c : C) (live : c ∈ w.kept) :
    ∃ f ∈ menu I cost,
      (univ.filter fun x => a.put w.schedule c x ∈ enlarged a P spl addr b m g w E) ⊆
        presented a spl E w.schedule c f := by
  have localSet (y : Fin 3) := light (.inr (y,a.geo.lift w.schedule y c)) ⟨c,live,rfl⟩
  choose f small protect using localSet
  refine ⟨f,mem_filter.mpr ⟨mem_univ _,small⟩,?_⟩
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp (mem_filter.mp hx).2).2 with erased | ⟨u,hu,mark⟩
  · exact .inl erased
  · right
    apply protect (a.color x) u hu
    simpa only [physicalMask,Sum.elim_inl,Placement.Layout.put,a.preserve] using mark

omit [Fintype I] [Fintype K] [Fintype X] in
theorem protected_block (w : W) (light : P.directory.light b g m w)
    (c : C) (live : c ∈ w.kept) (i : Fin D) :
    ∃ Z : Finset V, Z.card ≤ 2*cost ∧
      ∀ u, w.active u → ∀ v, M u (.inr (c,i,v)) → v ∈ Z := by
  obtain ⟨E,small,avoid⟩ := light (.inl c) ⟨c,live,rfl⟩
  refine ⟨univ.filter fun v => addr v ∈ E,?_,?_⟩
  · exact (card_le_card_of_injOn addr (fun _ h => (mem_filter.mp h).2) addr.injective.injOn).trans small
  · intro u hu v hm
    exact mem_filter.mpr ⟨mem_univ _,avoid u hu _ hm⟩

end Descent
end
end AlonThree
