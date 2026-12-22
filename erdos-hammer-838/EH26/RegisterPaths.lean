module

public import EH26.RegisterPair
public import EH26.RegisterPrefix

/-! Transfer support and first-separation tests to every pair of
leaves in the left-to-right order of a generated tree. -/

@[expose] public section
namespace EH26.Registers.Process
open Erdos838.Extraction
variable {X Y : Type}

def Separates (R : X → X → Prop) (A B : Law X) :=
  ∀ x, Occurs A x → ∀ y, Occurs B y → R x y

def Tagged (R : X → X → Prop) (T : Law X) :=
  T.atoms.Pairwise (fun a b => R a.1 b.1)

theorem leaves {P : Process X} {T : Law X} (ht : Occurs P.trees T) {x : X} (hx : Occurs T x) :
    Occurs P.path x := by
  induction P generalizing T with
  | finish L =>
    rw [trees,independent_occurs] at ht
    obtain ⟨y,hy,_,_,rfl⟩ := ht
    obtain ⟨_,hw⟩ := hx
    simp only [point,List.mem_singleton,Prod.mk.injEq] at hw
    rw [hw.1]
    exact hy
  | draw c A B i j =>
    rw [path,c.mix_occurs]
    rw [trees,c.mix_occurs] at ht
    exact ht.imp (fun h => i h hx) (fun h => j h hx)
  | split c A B i j =>
    rw [trees,independent_occurs] at ht
    obtain ⟨L,l,R,r,rfl⟩ := ht
    rw [path,c.mix_occurs]
    exact (c.mix_occurs.mp hx).imp (i l) (j r)

theorem tagged {R : X → X → Prop} {P : Process X} {T : Law X}
    (test : P.AtSplits (Separates R)) (ht : Occurs P.trees T) : Tagged R T := by
  induction P generalizing T with
  | finish L =>
    rw [trees,independent_occurs] at ht
    obtain ⟨_,_,_,_,rfl⟩ := ht
    simp [Tagged,point]
  | draw c A B i j =>
    rw [trees,c.mix_occurs] at ht
    exact ht.elim (i test.1) (j test.2)
  | split c A B i j =>
    rw [trees,independent_occurs] at ht
    obtain ⟨L,l,M,r,rfl⟩ := ht
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (i test.2.1 l),
      List.pairwise_map.mpr (j test.2.2 r),?_⟩
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact test.1 _ (leaves l ⟨_,ha⟩) _ (leaves r ⟨_,hb⟩)

theorem common {P : Process X} {T : Law X} (f : X → Y)
    (test : P.AtSplits (Separates (fun x y => f x = f y))) (ht : Occurs P.trees T)
    {x y : X} (hx : Occurs T x) (hy : Occurs T y) : f x = f y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have same := tagged test ht
  unfold Tagged at same
  generalize T.atoms = us at ha hb same
  induction us with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp same
    rcases List.mem_cons.mp ha with e|m <;> rcases List.mem_cons.mp hb with k|j
    · cases e; cases k; rfl
    · cases e; exact h _ j
    · cases k; exact (h _ m).symm
    · exact ih m j t

end EH26.Registers.Process
