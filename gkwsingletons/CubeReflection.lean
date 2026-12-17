module

public import Reflection
public import Counts.BinaryFlip

@[expose] public section

open scoped Classical
open CubePartitions
noncomputable section
namespace GKWReflection

variable {d : ℕ}

def cubeBlock (B : Set (Vertex d)) : Prop :=
  ∃ r ∈ ({0,1,2} : Set ℕ), gkwCube B r

def cubeWeight (t : ℝ) (B : Set (Vertex d)) : ℝ :=
  if gkwCube B 0 then t else 1

def cubeZ (t : ℝ) (A : Set (Vertex d)) := Z cubeBlock (cubeWeight t) A

def doubleSection (i : Fin d) (b : Fin 2) (A : Set (Vertex d)) :=
  {x : Vertex d | Function.update x i b ∈ A}

def flipEquiv (i : Fin d) : Vertex d ≃ Vertex d :=
  (flip_involutive i).toPerm

theorem flip_flip (i : Fin d) (x : Vertex d) :
    flipEquiv i (flipEquiv i x) = x := flip_involutive i x

theorem mem_flip_image (i : Fin d) (F : Set (Vertex d)) (x : Vertex d) :
    x ∈ flipEquiv i '' F ↔ flipEquiv i x ∈ F := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [flip_flip]
  · exact fun h => ⟨_,h,flip_flip i x⟩

theorem flip_image_image (i : Fin d) (F : Set (Vertex d)) :
    flipEquiv i '' (flipEquiv i '' F) = F := by
  ext x
  rw [mem_flip_image, mem_flip_image, flip_flip]

theorem cube_flip (i : Fin d) (F : Set (Vertex d)) (r : ℕ) :
    gkwCube F r ↔ gkwCube (flipEquiv i '' F) r := by
  have aux (B : Set (Vertex d)) (hb : gkwCube B r) : gkwCube (flipEquiv i '' B) r := by
    obtain ⟨S,a,hS,rfl⟩ := hb
    refine ⟨S,flip a i,hS,?_⟩
    ext x
    rw [mem_flip_image]
    change (∀ j, j ∉ S → flip x i j = a j) ↔ (∀ j, j ∉ S → x j = flip a i j)
    apply forall_congr'
    intro j
    by_cases he : j = i
    · subst j
      simp only [flip_eq]
      exact imp_congr_right fun _ =>
        ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
    · rw [flip_ne _ he, flip_ne _ he]
  exact ⟨aux F, fun h => by simpa only [flip_image_image] using aux _ h⟩

theorem cubeZ_reflect_halves (t : ℝ) (i : Fin d) (X Y : Set (Vertex d))
    (hx : X ⊆ {x | x i = 0}) (hy : Y ⊆ {x | x i = 0}) :
    cubeZ t (X ∪ flipEquiv i '' Y) ^ 2 ≤
      cubeZ t (X ∪ flipEquiv i '' X) * cubeZ t (Y ∪ flipEquiv i '' Y) := by
  let e := flipEquiv i
  let L : Set (Vertex d) := {x | x i = 0}
  let C (F : Set (Vertex d)) := cubeBlock F ∧ ¬ F ⊆ L ∧ ¬ F ⊆ e '' L
  let D (F : Set (Vertex d)) := cubeBlock F ∧ F ⊆ L
  let E (F : Set (Vertex d)) := cubeBlock F ∧ F ⊆ e '' L
  have hd : Disjoint L (e '' L) := by
    apply Set.disjoint_left.mpr
    rintro _ hx' ⟨x,hx'',rfl⟩
    exact rev_ne (x i) ((flip_eq x i).symm.trans (Eq.trans hx' (Eq.symm hx'')))
  have h : ∀ F, D F → ¬ E F := by
    rintro F ⟨⟨r,_,S,a,_,rfl⟩,hl⟩ hr
    exact Set.disjoint_left.mp hd (hl (center_mem (S := S) (a := a))) (hr.2 center_mem)
  have free (S : Finset (Fin d)) (a : Vertex d) (hC : C (cubeAt S a)) : i ∈ S := by
    by_contra hn
    by_cases ha : a i = 0
    · exact hC.2.1 (fun _ hv => (hv i hn).trans ha)
    · apply hC.2.2
      intro x hx'
      apply (mem_flip_image i L x).mpr
      change flip x i i = 0
      rw [flip_eq, hx' i hn, rev_eq_of_ne ha]
  have hw (F) (hF : C F) : cubeWeight t F = 1 := by
    unfold cubeWeight
    refine ite_eq_right ?_
    rintro ⟨S,a,hs,rfl⟩
    exact (Finset.card_pos.mpr ⟨i,free S a hF⟩).ne' hs
  have he (F) (hF : C F) : e '' F = F := by
    obtain ⟨r,_,S,a,_,heq⟩ := hF.1
    subst F
    have hf := free S a hF
    ext x
    rw [mem_flip_image]
    exact ⟨fun hx' => by
      have hh : flipEquiv i (flipEquiv i x) ∈ cubeAt S a := flip_mem_cube hx' hf
      rwa [flip_flip] at hh, fun hx' => flip_mem_cube hx' hf⟩
  have hz := Z_image D E (cubeWeight t) e (by
    intro F
    dsimp only [D, E, cubeBlock]
    simp only [Set.image_subset_image_iff e.injective, ← cube_flip, e]) (by
    intro F _
    simp only [cubeWeight, e, ← cube_flip])
  have hc : ∀ F, C F → ¬ (D F ∨ E F) := fun _ hf hde =>
    hde.elim (fun h' => hf.2.1 h'.2) (fun h' => hf.2.2 h'.2)
  have pred : @cubeBlock d = (fun F => C F ∨ D F ∨ E F) := by
    funext F
    apply propext
    unfold C D E
    tauto
  unfold cubeZ
  rw [pred]
  exact Z_reflect C D E _ e hc h (fun _ h' => h'.2) (fun _ h' => h'.2)
    hd hx hy hw he hz

theorem cube_reflection (t : ℝ) (i : Fin d) (A : Set (Vertex d)) :
    cubeZ t A ^ 2 ≤ cubeZ t (doubleSection i 0 A) * cubeZ t (doubleSection i 1 A) := by
  let X : Set (Vertex d) := {x | x i = 0 ∧ x ∈ A}
  let Y : Set (Vertex d) := {x | x i = 0 ∧ flipEquiv i x ∈ A}
  have h := cubeZ_reflect_halves t i X Y (fun _ hx => hx.1) (fun _ hy => hy.1)
  have hf (x : Vertex d) : flipEquiv i x i = Fin.rev (x i) := flip_eq x i
  have ha : X ∪ flipEquiv i '' Y = A := by
    ext x
    simp only [Set.mem_union, mem_flip_image, X, Y, Set.mem_ofPred_eq, flip_flip, hf]
    by_cases hx : x i = 0
    · simp [hx]
    · simp [hx, rev_eq_of_ne hx]
  have hX : X ∪ flipEquiv i '' X = doubleSection i 0 A := by
    ext x
    simp only [Set.mem_union, mem_flip_image, X, Set.mem_ofPred_eq, hf, doubleSection]
    by_cases hx : x i = 0
    · have hu : Function.update x i 0 = x := by rw [← hx, Function.update_eq_self]
      simp [hx,hu]
    · have hu : flipEquiv i x = Function.update x i 0 := by
        change Function.update x i (Fin.rev (x i)) = _
        rw [rev_eq_of_ne hx]
      simp [hx, rev_eq_of_ne hx,hu]
  have hY : Y ∪ flipEquiv i '' Y = doubleSection i 1 A := by
    ext x
    simp only [Set.mem_union, mem_flip_image, Y, Set.mem_ofPred_eq, flip_flip, hf, doubleSection]
    by_cases hx : x i = 0
    · have hu : flipEquiv i x = Function.update x i 1 := by
        change Function.update x i (Fin.rev (x i)) = _
        rw [hx]; rfl
      simp [hx,hu]
    · have h1 : x i = 1 := by omega
      have hu : Function.update x i 1 = x := by rw [← h1, Function.update_eq_self]
      simp [h1,hu]
  rwa [ha,hX,hY] at h

end GKWReflection
