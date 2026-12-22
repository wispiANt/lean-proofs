module

public import EH26.FrameSizes

/-! Distinct symbol occurrences cannot tie in size. Uniformity
is required for integer bounds on the anchored data, before passing to
sizes. The two endpoints are fixed throughout. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std
variable {G I : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]
variable {A B : Type}

structure Anchors (D : B → I → I → G) where
  l : I
  r : I
  room : l < r
  dense : Dense I
  dist : ∀ b, Distance (D b)
  gaps : ∀ b c, b ≠ c → ∀ i j, i < j → ¬Comparable (D b i j) (D c i j)

namespace Anchors
variable {D : B → I → I → G} (H : Anchors D)

def Inside (i : I) := H.l < i ∧ i < H.r

noncomputable def rep (b : B) (i : I) : G := by
  classical
  exact if Distance.Rising (D b) then D b H.l i else D b i H.r

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem left {b : B} (h : Distance.Rising (D b)) (i : I) : H.rep b i = D b H.l i := by
  simp [rep,h]

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem right {b : B} (h : ¬Distance.Rising (D b)) (i : I) : H.rep b i = D b i H.r := by
  simp [rep,h]

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem rising {b : B} (h : Distance.Rising (D b)) {i j : I}
    (hi : H.Inside i) (ij : i < j) : Tiny (H.rep b i) (H.rep b j) := by
  rw [H.left h,H.left h]
  exact (H.dist b).left_anchor h hi.1 ij

theorem falling {b : B} (h : ¬Distance.Rising (D b)) {i j : I}
    (hj : H.Inside j) (ij : i < j) : Tiny (H.rep b j) (H.rep b i) := by
  rw [H.right h,H.right h]
  exact (H.dist b).right_anchor ((H.dist b).direction.resolve_left h) ij hj.2

theorem distinct (b : B) {i j : I} (hi : H.Inside i) (hj : H.Inside j)
    (ij : i < j) : ¬Comparable (H.rep b i) (H.rep b j) := by
  by_cases h : Distance.Rising (D b)
  · exact (H.rising h hi ij).not_tied
  · exact fun e => (H.falling h hj ij).not_tied e.symm

/-- Uniform signs for the linear tests which compare two magnitudes
after multiplying one by any natural number. -/
def Alike (a b c d : G) : Prop :=
  ∀ n : Nat, (a ≤ n • b ↔ c ≤ n • d) ∧ (b ≤ n • a ↔ d ≤ n • c)

omit [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Alike.same {a b c d : G} (h : Alike a b c d) : Comparable a b → Comparable c d := by
  rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
  exact ⟨⟨m,(h m).1.mp hm⟩,⟨n,(h n).2.mp hn⟩⟩

theorem Alike.lt {a b c d : G} (h : Alike a b c d) : Tiny a b ↔ Tiny c d := by
  rw [tiny_iff,tiny_iff]
  exact not_congr (exists_congr fun n => (h n).2)

def SameOrder (i j i' j' : I) := (i < j ↔ i' < j') ∧ (j < i ↔ j' < i')

def Uniform : Prop :=
  ∀ b c i j i' j', H.Inside i → H.Inside j → H.Inside i' → H.Inside j' →
    SameOrder i j i' j' → Alike (H.rep b i) (H.rep c j) (H.rep b i') (H.rep c j')

theorem common_gap {g : G} {b : B}
    (h : ∀ i j, H.Inside i → H.Inside j → Alike (H.rep b i) g (H.rep b j) g)
    {i : I} (hi : H.Inside i) : ¬Comparable (H.rep b i) g := by
  obtain ⟨j,ij,jr⟩ := H.dense _ _ hi.2
  have hj : H.Inside j := ⟨Preorder.lt_trans hi.1 ij,jr⟩
  exact fun e => H.distinct b hi hj ij (e.trans ((h i j hi hj).same e).symm)

theorem off_gap (h : H.Uniform) (b c : B)
    {i j : I} (hi : H.Inside i) (hj : H.Inside j) (ij : i < j) :
    ¬Comparable (H.rep b i) (H.rep c j) := by
  obtain ⟨k,ik,kj⟩ := H.dense _ _ ij
  have hk : H.Inside k := ⟨Preorder.lt_trans hi.1 ik,Preorder.lt_trans kj hj.2⟩
  have e := h b c i j k j hi hj hk hj (by simp [SameOrder,ij,kj,Preorder.not_gt_of_lt ij,Preorder.not_gt_of_lt kj])
  exact fun t => H.distinct b hi hk ik (t.trans (e.same t).symm)

theorem opposite_gap (h : H.Uniform) {b c : B}
    (inc : Distance.Rising (D b)) (dec : ¬Distance.Rising (D c))
    {i : I} (hi : H.Inside i) : ¬Comparable (H.rep b i) (H.rep c i) := by
  obtain ⟨j,ij,jr⟩ := H.dense _ _ hi.2
  have hj : H.Inside j := ⟨Preorder.lt_trans hi.1 ij,jr⟩
  intro t
  have t' := (h b c i i j j hi hi hj hj (by simp [SameOrder,Preorder.lt_irrefl])).same t
  exact (H.rising inc hi ij).asymm (((H.falling dec hj ij).left t'.1).right t.2)

theorem same_gap (h : H.Uniform) {b c : B} (ne : b ≠ c)
    {i : I} (hi : H.Inside i) : ¬Comparable (H.rep b i) (H.rep c i) := by
  by_cases inc : Distance.Rising (D b)
  · by_cases inc' : Distance.Rising (D c)
    · rw [H.left inc,H.left inc']
      exact H.gaps b c ne _ _ hi.1
    exact H.opposite_gap h inc inc' hi
  by_cases inc' : Distance.Rising (D c)
  · exact fun t => H.opposite_gap h inc' inc hi t.symm
  rw [H.right inc,H.right inc']
  exact H.gaps b c ne _ _ hi.2

theorem repeated_gap (h : H.Uniform) {b c : B}
    {i j : I} (hi : H.Inside i) (hj : H.Inside j) (ne : (b,i) ≠ (c,j)) :
    ¬Comparable (H.rep b i) (H.rep c j) := by
  rcases LinearOrder.trichotomy i j with lt | eq | gt
  · exact H.off_gap h _ _ hi hj lt
  · subst j
    exact H.same_gap h (fun eq => ne (by rw [eq])) hi
  · exact fun t => H.off_gap h _ _ hj hi gt t.symm

end Anchors
end EH26.Frame
