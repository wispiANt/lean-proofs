module

public import EH26.FrameDistance

@[expose] public section

/-! The Archimedean comparison calculus. -/
namespace EH26.Frame
open Lean.Grind Std

variable {G I : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]
variable {a b c : G}

omit [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem bounded_of_le (h : a ≤ b) : Bounded a b :=
  ⟨1,by simpa only [NatModule.one_nsmul] using h⟩

omit [LT G] [LawfulOrderLT G] in
theorem Bounded.trans (h : Bounded a b) (k : Bounded b c) : Bounded a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  exact ⟨n*m,by rw [NatModule.mul_nsmul]; exact le_trans hn (OrderedAdd.nsmul_le_nsmul hm)⟩

omit [LT G] [LawfulOrderLT G] in
theorem Comparable.trans (h : Comparable a b) (k : Comparable b c) : Comparable a c :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

omit [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Comparable.symm (h : Comparable a b) : Comparable b a := ⟨h.2,h.1⟩

omit [IsLinearOrder G] [OrderedAdd G] in
theorem Tiny.bounded (h : Tiny a b) : Bounded a b :=
  bounded_of_le (Preorder.le_of_lt (tiny_lt h))

theorem Tiny.left (h : Tiny b c) (k : Bounded a b) : Tiny a c :=
  (tiny_iff _ _).mpr fun h' => (tiny_iff _ _).mp h (h'.trans k)

theorem Tiny.right (h : Tiny a b) (k : Bounded b c) : Tiny a c :=
  (tiny_iff _ _).mpr fun h' => (tiny_iff _ _).mp h (k.trans h')

theorem Tiny.trans (h : Tiny a b) (k : Tiny b c) : Tiny a c := h.right k.bounded

theorem Tiny.not_tied (h : Tiny a b) : ¬Comparable a b :=
  fun t => (tiny_iff _ _).mp h t.2

omit [OrderedAdd G] in
theorem Tiny.asymm (h : Tiny a b) (k : Tiny b a) : False :=
  Preorder.not_gt_of_lt (tiny_lt h) (tiny_lt k)

theorem dichotomy (h : ¬Comparable a b) : Tiny a b ∨ Tiny b a := by
  rw [tiny_iff,tiny_iff]
  by_cases ba : Bounded b a
  · exact .inr fun ab => h ⟨ab,ba⟩
  exact .inl ba

/- Same size on every pair implies the same orientation, without
requiring a specified common integer bound on the factors. -/
omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem same_direction {D E : I → I → G}
    (h : ∀ i j, i < j → Comparable (D i j) (E i j)) :
    Distance.Rising D ↔ Distance.Rising E := by
  constructor
  · intro rise x y z xy yz
    exact ((rise x y z xy yz).left (h x y xy).2).right (h y z yz).1
  · intro rise x y z xy yz
    exact ((rise x y z xy yz).left (h x y xy).1).right (h y z yz).2

end EH26.Frame
