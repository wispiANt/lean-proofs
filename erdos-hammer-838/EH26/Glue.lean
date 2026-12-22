module

public import EH26.Bridge
public import EH26.Covers
public import EH26.GeoTangent

@[expose] public section
namespace EH26.Splice
open EH26.Geo EH26.Alt Erdos838.Geometry EH25.Geo.Cutting

variable {A B : List Point} {p q u v : Point} {d : Dir}

theorem glue (h : Homogeneous (A++[u]) d) (g : Homogeneous (u::B) d)
    (l : ∀ x ∈ A, x.x < u.x) (r : ∀ x ∈ B, u.x < x.x)
    (t : ∀ x ∈ A, ∀ y ∈ B, val d x u < val d u y) :
    Homogeneous (A++u::B) d := by
  intro a ha b hb c hc ab bc
  simp only [List.mem_append,List.mem_cons] at ha hb hc
  by_cases lo : c.x ≤ u.x
  · exact h a (by simp; grind) b (by simp; grind) c (by simp; grind) ab bc
  by_cases hi : u.x ≤ a.x
  · exact g a (by simp; grind) b (by simp; grind) c (by simp; grind) ab bc
  have aa : a ∈ A := by grind
  have cc : c ∈ B := by grind
  apply (turn d a b c).mpr
  rcases hb with bb|rfl|bb
  · have bu := l b bb
    have e := (turn d a b u).mp (h a (by simp [aa]) b (by simp [bb]) u (by simp) ab bu)
    have := (between bu (r c cc) (t b bb c cc)).1
    grind
  · exact t a aa c cc
  · have ub := r b bb
    have e := (turn d u b c).mp (g u (by simp) b (by simp [bb]) c (by simp [cc]) ub bc)
    have := (between (l a aa) ub (t a aa b bb)).2
    grind
end EH26.Splice
