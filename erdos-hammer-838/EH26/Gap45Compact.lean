module

public import EH26.Gap45Transfer

/-! Realize all finite diagrams simultaneously with the same
original positions, using the diagonal embedding into an ultrapower. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Gap45
open Std Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F]

structure Request where
  left : List Index
  right : List Index
  test : Sentence

abbrev Trials := List Request

namespace Data
variable (d : Data C F)

def AtLimit (s : Support) (x : F) (U : Ultra Trials) (w : Matrix (U.Power F) 1 d.m)
    (xs : List Index) (a : Sentence) :=
  a.holds (ops (U.Power F)) (extend (ops (U.Power F)) w
    (U.assign (fun _ => withOne x (d.ctx s xs))))

def Replacement (J : Window) (s : Support) (x : F) (U : Ultra Trials)
    (w : Matrix (U.Power F) 1 d.m) :=
  (∀ xs, J.On xs → ∀ p ∈ d.targets (xs.map d.color), d.AtLimit ⟨[],[]⟩ x U w xs p) ∧
  ∀ xs ys, J.On xs → J.On ys → xs.map d.color = ys.map d.color →
    ∀ p, d.AtLimit s x U w xs p ↔ d.AtLimit s x U w ys p

theorem limit_iff (s : Support) (x : F) (U : Ultra Trials) (w : Trials → Matrix F 1 d.m)
    (xs : List Index) (a : Sentence) :
    d.AtLimit s x U (U.matrix w) xs a ↔ U.large (fun t => d.Test s x xs (w t) a) := by
  unfold AtLimit
  rw [U.extend_eq,U.los]
  rfl

/-- Each finite list of requests is solved on the ordered union of all
its required positions. Requests outside the window impose no condition. -/
theorem rechoose {s : Support} {x : F} {J : Window}
    (paint : Index.painted d.color) (full : ∀ a, a ∈ d.colors)
    (same : d.Same s J) (defn : d.Defines s x)
    (all : d.Projected J x) :
    ∃ U : Ultra Trials, ∃ w, d.Replacement J s x U w := by
  have finite (ts : Trials) : ∃ w, ∀ r ∈ ts,
      (J.On r.left → d.Target r.left x w) ∧
      (J.On r.left → J.On r.right → r.left.map d.color = r.right.map d.color →
        (d.Test s x r.left w r.test ↔ d.Test s x r.right w r.test)) := by
    obtain ⟨zs,hz,m⟩ := collect J (ts.flatMap fun r => r.left ++ r.right)
    obtain ⟨w,t,b⟩ := d.rechoose_finite paint full same defn all (ts.map Request.test) hz
    refine ⟨w,fun r hr => ?_⟩
    have left (u : J.On r.left) : r.left.Sublist zs :=
      embed u.1 hz.1 (fun _ i => m _ (List.mem_flatMap.mpr
        ⟨_,hr,List.mem_append_left _ i⟩) (u.2 _ i))
    refine ⟨fun h => t _ (left h),fun h k eq => b _ _ (left h) ?_ eq _
      (List.mem_map.mpr ⟨_,hr,rfl⟩)⟩
    exact embed k.1 hz.1 (fun _ i => m _ (List.mem_flatMap.mpr
        ⟨_,hr,List.mem_append_right _ i⟩) (k.2 _ i))
  obtain ⟨U,fine⟩ := Ultra.fine Request
  obtain ⟨w,ok⟩ := Classical.axiomOfChoice finite
  refine ⟨U,U.matrix w,?_,?_⟩
  · intro xs hx p hp
    rw [d.limit_iff]
    exact U.mono (fine ⟨xs,xs,p⟩) (fun t m => (ok t _ m).1 hx p hp)
  · intro xs ys hx hy eq p
    rw [d.limit_iff,d.limit_iff]
    exact U.congr (U.mono (fine ⟨xs,ys,p⟩) (fun t m => (ok t _ m).2 hx hy eq))

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

/-- Coordinatewise consequence of minimizing the parameter count over
restrictions, enlargements by raw exterior positions, substitutions and
ordered real closed extensions. The old rows are embedded diagonally. -/
def Minimal :=
  ∀ (J : Window) (s : Support), s.Outside J → ∀ x, d.Defines s x →
    ∀ U : Ultra Trials, P.IVT (U.Power F) → ∀ w, ¬d.Replacement J s x U w

theorem remove (iv : P.IVT F) (minimal : d.Minimal)
    (paint : Index.painted d.color) (full : ∀ a, a ∈ d.colors)
    {s : Support} {x : F} {J : Window} (outside : s.Outside J)
    (same : d.Same s J) (defn : d.Defines s x)
    (all : d.Projected J x) : False := by
  obtain ⟨U,w,h⟩ := d.rechoose paint full same defn all
  exact minimal J s outside x defn U (U.ivt iv) w h

end Data
end EH26.Frame.Gap45
