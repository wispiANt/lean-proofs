module

public import EH26.ValuedReplace

/-! Eliminate one innermost scalar over an arbitrary finite nonempty
index set. The code contains no word length. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Indexed
variable {A B I : Type}

def choose (d : Depth) (k : Kind) (p : Body A B) (s : Name A) : Body A B :=
  .block s.arity (.both (.atom s.key (List.range s.arity) (bind k s.body))
      (replace d k s 0 p))

def project (seed : A) (d : Depth) (k : Kind) (p : Body A B) :=
  Index.any (full seed :: names k p) (choose d k p)

variable (v : Valuation F G) {d : Depth} (w : World A I F G)
    (g : B → List I → Prop) (k : Kind) (ρ : Nat → I)

theorem choose_iff (h : Good d w) (p : Body A B) (s : Name A) :
    (choose d k p s).holds g (reader v w) ρ ↔
    ∃ x, (∃ t, Name.atIndex v w k s x t) ∧ p.holds g (region v w k s x) ρ := by
  rw [choose,Index.holds]
  apply exists_congr
  intro x
  rw [Index.holds,Index.holds,stack_args,reader,bind_iff,replace_iff v g k h _ _ (fits _ _ _)]
  rfl

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem finite_cuts (alphabet : List I) (all : ∀ i, i ∈ alphabet) (ns : List (Name A)) :
    ∃ cs : List (Edge.Pred (LineType F G k)), ∀ c,
      c ∈ cs ↔ ∃ s ∈ ns, ∃ x, c = Name.atIndex v w k s x := by
  induction ns with
  | nil => exact ⟨[],by simp⟩
  | cons s ns ih =>
    obtain ⟨cs,q⟩ := ih
    obtain ⟨xs,t⟩ := finite alphabet all s.arity
    refine ⟨xs.map (Name.atIndex v w k s) ++ cs,fun c => ?_⟩
    rw [List.mem_append,q]
    constructor
    · rintro (m|⟨a,n,x,e⟩)
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
        exact ⟨s,.head _,x,rfl⟩
      exact ⟨a,.tail _ n,x,e⟩
    rintro ⟨a,m,x,rfl⟩
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨y,n,eq⟩ := t x
      exact .inl (List.mem_map.mpr ⟨y,n,by unfold Name.atIndex; rw [eq]⟩)
    exact .inr ⟨a,m,x,rfl⟩

theorem region_iff (h : Laws v) (s : Name A) (x : Nat → I) (y : LineType F G k)
    (m : Name.atIndex v w k s x y) (p : Body A B)
    (ok : ∀ a ∈ names k p, ∀ z, Name.atIndex v w k a z y →
      ∀ t, Name.atIndex v w k s x t → Name.atIndex v w k a z t) :
    p.holds g (region v w k s x) ρ ↔
    p.holds g (reader v (pushWorld w k y)) ρ := by
  induction p generalizing ρ with
  | literal | guard => rfl
  | atom a is p =>
    let cs := fun i => Edge.cut (onLine v (w a (is.map ρ)) k p) i
    apply Edge.near_iff (cs:=(List.range (count k p+1)).map cs) _ m
    · intro c t
      obtain ⟨i,n,rfl⟩ := List.mem_map.mp t
      let b : Name A := ⟨a,is.length,segment k p i⟩
      have hb : b ∈ names k (.atom (B:=B) a is p) := List.mem_map.mpr ⟨i,n,rfl⟩
      obtain ⟨z,e⟩ := realizes (is.map ρ) ρ
      rw [List.length_map] at e
      have q := ok b hb z
      simp only [Name.atIndex,b,e,segment_eq] at q
      exact q
    · exact ⟨_,count_ok v _ k h p,fun i t => List.mem_map.mpr
        ⟨i,List.mem_range.mpr (by omega),rfl⟩⟩
  | neg _ ih => exact not_congr (ih ρ ok)
  | both _ _ ih jh =>
    exact and_congr (ih ρ fun _ t => ok _ (List.mem_append_left _ t))
      (jh ρ fun _ t => ok _ (List.mem_append_right _ t))
  | block _ _ ih => exact exists_congr fun _ => ih _ ok

theorem project_iff (h : Laws v) (good : Good d w)
    (alphabet : List I) (all : ∀ i, i ∈ alphabet) (seed : A) (p : Body A B) :
    (project seed d k p).holds g (reader v w) ρ ↔
    ∃ y : LineType F G k, p.holds g (reader v (pushWorld w k y)) ρ := by
  obtain ⟨cs,b⟩ := finite_cuts v w k alphabet all (names k p)
  have up' : ∀ t ∈ cs, Edge.Up t := by
    intro t m
    obtain ⟨s,n,x,rfl⟩ := (b t).mp m
    exact up v w k p s n x
  simp only [project,Index.any_iff,choose_iff v w g k ρ good]
  constructor
  · rintro ⟨s,_,x,ne,q⟩
    obtain ⟨y,m,t⟩ := Edge.bottom cs up' _ ne
    exact ⟨y,(region_iff v w g k ρ h s x y m p
      fun a n z => t _ ((b _).mpr ⟨a,n,z,rfl⟩)).mp q⟩
  rintro ⟨y,q⟩
  obtain ⟨t,m,r,z⟩ := Edge.tight cs up' y
  have ex : ∃ s ∈ full seed :: names k p, ∃ x, t = Name.atIndex v w k s x := by
    rcases List.mem_cons.mp m with e|e
    · exact ⟨_,.head _,ρ,e.trans (full_eq v w k seed ρ).symm⟩
    obtain ⟨s,n,x,eq⟩ := (b t).mp e
    exact ⟨s,.tail _ n,x,eq⟩
  obtain ⟨s,n,x,rfl⟩ := ex
  exact ⟨s,n,x,⟨y,r⟩,(region_iff v w g k ρ h s x y r p
    fun a e u => z _ ((b _).mpr ⟨a,e,u,rfl⟩)).mpr q⟩

end Indexed
end EH26.Valued
