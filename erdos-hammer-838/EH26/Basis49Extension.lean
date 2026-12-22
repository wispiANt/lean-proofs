module

public import EH26.Basis49Transfer
public import EH26.Cell48

/-! Embedding the actual configuration preserves the basis over the
image of the original cut. A copied cell in the extension then applies
to arbitrary new tuples. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Lean.Grind Std Cells Cells.Fiber Natural
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] {A : F → Prop} {Y γ : List F} {x y : F}

open Min47 Cell48 EH26.Sweep.Scalar.Field.Uni
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] (f : Map F K)

section
omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem mapped : OrderedRel (fun x y => f.map x = y) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [ops,Ring.intCast_zero] using f.int 0
  · simpa only [ops,Ring.intCast_one] using f.int 1
  · simpa only [ops,Ring.intCast_neg,Ring.intCast_one] using f.int (-1)
  · rintro x _ u _ rfl rfl
    exact f.add x u
  · rintro x _ u _ rfl rfl
    exact f.mul x u
  · rintro x _ u _ rfl rfl
    exact (f.lt x u).symm

theorem Poly.map (p : Poly A Y x) : Poly (over f A) (Y.map f.map) (f.map x) := by
  induction p with
  | const h => exact .const ⟨_,h,rfl⟩
  | var m => exact .var (List.mem_map_of_mem m)
  | @add x y _ _ a b =>
    rw [show f.map (x+y) = f.map x + f.map y from f.add _ _]
    exact .add a b
  | @mul x y _ _ a b =>
    rw [show f.map (x*y) = f.map x * f.map y from f.mul _ _]
    exact .mul a b

theorem Poly.descend {z : K} (p : Poly (over f A) (Y.map f.map) z) :
    ∃ x, Poly A Y x ∧ f.map x = z := by
  induction p with
  | const h =>
    obtain ⟨x,m,rfl⟩ := h
    exact ⟨x,.const m,rfl⟩
  | var m =>
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
    exact ⟨x,.var r,rfl⟩
  | add _ _ a b =>
    obtain ⟨x,r,rfl⟩ := a
    obtain ⟨y,s,rfl⟩ := b
    exact ⟨x+y,r.add s,f.add _ _⟩
  | mul _ _ a b =>
    obtain ⟨x,r,rfl⟩ := a
    obtain ⟨y,s,rfl⟩ := b
    exact ⟨x*y,r.mul s,f.mul _ _⟩

theorem prelist {l : List K} (m : l ⊆ γ.map f.map) :
    ∃ a : List F, a ⊆ γ ∧ a.map f.map = l := by
  induction l with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y l ih =>
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp (m List.mem_cons_self)
    obtain ⟨a,s,rfl⟩ := ih (fun _ h => m (.tail _ h))
    exact ⟨x::a,fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ r) (fun n => s n),rfl⟩

end

theorem mapped_nz : f.map x ≠ 0 ↔ x ≠ 0 :=
  not_congr ((mapped f).eq (x := x) rfl (mapped f).zero).symm

theorem span_map (good : ∀ i ∈ γ, i ≠ 0) (nx : x ≠ 0) :
    Span A γ x ↔ Span (over f A) (γ.map f.map) (f.map x) := by
  have ok (l : List F) (s : l ⊆ γ) (i : F) (m : i ∈ l) :=
    And.intro (good i (s m)) (rfl : f.map i = f.map i)
  constructor
  · rintro ⟨k,a,c,b,sa,sc,hb,n,t⟩
    exact ⟨k,a.map f.map,c.map f.map,f.map b,List.map_subset _ sa,List.map_subset _ sc,
      ⟨b,hb,rfl⟩,(mapped_nz f).mpr n,
      ((mapped f).row f.map rfl rfl nx n (ok a sa) (ok c sc)).mp t⟩
  rintro ⟨k,a,c,_,ma,mc,⟨b,hb,rfl⟩,n,t⟩
  obtain ⟨u,sa,rfl⟩ := prelist f ma
  obtain ⟨v,sc,rfl⟩ := prelist f mc
  have nb := (mapped_nz f).mp n
  exact ⟨k,u,v,b,sa,sc,hb,nb,
    ((mapped f).row f.map rfl rfl nx nb (ok u sa) (ok v sc)).mpr t⟩

theorem indep_map (good : ∀ i ∈ γ, i ≠ 0) (s : Indep A γ) :
    Indep (over f A) (γ.map f.map) := by
  induction γ with
  | nil => trivial
  | cons x γ ih =>
    obtain ⟨n,g⟩ := List.forall_mem_cons.mp good
    rw [Indep] at s
    exact ⟨mt (span_map f g n).mpr s.1,ih g s.2⟩

theorem Basis.map (basis : Basis A Y γ) : Basis (over f A) (Y.map f.map) (γ.map f.map) := by
  have g (i : F) (m : i ∈ γ) := (basis.good i m).2
  refine ⟨?_,indep_map f g basis.indep,?_⟩
  · intro y m
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
    exact ⟨(basis.good x r).1.map f,(mapped_nz f).mpr (g _ r)⟩
  · intro y p n
    obtain ⟨x,a,rfl⟩ := p.descend f
    have nx := (mapped_nz f).mp n
    exact (span_map f g nx).mp (basis.span _ a nx)

theorem Basis.extend_cell (basis : Basis A Y γ) (h : Closed A)
    {bs : List (Band K)} {Z : List K} {u v : K}
    (force : Forces (Fiber.language (fun _ => over f A)) 0 (Y.map f.map) bs)
    (m : Inside bs (Y.map f.map)) (m' : Inside bs Z)
    (same : Fixed (over f A) (Y.map f.map) Z (γ.map f.map))
    (r : Tracks (over f A) (Y.map f.map) Z u v) : sg u = sg v ∧ val u = val v := by
  have n : A (-1) := by
    simpa only [show (0:F)-1 = -1 by grind] using Seed48.sub h (Seed48.zero h) (Seed48.one h)
  exact (basis.map f).transfer
    (forced ⟨0,Seed48.zero h,(mapped f).zero⟩ ⟨-1,n,(mapped f).negOne⟩
      ⟨1,Seed48.one h,(mapped f).one⟩ force m m') same r

end EH26.Frame.Basis49
