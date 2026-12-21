module

public import BM.Statement
public import BM.Reduced
public import BM.CompileRows

@[expose] public section

/-! For fixed numbers of common and repeated scales, solve for all
direction coefficients simultaneously in the ordered group. -/
namespace BM.Compile
open Std Lean.Grind EH26.Frame EH26.Frame.Linear EH26.Sweep.Scalar.Field BM.Scale

variable {c r : Nat} {G : Type} [IntModule G] [LE G] [LT G]
  [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

def Leads (t : Table c r) (f : Name c r → G) (s : Sign) (l : List (Name c r)) :=
  (s = .zero ∧ ∀ x ∈ l, f x = 0) ∨
  ∃ x ∈ l, f x ≠ 0 ∧ sgn (f x) = s ∧ ∀ y ∈ l, above t y x → f y = 0

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem cons_leads {t : Table c r} (h : Valid t) (f : Name c r → G) (s : Sign)
    (x : Name c r) (l : List (Name c r)) (first : ∀ y ∈ l, above t x y) :
    Leads t f s (x::l) ↔ (f x ≠ 0 ∧ sgn (f x) = s) ∨ (f x = 0 ∧ Leads t f s l) := by
  constructor
  · rintro (⟨z,a⟩|⟨y,m,nz,e,lead⟩)
    · exact .inr ⟨a _ (.head _),.inl ⟨z,fun i hi => a i (.tail _ hi)⟩⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl ⟨nz,e⟩
    exact .inr ⟨lead x (.head _) (first y m),.inr ⟨y,m,nz,e,fun i hi => lead i (.tail _ hi)⟩⟩
  · rintro (⟨nz,e⟩|⟨z,⟨s',a⟩|⟨y,m,nz,e,lead⟩⟩)
    · refine .inr ⟨x,.head _,nz,e,?_⟩
      intro y hy yx
      rcases List.mem_cons.mp hy with rfl|m
      · simp [h.irrefl] at yx
      have bad := h.trans _ _ _ (first _ m) yx
      simp [h.irrefl] at bad
    · exact .inl ⟨s',List.forall_mem_cons.mpr ⟨z,a⟩⟩
    exact .inr ⟨y,.tail _ m,nz,e,List.forall_mem_cons.mpr ⟨fun _ => z,lead⟩⟩

theorem nonzero_iff (a : G) (s : Sign) :
    a ≠ 0 ∧ sgn a = s ↔ (a < 0 ∧ s = .neg) ∨ (0 < a ∧ s = .pos) := by
  unfold sgn
  split <;> grind

theorem directions_iff {t : Table c r} (h : Valid t) (d k : Nat) (xs : List G)
    (p : Test) (l : List (Name c r)) (ord : l.Pairwise (fun i j => above t i j = true)) :
    Directions.satisfies xs p.sign (l.map (coeffRow d k p)) ↔
      Leads t ((unpack c r d k xs).coeff p) p.sign l := by
  induction l with
  | nil => simp [Directions.satisfies,Leads]
  | cons x l ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    rw [List.map_cons,Directions.satisfies,dot_coeff,cons_leads h _ _ _ _ first,
      nonzero_iff,ih tail,_root_.or_assoc]

theorem constraints_iff {t : Table c r} (h : Valid t) (d k : Nat) (xs : List G)
    (ps : List Test) :
    (∀ q ∈ constraints t d k ps, Directions.satisfies xs q.2 q.1) ↔
      ∀ p ∈ ps, (unpack c r d k xs).Passes t p := by
  simp only [constraints,List.forall_mem_map,directions_iff h _ _ _ _ _ (ordered h _),
    Leads,mem_sorted,Dir.Passes]

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] {v : Valuation F G}

theorem correct (h : EH26.Valued.Laws v) (c r d k : Nat) (ps : List Test) :
    check c r d k ps = true ↔ Certificate G c r d k ps := by
  simp only [check,List.any_eq_true,Bool.and_eq_true,valid_iff,Directions.correct h]
  constructor
  · rintro ⟨t,_,ht,xs,_,a⟩
    exact ⟨t,unpack c r d k xs,ht,sized _ _ _ _ _,(constraints_iff ht d k xs ps).mp a⟩
  · rintro ⟨t,D,ht,size,a⟩
    obtain ⟨xs,l,rfl⟩ := pack D size
    obtain ⟨s,hs,vs,eq⟩ := reduced_cover ht
    refine ⟨s,hs,vs,xs,l,(constraints_iff vs d k xs ps).mpr ?_⟩
    simpa only [Dir.Passes,eq] using a
end BM.Compile
