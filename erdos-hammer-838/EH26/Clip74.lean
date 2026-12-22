module

public import EH26.Round62

/-! A packet stores finitely many reference addresses. The program
of a pass reads them only through its monomials, so cutting the reference
map below the number of tape slots changes nothing. Coefficient signs are
read only at the listed polynomials. -/

@[expose] public section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Clip74
open Trajectory Cert50 Linear Cell48 Place49 Syntax60
open Sweep.Scalar Sweep.Scalar.Field.Uni
open scoped Classical

def Small (N : Nat) : Term → Prop
  | .int _ => True
  | .var _ _ j => j < N
  | .add t u | .mul t u => Small N t ∧ Small N u

theorem subst_small {N : Nat} {f g : Env Term} (h : ∀ d i j, j < N → f d i j = g d i j) :
    ∀ t, Small N t → Subst.term f t = Subst.term g t
  | .int _, _ => rfl
  | .var d i j, k => h d i j k
  | .add t u, k => by rw [Subst.term,Subst.term,subst_small h t k.1,subst_small h u k.2]
  | .mul t u, k => by rw [Subst.term,Subst.term,subst_small h t k.1,subst_small h u k.2]

variable {A B : Type}

theorem word_sub (α : List Place49.Slot) (d : Nat) : ∀ w ∈ words α d, w ⊆ α := by
  induction d with
  | zero => intro w h; cases List.mem_singleton.mp h; simp
  | succ d ih =>
    intro w h
    rcases List.mem_cons.mp h with rfl | h
    · simp
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact List.cons_subset.mpr ⟨ht,ih u hu⟩

theorem product_small (s : Schedule A) (l : Round A B) (w : List Place49.Slot)
    (h : w ⊆ cells (.play s l)) : Small (cells (.play s l)).length (product s w) := by
  have size : (cells (.play s l)).length = l.width + (cells s).length := by simp [cells]
  induction w with
  | nil => trivial
  | cons t w ih =>
    refine ⟨?_,ih fun _ m => h (.tail _ m)⟩
    have m := h (.head _)
    match t with
    | (0,j) =>
      have : j < l.width := by simpa [cells] using m
      change j < _
      omega
    | (d+1,j) =>
      have : (d,j) ∈ cells s := by simpa [cells] using m
      have := List.idxOf_lt_length_of_mem this
      change (cells s).idxOf (d,j) < _
      omega

theorem terms_small (s : Schedule A) (l : Round A B) (d : Nat) (i) :
    Small (cells (.play s l)).length (terms s l d i) :=
  product_small s l _ (word_sub _ _ _ (List.get_mem _ _))

variable (C : Cert A B) (r : B → Bool → Nat → Nat)
  (u : (Env (Coeff50.Entry C.layout) × Term) → Field.Sign)

/-- Replace the references and the sign table. -/
@[implicit_reducible] def swap : Cert A B := { C with ref := r, target := u }

variable {C r u} {N : Nat} (small : ∀ i, Small N (C.layout.terms i))
  (refs : ∀ b z i, i < N → r b z i = C.ref b z i)
  (signs : ∀ p ∈ C.polys, u p = C.target p)
local notation "C'" => swap C r u
include small refs

theorem factor_eq (b : B) (j : Fin (C.layout.dim b)) :
    Start61.factorTerm (C') b j = Start61.factorTerm C b j := by
  unfold Start61.factorTerm
  congr 1
  funext i
  exact subst_small (fun d _ k hk => by
    change Term.var _ 0 (r _ _ _) = _
    rw [refs _ _ _ hk]
    rfl) _ (small i)

theorem ref_eq (b : B) (j : Fin C.n) :
    Response62.refTerm (C') b j = Response62.refTerm C b j :=
  subst_small (fun d _ k hk => by
    change Term.var _ 0 (r _ _ _) = _
    rw [refs _ _ _ hk]) _ (small j)

theorem coeff_eq (p) : Start61.coeff (C') p = Start61.coeff C p := by
  unfold Start61.coeff
  congr 1
  funext d i j
  exact congrArg (Term.mul _) (factor_eq small refs _ _)

theorem terms_eq : Start61.terms (C') = Start61.terms C := by
  unfold Start61.terms
  rw [funext (coeff_eq (u:=u) small refs)]
  rfl

theorem pair_eq : Response62.pair (C') = Response62.pair C := by
  unfold Response62.pair
  simp only [ref_eq (u:=u) small refs]
  rfl

theorem point_eq (init : Bool) (n : Nat) :
    Response62.pointTest (C') init n = Response62.pointTest C init n := by
  unfold Response62.pointTest Response62.pointBody
  rw [terms_eq small refs]
  rfl

theorem option_eq (b : B) (n : Nat) :
    Response62.optionTest (C') b n = Response62.optionTest C b n := by
  unfold Response62.optionTest Response62.colTest Response62.colBody
  rw [point_eq small refs]
  simp only [factor_eq (u:=u) small refs]
  rfl

theorem safe_eq (b : B) (n : Nat) :
    Response62.safeTest (C') b n = Response62.safeTest C b n := by
  unfold Response62.safeTest Response62.safeBody
  simp only [factor_eq (u:=u) small refs]
  rfl

theorem transitions_eq : Response62.transitions (C') = Response62.transitions C := by
  unfold Response62.transitions Response62.program Response62.atoms
  simp only [point_eq (u:=u) small refs,option_eq (u:=u) small refs,safe_eq (u:=u) small refs]
  rfl

include signs

theorem site_eq : Start61.site (C') = Start61.site C := by
  have body : Start61.body (C') = Start61.body C := by
    unfold Start61.body
    simp only [factor_eq (u:=u) small refs,coeff_eq (u:=u) small refs]
    have h (ps : List (Env (Coeff50.Entry C.layout) × Term)) (sub : ps ⊆ C.polys) :
        Sentence.all ps (fun p => Matrix54.signed (u p) (Start61.coeff C p)) =
        Sentence.all ps (fun p => Matrix54.signed (C.target p) (Start61.coeff C p)) := by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        have e := ih fun _ m => sub (.tail _ m)
        unfold Sentence.all at e ⊢
        simp only [List.foldr_cons,signs p (sub (.head _)),e]
    exact congrArg (fun q => Sentence.both _ (.both _ q)) (h C.polys fun _ m => m)
  unfold Start61.site
  rw [body]
  rfl

theorem joint_eq (width n : Nat) : Start61.joint (C') width n = Start61.joint C width n := by
  unfold Start61.joint Start61.source Start61.localTest
  rw [site_eq small refs signs,terms_eq small refs]
  rfl

/-- The compiled program does not see the change. -/
theorem compile_eq (width : Nat) :
    (Round62.compile (C') width).program = (Round62.compile C width).program := by
  unfold Round62.compile Response62.source
  dsimp only
  rw [transitions_eq small refs,pair_eq small refs]
  exact congrArg (fun j => Combined55.combine (.both j _) _) (joint_eq small refs signs width _)

end EH26.Frame.Clip74
