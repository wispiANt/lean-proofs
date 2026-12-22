module

public import EH26.Distribute52
public import EH26.Type52

/-! Every tape observation of the chosen degree is multilinear on the
word columns, with named coefficients after the change of basis. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Lead52
open Std Lean.Grind
section
variable {R K : Type} [DecidableEq R] [Field K] {d : R → Nat}
    (k : Key d) (z : K) (x : Columns K d) (r : R)

theorem unchanged (a : Col K (d r)) (rs : List R) (no : r ∉ rs) :
    monomial (put x r a) k z rs = monomial x k z rs := by
  induction rs with
  | nil => rfl
  | cons i is ih =>
    simp only [List.mem_cons,_root_.not_or] at no
    unfold monomial at *
    simp only [List.foldr_cons,put_miss _ _ _ no.1,ih no.2]

theorem isolate (rs : List R) (nd : rs.Nodup) (m : r ∈ rs) :
    ∃ c : K, ∀ a : Col K (d r), monomial (put x r a) k z rs = a (k r) * c := by
  induction rs with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    by_cases h : r = i
    · subst i
      refine ⟨monomial x k z is,fun a => ?_⟩
      change put x r a r (k r) * monomial _ _ _ is = _
      rw [put_hit,unchanged _ _ _ _ _ _ no]
    obtain ⟨c,hc⟩ := ih nd ((List.mem_cons.mp m).resolve_left h)
    refine ⟨x i (k i)*c,fun a => ?_⟩
    change put x r a i (k i) * monomial _ _ _ is = _
    rw [put_miss _ _ _ h,hc]
    grind

theorem linear (rs : List R) (nd : rs.Nodup) (all : ∀ i, i ∈ rs) :
    Multilinear (fun u : Columns K d => monomial u k z rs) := by
  intro x r
  obtain ⟨c,h⟩ := isolate k z x r rs nd (all r)
  constructor <;> intros <;> simp only [h] <;> grind

theorem plus {f g : Columns K d → K} (a : Multilinear f) (b : Multilinear g) :
    Multilinear (fun x => f x + g x) := by
  intro x r
  constructor
  · intro u v
    simp only [(a x r).1,(b x r).1]
    grind
  intro t v
  simp only [(a x r).2,(b x r).2]
  grind
end
end EH26.Frame.Lead52
