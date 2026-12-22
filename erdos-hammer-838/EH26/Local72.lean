module

public import EH26.Parser72

/-! Each part can be proved separately under the same matrix. -/

@[expose] public section
namespace EH26.Frame.Local72
open Std Trajectory Cert50 Cert64 Wire72 Describe60 Batch69
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Valued.Indexed Valued.Indexed.Flat Search57
variable (b : Base) (x : b.pattern.Data)

def Good (p : Part b.alphabet) : Prop :=
  (∀ q ∈ p.clauses, q.holds (ops R) (envM x)) ∧
  ∀ j ∈ p.jobs, ∀ n, 0 < n → ∀ c : Nat → Fin b.alphabet, ∀ i : Fin n,
    run (Sweep.finite b.alphabet) j.oracle (envM x) (color c) j.program (fun _ => i)

theorem batch_iff (ts : List Step) (T : Tests) (ps : List (Part b.alphabet)) :
    (Batch69.batch b ts T ps).description.Accepts x ↔ b.pattern.Valid x ∧ ∀ p ∈ ps, Good b x p := by
  apply Iff.trans (Truth65.assembled_iff (Test69.attach b (ps.flatMap Part.clauses)) ts T (ps.flatMap Part.jobs) x)
  constructor
  · rintro ⟨valid,jobs⟩
    obtain ⟨base,clauses⟩ := Test69.checked b _ x valid
    exact ⟨base,fun p hp =>
      ⟨fun q hq => clauses q (List.mem_flatMap.mpr ⟨p,hp,hq⟩),
       fun j hj => jobs j (List.mem_flatMap.mpr ⟨p,hp,hj⟩)⟩⟩
  · rintro ⟨valid,parts⟩
    refine ⟨⟨?_,valid.2⟩,?_⟩
    · change (Sentence.both b.scalar (.all (ps.flatMap Part.clauses) id)).holds _ _
      rw [Sentence.holds,Sentence.all_iff]
      refine ⟨valid.1,?_⟩
      intro q hq
      obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hq
      exact (parts p hp).1 q h
    · intro j hj
      obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hj
      exact (parts p hp).2 j h

variable {u : Family} {B : Type} [DecidableEq B] {a : Nat}
  (t : OptionTable u) (m : Machine u B) (l : Block b.rows b.cols)
  (O : Sweep.Pivot.OrderTable (Order69.Label a)) (T : Tests)
  (v : Stage a) (vs : List (Stage a))

theorem finish_iff :
    (∃ d, Parser72.finish t m b l O T v vs = some d ∧ ∃ y, d.Accepts y) ↔
    ∃ out, Run72.build O b l m.schedule (v::vs) T = some out ∧
      End66.answerCheck m t v.ans v.row.step T = true ∧
      ∃ y, b.pattern.Valid y ∧ ∀ p ∈ out.parts, Good b y p := by
  unfold Parser72.finish
  cases eq : Run72.build O b l m.schedule (v::vs) T with
  | none => simp
  | some out =>
    cases h : End66.answerCheck m t v.ans v.row.step T <;> simp <;> exact exists_congr fun _ => batch_iff ..

end EH26.Frame.Local72
