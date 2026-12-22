module

public import EH26.Chart70

/-! Reconstruct a decoder job from physical words, including codes in the
padding of the alphabet. No accepted description is needed. -/

@[expose] public section
namespace EH26.Frame.Word73
open Std Trajectory Cert50 Cert64 Describe60 Search57 Truth70
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Valued.Indexed Valued.Indexed.Flat
open scoped Classical
set_option maxHeartbeats 2500000
variable {A B : Type} [da : DecidableEq A] [db : DecidableEq B] {a : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a))
  (s : Schedule A) (l : Round A B) (ans : Answer) (p : Step) (T : Tests)
  (b : Base) (block : Block b.rows b.cols)
  (u : Truth67.Menu B a) (x : b.pattern.Data) (h : Independent x block)

def Runs (j : Truth65.Job b.alphabet) : Prop :=
  ∀ n, 0 < n → ∀ c : Nat → Fin b.alphabet, ∀ i : Fin n,
    run (Sweep.finite b.alphabet) j.oracle (envM x) (color c) j.program (fun _ => i)

omit [DecidableEq B] in
private theorem lists (P : (n : Nat) → (Fin n → B) → Prop)
    (all : ∀ cs : List B, P cs.length cs.get) (n : Nat) (f : Fin n → B) : P n f := by
  have aux (cs : List B) (e : cs.length = n)
      (eq : ∀ i : Fin cs.length, cs.get i = f (Fin.cast e i)) : P n f := by
    subst n
    rw [← show cs.get = f from funext eq]
    exact all cs
  exact aux (List.ofFn f) (by simp) (by simp; intro; rfl)

omit [DecidableEq A] in
theorem recode {G : Type} (t : Oracle B G) (q : Search57.Program G)
    (size : l.new.length ≤ b.alphabet) :
    Runs b x ⟨G,Rank65.pull (Join65.decode l b) t,q⟩ ↔
    ∀ cs : List B, ∀ i : Fin cs.length,
      run (Join65.alphabet l) t (envM x) cs.get q (fun _ => i) := by
  constructor
  · intro ok cs i
    let code : B → Fin b.alphabet := fun y =>
      ⟨l.new.idxOf y,Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (l.allB y)) size⟩
    have left (y : B) : Join65.decode l b (code y) = y := by
      simp only [Join65.decode,code,Word53.lookup (l.allB y),Option.getD_some]
    let c := fun j : Nat => code (cs[j]?.getD l.dummy)
    have eq : Join65.decode l b ∘ (color c : Fin cs.length → Fin b.alphabet) = cs.get := by
      funext j
      simp [color,c,left,j.isLt]
    rw [← eq]
    exact (Rank65.run_map (Sweep.finite _) (Join65.alphabet l) (Join65.decode l b) _ _ t q _).mp
      (ok _ (Nat.zero_lt_of_lt i.isLt) c i)
  · intro all n _ c i
    apply (Rank65.run_map (Sweep.finite _) (Join65.alphabet l) (Join65.decode l b)
      (envM x) (color c) t q (fun _ => i)).mpr
    exact lists (fun m f => ∀ j : Fin m, run (Join65.alphabet l) t (envM x) f q (fun _ => j))
      all n (Join65.decode l b ∘ color c) i

local notation "C" => Table65.pass s l ans p T

theorem exact_iff (ord : Valid o) (check : Table66.checked s l ans p T = true)
    (size : p.alphabet ≤ b.alphabet) :
    Runs b x (Truth70.job o s l ans p T b block u) ↔
    ∀ cs : List B, Rank54.word (C).tests (C).program
      (slate o block x h u cs (C).tests).report := by
  obtain ⟨nd,len,_⟩ := (Table66.checked_iff ..).mp check
  rw [len] at size
  rw [Truth70.job,Join66.job_eq _ _ _ _ _ _ _ _ nd,Join65.job,recode l b x _ _ size]
  cases Subsingleton.elim da (Classical.typeDecidableEq A)
  cases Subsingleton.elim db (Classical.typeDecidableEq B)
  apply forall_congr'
  intro cs
  have r := Truth64.word_iff block x h (slate o block x h u cs (C).tests) (C).tests
    (Truth66.packets block (C).tests (charts o block u)) (Join65.alphabet l)
    (Join65.ranked s l ans p T)
    (Truth66.localized block x h _ (charts o block u) _ (mark o block x h u cs)
      (marks o block x h u cs (C).tests) (zero o block x h u cs) _ _ (by
        generalize Join65.ranked s l ans p T = prog
        induction prog with
        | literal | guard => trivial
        | both _ _ ih jh => exact ⟨ih,jh⟩
        | neg _ ih | block _ _ ih => exact ih
        | atom => exact fun z _ f inc col => realizes o block x h u cs (C).tests ord z f inc col))
    (C).program (Rank65.erase_eq (Table65.raw s l ans p T) ans.width)
  rw [colors o block x h u cs (C).tests] at r
  exact r

end EH26.Frame.Word73
