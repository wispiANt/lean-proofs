module
@[expose] public section
namespace Corner
abbrev Clause := List Nat
def Holds (v : Nat → Bool) (i : Nat) := v (i / 2) = decide (i % 2 = 0)
def Sat (v : Nat → Bool) (c : Clause) := ∃ i ∈ c, Holds v i
def FalseBits (v : Nat → Bool) (b : Nat) := ∀ i, b.testBit i = true → ¬ Holds v i
def mark (b i : Nat) := b ||| (1 <<< i)
def flip (i : Nat) := if i % 2 = 0 then i+1 else i-1

theorem extend {v b i} (h : FalseBits v b) (hn : ¬ Holds v i) : FalseBits v (mark b i) := by
  intro j bit
  simp [mark,Nat.testBit_shiftLeft] at bit
  rcases bit with old | ⟨ge,eq⟩
  · exact h j old
  · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at eq
    have : j = i := by omega
    exact this.symm ▸ hn

theorem opposite {v i} (h : Holds v i) : ¬ Holds v (flip i) := by
  have a : flip i / 2 = i / 2 := by unfold flip; split <;> omega
  have b : flip i % 2 = 0 ↔ i % 2 ≠ 0 := by unfold flip; split <;> omega
  unfold Holds at *
  rw [a,h]
  simp [b]; omega

def run (b : Nat) : List (Clause × Nat) → Clause → Bool
  | [], c => c.all (fun i => b.testBit i)
  | (c,p)::t, last => c.all (fun i => i == p || b.testBit i) &&
      run (mark b (flip p)) t last

theorem sound {v : Nat → Bool} {b : Nat} {t : List (Clause × Nat)} {last : Clause}
    (fb : FalseBits v b) (ok : run b t last = true)
    (rows : ∀ x ∈ t, Sat v x.1) (endrow : Sat v last) : False := by
  induction t generalizing b with
  | nil =>
    obtain ⟨i,hi,h⟩ := endrow
    exact fb i (List.all_eq_true.mp ok i hi) h
  | cons x t ih =>
    obtain ⟨c,p⟩ := x
    simp only [run,Bool.and_eq_true] at ok
    obtain ⟨i,hi,h⟩ := rows (c,p) (by simp)
    have e := List.all_eq_true.mp ok.1 i hi
    simp only [Bool.or_eq_true,beq_iff_eq] at e
    have hp : Holds v p := (e.resolve_right (fun bit => fb i bit h)) ▸ h
    exact ih (extend fb (opposite hp)) ok.2 (fun x hx => rows x (by simp [hx]))

def assumeNeg : Clause → Nat
  | [] => 0
  | i::t => mark (assumeNeg t) i

theorem assumeSound {v c} (h : ¬ Sat v c) : FalseBits v (assumeNeg c) := by
  induction c with
  | nil => intro i hi; simp [assumeNeg] at hi
  | cons i t ih =>
    apply extend
    · exact ih fun ⟨j,hj,e⟩ => h ⟨j,by simp [hj],e⟩
    · exact fun e => h ⟨i,by simp,e⟩

structure Step where
  out : Clause
  units : List (Clause × Nat)
  last : Clause

def Step.valid (s : Step) := run (assumeNeg s.out) s.units s.last
def Step.ready (v : Nat → Bool) (s : Step) :=
  (∀ x ∈ s.units, Sat v x.1) ∧ Sat v s.last

theorem derived {v s} (ok : Step.valid s = true) (h : Step.ready v s) : Sat v s.out := by
  apply Classical.byContradiction
  intro hn
  exact sound (assumeSound hn) ok h.1 h.2

structure Link where
  out : Clause
  hints : List (Nat × Nat)
  last : Nat

def fetch : List Clause → Nat → Clause
  | [], _ => [0,1]
  | c::_, 0 => c
  | _::t, n+1 => fetch t n

def expand (db : List Clause) (l : Link) : Step :=
  ⟨l.out,l.hints.map fun h => (fetch db h.1,h.2),fetch db l.last⟩

def replay (db : List Clause) : List Link → Bool
  | [] => (fetch db 0).isEmpty
  | l::ls => (expand db l).valid && replay (l.out::db) ls

def Models (v : Nat → Bool) (db : List Clause) := ∀ c ∈ db, Sat v c

theorem fetchSat {v db} (h : Models v db) (n : Nat) : Sat v (fetch db n) := by
  induction db generalizing n with
  | nil =>
    cases e : v 0
    · exact ⟨1,by simp [fetch],by simp [Holds,e]⟩
    · exact ⟨0,by simp [fetch],by simp [Holds,e]⟩
  | cons c db ih =>
    cases n with
    | zero => exact h c (by simp)
    | succ n => exact ih (fun c hc => h c (by simp [hc])) n

theorem refute {db ls} (h : replay db ls = true) : ¬ ∃ v, Models v db := by
  rintro ⟨v,hv⟩
  induction ls generalizing db with
  | nil =>
    have e : fetch db 0 = [] := by simpa [replay] using h
    have t := fetchSat hv 0
    simp [e,Sat] at t
  | cons l ls ih =>
    simp only [replay,Bool.and_eq_true] at h
    have ready : (expand db l).ready v := by
      refine ⟨?_,fetchSat hv _⟩
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact fetchSat hv _
    apply ih h.2
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact derived h.1 ready
    · exact hv _ hc

end Corner
