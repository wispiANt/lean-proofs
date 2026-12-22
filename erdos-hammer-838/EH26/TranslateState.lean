module

public import EH26.TranslateGeometry

/-! Characterize terminal positions and transitions by words of leaves. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

variable {n : Nat} {r : Board u}

abbrev Leaves (u : Family) := Place u → Nat
abbrev ArchiveR (u : Family) := Nat → Saved u R
abbrev StateR (u : Family) := Nat → Record u

def Fits (n : Nat) (w : Leaves u) := ∀ x, x.1 < n → w x ≤ (kind x.2).last
def Matches (n : Nat) (c : StateR u) (w : Leaves u) :=
  Fits n w ∧ ∀ x, x.1 < n → c x.1 x.2 (w x) = true

def place (x : Visit u) : Place u := (x.1,x.2.1)
def reply (r : Board u) (w : Leaves u) (x : Visit u) :=
  response (r.label x.1) x.2 (w (place x))

def Causal (r : Board u) (n : Nat) (f : Leaves u → ArchiveR u) :=
  ∀ w v, Fits n w → Fits n v → ∀ x : Visit u, x.1 < n →
    (∀ y : Visit u, y.1 < n → rawRel r.chron y x → reply r w y = reply r v y) →
    f w x.1 x.2 = f v x.1 x.2

def Finish (r : Board u) (n : Nat) (w : Leaves u) (s : ArchiveR u) :=
  ∃ p : Point2 R, ∃ v : Nat → Bands u R,
    (∀ x : Place u, x.1 < n → v x.1 x.2 0 < v x.1 x.2 1) ∧
    (∀ x : Place u, x.1 < n →
      accepts x.2 (r.label x.1 x.2) (w x) (s x.1) p (v x.1)) ∧
    ∀ x y : Place u, x.1 < n → y.1 < n → rawRel r.sl x y → v x.1 x.2 1 < v y.1 y.2 0

def StrategyR (r : Board u) (n : Nat) :=
  ∃ f : Leaves u → ArchiveR u, Causal r n f ∧ ∀ w, Fits n w → Finish r n w (f w)

def Play (r : Board u) (n : Nat) (xs : List (Visit u)) :=
  ((localGame u).many r).play xs ((spec u).tests.goal n r)

def next (r : Board u) (x : Visit u) (c : StateR u) (b : Bit u) :=
  ((localGame u).many r).update x c b

def write (x : Visit u) (s : ArchiveR u) (z : Move u R) :=
  put s x.1 (store x.2 (s x.1) z)

variable {x : Visit u} {c : StateR u} {b : Bit u} {s : ArchiveR u} {w : Leaves u}

theorem write_read (x y : Visit u) (s : ArchiveR u) (z : Move u R) :
    write x s z y.1 y.2 = if y = x then z else s y.1 y.2 := by
  rcases x with ⟨i,a⟩; rcases y with ⟨j,d⟩
  by_cases h : j = i <;> simp [write,put,store,h]

theorem next_iff (r : Board u) (x : Visit u) (c : StateR u) (b : Bit u) (d : Place u)
    (y : Nat) : next r x c b d.1 d.2 y = true ↔
      c d.1 d.2 y = true ∧ (d = place x → response (r.label x.1) x.2 y = b.val) := by
  rcases d with ⟨i,d⟩
  by_cases h : i = x.1 <;> simp [next,Local.many,put,localGame,update,place,h] <;> grind

theorem match_next (hx : x.1 < n) : Matches n (next r x c b) w ↔
    Matches n c w ∧ reply r w x = b.val := by
  constructor
  · rintro ⟨hw,m⟩
    exact ⟨⟨hw,fun d hd => ((next_iff _ _ _ _ d _).mp (m d hd)).1⟩,
      ((next_iff _ _ _ _ (place x) _).mp (m _ hx)).2 rfl⟩
  · rintro ⟨⟨hw,m⟩,e⟩
    exact ⟨hw,fun d hd => (next_iff _ _ _ _ d _).mpr ⟨m d hd,by rintro rfl; exact e⟩⟩

theorem at_end (h : Play r n [] c s) (m : Matches n c w) : Finish r n w s := by
  obtain ⟨p,v,a,e⟩ := h
  refine ⟨p,v,fun x hx => (a x.1 hx).1 x.2,
    fun x hx => (a x.1 hx).2.1 x.2 _ (m.1 x hx) (m.2 x hx),?_⟩
  rintro ⟨i,d⟩ ⟨j,b⟩ hi hj lt
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact (e i j l hj).1 d b lt
  · subst j; exact (a i hi).2.2 d b lt
  · exact (e j i l hi).2 d b lt

theorem close (h : Finish r n w s)
    (only : ∀ x : Place u, x.1 < n → ∀ y ≤ (kind x.2).last, c x.1 x.2 y = true → y = w x) :
    Play r n [] c s := by
  obtain ⟨p,v,h,g,e⟩ := h
  refine ⟨p,v,fun i hi => ⟨fun d => h (i,d) hi,?_,
    fun d b => e (i,d) (i,b) hi hi⟩,
    fun i j ij hj => ⟨fun d b => e (i,d) (j,b) (Nat.lt_trans ij hj) hj,
      fun b d => e (j,b) (i,d) hj (Nat.lt_trans ij hj)⟩⟩
  intro d y hy p
  rw [only (i,d) hi y hy p]
  exact g (i,d) hi

theorem reply_bound (m : ∀ i, i < n → r.label i ∈ labels u) (h : Fits n w)
    (hx : x.1 < n) : reply r w x ≤ width u :=
  bound_of (good_of (m _ hx) x.2.1) (h (place x) hx) _

theorem allowed (m : Matches n c w) (hx : x.1 < n) (e : reply r w x = b.val) :
    possible (r.label x.1) x.2 (c x.1) b := ⟨_,m.1 (place x) hx,m.2 (place x) hx,e⟩

theorem extend_word (m : ∀ i, i < n → r.label i ∈ labels u) (h : Matches n c w)
    (hx : x.1 < n) (l : legal (r.label x.1) x.2 (c x.1) b) :
    ∃ v, Matches n (next r x c b) v := by
  let j : Bit u := ⟨reply r w x,Nat.lt_succ_of_le (reply_bound m h.1 hx)⟩
  obtain ⟨y,hy,p,e⟩ := l.resolve_right (fun z =>
    z ⟨j,Sweep.Pivot.fin_mem j,allowed h hx rfl⟩)
  refine ⟨fun d => if d = place x then y else w d,(match_next hx).mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · intro d hd; dsimp only; split
    · next eq => subst d; exact hy
    · exact h.1 d hd
  · intro d hd; dsimp only; split
    · next eq => subst d; exact p
    · exact h.2 d hd
  · simpa only [reply,if_true] using e
end EH26.Geo.Words.Game.Translate
