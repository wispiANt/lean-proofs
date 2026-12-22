module

public import EH26.RenderLocal

/-! Terminal choices for a complete play. A single matrix has one
interval row per copy and one last row for the common point. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar RealPlane EH25.Opt

variable {k c : Nat} {A : Nat → Code}

abbrev Symbols := Nat → Offers

def archive (ρ : Env Name) (G : Symbols) : Archive :=
  fun r => atMoves ρ (G r)

def raised (G : Symbols) : Symbols :=
  fun r t x => mapTri Term.up (G r t x)

def row (r : Nat) : XY Term := (.var 0 r 0,.var 0 r 1)

def lastTest (a : Arena k c A) (w : Word) (G : Symbols) (p : XY Term)
    (z : Nat → XY Term) :=
  Form.both (range c fun r => Form.lt (z r).1 (z r).2)
    (.both (range c fun r => localTest a.stop (A r) (a.tree r) (key w r) (G r) p (z r))
      (range c fun s => range s fun r => .lt (z r).2 (z s).1))

def terminal (a : Arena k c A) (w : Word) (G : Symbols) :=
  Form.ex (c+1) 2 (lastTest a w (raised G) (row c) row)

def interval (z : XY Name) (h : ops.lt z.1 z.2) : Interval :=
  ⟨fun n => ⟨z.1.val n,z.2.val n⟩,z.1.property,z.2.property,h⟩

def fallback := interval (const 0,const 1) ((pos_const (1-0)).mpr (by grind))

def rows (c : Nat) (p : Pt) (I : Nat → Interval) : Matrix Name (c+1) 2 :=
  fun r j =>
    let z := if r.val < c then endpoints (I r.val) else name p
    if j.val = 0 then z.1 else z.2

theorem read (ρ : Env Name) (p : Pt) (I : Nat → Interval) (r : Nat) (hr : r ≤ c) :
    atXY (EH26.Sweep.Scalar.extend ops (rows c p I) ρ) (row r) =
      if r < c then endpoints (I r) else name p := by
  simp only [atXY,mapXY,row,Term.eval,EH26.Sweep.Scalar.extend,
    dif_pos (Nat.lt_succ_of_le hr),rows]
  rfl

theorem raised_eq (ρ : Env Name) {n d} (M : Matrix Name n d) (G : Symbols) :
    archive (EH26.Sweep.Scalar.extend ops M ρ) (raised G) = archive ρ G := by
  funext r t x
  simp only [archive,atMoves,raised,atTri,mapTri,mapXY,Term.up_eval]

theorem open_iff (ρ : Env Name) (z : Nat → XY Term) :
    (range c fun r => Form.lt (z r).1 (z r).2).eval ρ ↔
      ∃ I : Nat → Interval, ∀ r < c, atXY ρ (z r) = endpoints (I r) := by
  simp only [range,Form.all_iff,List.mem_range]
  constructor
  · intro h
    refine ⟨fun r => if hr : r < c then interval (atXY ρ (z r)) (h r hr) else fallback,?_⟩
    intro r hr
    simp only [dif_pos hr]
    rfl
  · rintro ⟨I,h⟩ r hr
    change ops.lt (atXY ρ (z r)).1 (atXY ρ (z r)).2
    rw [h r hr]
    exact (I r).openGap

theorem last_iff (ρ : Env Name) (a : Arena k c A) (w : Word) (hw : Spells c A w)
    (G : Symbols) (p : XY Term) (z : Nat → XY Term) :
    (lastTest a w G p z).eval ρ ↔
      ∃ I : Nat → Interval, (∀ r < c, atXY ρ (z r) = endpoints (I r)) ∧
        (∀ r < c, LegalPlay (A r) (a.tree r) (key w r) (archive ρ G r) (pt (atXY ρ p)) (I r)) ∧
        ∀ r s, r < s → s < c → Pos (fun n => ((I s).atN n).lo - ((I r).atN n).hi) := by
  have loc (I : Nat → Interval) (h : ∀ r < c, atXY ρ (z r) = endpoints (I r)) (r) (hr : r < c) :=
    local_iff ρ a.stop (A r) (a.tree r) (key w r) (G r) p (z r) (I r) (h r hr)
      (hw r hr) (fun t ht => ((a.refine r hr).finite t _ (hw r hr) ht).1)
  have pair (I : Nat → Interval) (h : ∀ r < c, atXY ρ (z r) = endpoints (I r))
      (r s) (rs : r < s) (hs : s < c) :
      (Form.lt (z r).2 (z s).1).eval ρ ↔ Pos (fun n => ((I s).atN n).lo - ((I r).atN n).hi) := by
    change ops.lt (atXY ρ (z r)).2 (atXY ρ (z s)).1 ↔ _
    rw [h r (by omega),h s hs]
    rfl
  rw [lastTest,Form.both_iff,open_iff,Form.both_iff]
  simp only [range,Form.all_iff,List.mem_range]
  constructor
  · rintro ⟨⟨I,h⟩,u,v⟩
    exact ⟨I,h,fun r hr => (loc I h r hr).mp (u r hr),
      fun r s rs hs => (pair I h r s rs hs).mp (v s hs r rs)⟩
  · rintro ⟨I,h,u,v⟩
    exact ⟨⟨I,h⟩,fun r hr => (loc I h r hr).mpr (u r hr),
      fun s hs r rs => (pair I h r s rs hs).mpr (v r s rs hs)⟩

theorem terminal_iff (ρ : Env Name) (a : Arena k c A) (w : Word) (hw : Spells c A w)
    (G : Symbols) : (terminal a w G).eval ρ ↔ a.Finish w (archive ρ G) := by
  simp only [terminal,Form.ex_iff,last_iff _ a w hw,raised_eq]
  constructor
  · rintro ⟨M,I,_,m,v⟩
    exact ⟨_,I,m,v⟩
  · rintro ⟨p,I,m,v⟩
    refine ⟨rows c p I,I,fun r hr => ?_,?_,v⟩
    · rw [read ρ p I r (by omega),if_pos hr]
    · rw [read ρ p I c (by omega),if_neg (Nat.lt_irrefl _),pt_name]
      exact m

end EH26.Geo.Words.Game.Render
