module

public import BM.Readout
public import BM.ScaleParts
public import BM.ScaleSound
public import BM.CompileSelect
public import BM.CompileSearch

@[expose] public section

/-! Necessity and sufficiency of the bounded scale search for integer
linear tests of arbitrary mixed arity. -/
namespace BM.Scale
open Std Lean.Grind EH26.Frame EH26.Frame.Linear EH26.Trajectory BM.Compile
open scoped Classical
variable {G M : Type} [IntModule G] [LT G] [LE G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G] [IntModule M] [LT M] [LE M]
  [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M] {d k : Nat}
  {s : Sample G} {ts : List Test}

theorem from_sample (div : Divisible M) (nz : Nonzero M) (e : Divisible G)
    (h : Homogeneous s d k ts) :
    ∃ c ≤ ts.length, ∃ r ≤ (ts.flatMap Test.each).length, Certificate M c r d k ts := by
  obtain ⟨l,u,left,right,_⟩ := (Deterministic.dense 0).2 ⟨[]⟩ ()
  have lu := Preorder.lt_trans left right
  obtain ⟨r,rr,ps,goodR,sepR,fullR⟩ :=
    Compile.select (ts.flatMap Test.each) (fun b => delta s b l u)
  have ne (b : Fin r) : dot (ps b) (s.x l) ≠ dot (ps b) (s.x u) := by
    intro eq
    apply (goodR b).2
    unfold delta magnitude
    split <;> grind
  let H := h.chart ps lu ne sepR
  obtain ⟨c,cc,cs,goodC,sepC,fullC⟩ :=
    Compile.select ts (fun a => magnitude (fixed s H.l H.r a))
  obtain ⟨table,valid,accurate⟩ := from_symbols (h.symbols H cs sepC)
  have pos (a : Fin c) : 0 < magnitude (fixed s H.l H.r (cs a)) := by
    have non := (goodC a).2
    unfold magnitude at non ⊢
    split <;> grind
  obtain ⟨D,sized,key⟩ := readout div nz e h H cs pos
  refine ⟨c,cc,r,rr,table,D,valid,sized,?_⟩
  intro t ht
  obtain ⟨f,ins,inc⟩ := Symbols.embed H t.each.length
  exact detects table valid D t (piece s H.l H.r t f)
    (sizeAt H (fun a => magnitude (fixed s H.l H.r (cs a))) f)
    (piece_ok h ht H.l H.r f inc)
    (size_pos H cs (fun a => (goodC a).2) ins)
    (accurate f t.each.length ins inc)
    (piece_cover h ht H cs fullC fullR ins)
    (key t ht f ins)

theorem necessary (div : Divisible G) (nz : Nonzero G)
    (h : ∀ n, Feasible G d k ts n) :
    ∃ c ≤ ts.length, ∃ r ≤ (ts.flatMap Test.each).length, Certificate G c r d k ts := by
  obtain ⟨U,fine⟩ := Ultra.fine Request
  obtain ⟨s,hs⟩ := homogeneous h U fine
  exact from_sample div nz (Extension.divisible div) hs

theorem all_lengths {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] {v : Valuation F G}
    (h : EH26.Valued.Laws v) (d k : Nat) (ts : List Test) :
    Compile.search d k ts = true ↔ ∀ n, Feasible G d k ts n := by
  rw [Compile.search_iff h]
  refine ⟨?_,necessary h.div h.nz⟩
  rintro ⟨_,_,_,_,cert⟩
  exact sound h.div h.nz cert

/-- The linear decision is independent of any surrounding valued field.
Extract directions in the target group, even if the sample lived elsewhere. -/
theorem change_group (div : Divisible M) (nz : Nonzero M) (e : Divisible G)
    (h : ∀ n, Feasible G d k ts n) : ∀ n, Feasible M d k ts n := by
  obtain ⟨U,fine⟩ := Ultra.fine Request
  obtain ⟨s,hs⟩ := homogeneous h U fine
  obtain ⟨_,_,_,_,cert⟩ := from_sample div nz (Extension.divisible e) hs
  exact sound div nz cert

theorem decide_linear (div : Divisible G) (nz : Nonzero G) (d k : Nat) (ts : List Test) :
    Compile.search d k ts = true ↔ ∀ n, Feasible G d k ts n := by
  obtain ⟨_,v,_⟩ := Deterministic.valued_criterion
  rw [all_lengths v]
  exact ⟨change_group div nz v.div,change_group v.div v.nz div⟩

end BM.Scale
