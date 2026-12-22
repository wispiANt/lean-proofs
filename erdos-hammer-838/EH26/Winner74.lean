module

public import EH26.Table64

/-! The reader generates the coefficient codes, so the
winner has to be found for given codes. A number below the count of live
keys selects it, or zero when every coefficient vanishes. -/

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
namespace EH26.Frame.Winner74
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert50 Linear Sweep51 Option50 Lead52 Dominance53 Coeff55

section
variable {n : Nat} {d : Fin n → Nat} (a : Data d)

def live := a.keys.filter fun j => decide (a.label j ≠ .zero)

theorem choose_nil (i : Nat) (h : live a = []) :
    ∃ all, Table64.choose a i = .vanish all := by
  have all : ∀ j, a.label j = .zero := fun j => Classical.byContradiction fun nz =>
    List.filter_eq_nil_iff.mp h j (a.full j) (decide_eq_true nz)
  refine ⟨all,?_⟩
  unfold Table64.choose
  split
  · rfl
  · rename_i e
    exact absurd (e.symm.trans h) (List.cons_ne_nil _ _)

theorem choose_get (i : Nat) {k : Key d} (h : (live a)[i]? = some k) :
    ∃ nz, Table64.choose a i = .lead k nz := by
  have nz : a.label k ≠ .zero :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_getElem? h)).2
  refine ⟨nz,?_⟩
  unfold Table64.choose
  split
  · rename_i e
    unfold live at h
    rw [e] at h
    simp at h
  · rename_i j ks e
    unfold live at h
    rw [e] at h
    have q : ((j::ks)[i]?).getD j = k := by rw [h]; rfl
    dsimp only
    subst q
    rfl
end

variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

/-- Each colour block is nonempty since the monomial one is reconstructed. -/
theorem dim_pos (D : Ready P) (b : B) : 0 < P.layout.dim b := by
  obtain ⟨xs,inc,eq⟩ := Index.word (Profile50.painted D) [b]
  obtain ⟨k⟩ := seed D [b].get (pick [b] ⟨xs,inc,eq⟩)
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (k ⟨0,Nat.zero_lt_one⟩).isLt

theorem slot_pos (D : Ready P) : 0 < P.m := by
  obtain ⟨j,_⟩ := Place49.unit s l deg
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (P.layout.D l.dummy ⟨0,dim_pos D _⟩ j).isLt

/-- `Model56.leading` for a prescribed valid family of codes. -/
theorem leading (D : Ready P) {n : Nat} (b : Fin n → B)
    (typed : ∀ x, Typed (.play s l) (v x)) (t : Term)
    {p : Key (fun r => P.layout.dim (b r)) → Code P} (valid : Model56.Valid P b t p)
    (start : Key fun r => P.layout.dim (b r)) (x : Pick D b) :
    let test := obs (tapes D b) t
    let c := Option50.poly D ∘ p
    let rs := List.finRange n
    let keys := enumerate rs start
    (∀ y, test y = evaluation (U D b y) rs keys c) ∧
      (((∀ k, c k = 0) ∧ ∀ y, test y = 0) ∨
        ∃ k, Winner (Natural.value P.N.F) (U D b) rs keys c k ∧
          ∀ y, test y ≠ 0 ∧ sign (test y) = sign (c k) ∧
            val (test y) = cost (valuationCols (Natural.value P.N.F) (U D b y))
              k (val (c k)) rs) := by
  let E (e : Coeff50.Entry P.layout) := e.get D.blocks.plan.ref P.N.r D.a
  obtain ⟨T,lin,coeff,actual⟩ := valid P.N.F
  have eq (y : Pick D b) : T (assemble (C D b) (U D b y)) = obs (tapes D b) t y := by
    have cols : assemble (C D b) (U D b y) = Model56.rawCol P (tapes D b y) := by
      rw [assembled]
      funext r i
      unfold Model56.rawCol tapes Place49.row
      rw [(raw P typed _).2]
      rfl
    rw [cols]
    exact actual _ (fun _ => (raw P typed _).1)
  have e : Option50.poly D ∘ p = coefficient T (C D b) := coeff E
  let rs := List.finRange n
  have all : ∀ r, r ∈ rs := by simp [rs,List.finRange]
  have graph (k) : Graph (scene D b) (fun _ => coefficient T (C D b) k) := by
    rw [← congrFun e k]
    exact coeff_graph D b _
  have result := Natural.pattern lin (C D b) (U D b) (fun y r => (column D b y r).2)
    rs rows_distinct all start (varies D b x) ((uniform D b).frame (coord_graph D b) graph rs) x
  dsimp only
  rw [e]
  refine ⟨fun y => (eq y).symm.trans (lin.expansion _ _ rs rows_distinct all start),?_⟩
  simp only [eq] at result
  rcases result with h|⟨k,win,h⟩
  · exact .inl h
  refine .inr ⟨k,win,fun y => ⟨(h y).1,?_,(h y).2.2⟩⟩
  have ne := (h y).1
  have nz := win.2.1
  have pos := (h y).2.1
  unfold sign
  grind

variable {D : Ready P} (w : Sweep50.Witnesses D) (cs : List B)
  (ps : Polys P) (a : Entries (Group (w.U.Power P.N.F))) (m : Nat)

theorem expand (typed : ∀ i, Typed (.play s l) (v i)) (t : Term)
    {p : Roles P cs → Code P} (valid : Model56.Valid P cs.get t p) (start : Roles P cs) :
    ∀ y, obs (tapes D cs.get) t y = evaluation (U D cs.get y) (List.finRange cs.length)
      (enumerate (List.finRange cs.length) start) (Option50.poly D ∘ p) := by
  obtain ⟨xs,inc,eq⟩ := Index.word (Profile50.painted D) cs
  exact (leading D cs.get typed t valid start (pick cs ⟨xs,inc,eq⟩)).1

/-- The index stored in `Answer.proposals`. It does not depend on the
old entries, and the selected row passes on every word of this colour. -/
theorem realize (typed : ∀ i, Typed (.play s l) (v i)) (t : Term)
    {p : Roles P cs → Code P} (valid : Model56.Valid P cs.get t p) (start : Roles P cs)
    (idx : Roles P cs → Nat) (cover : ∀ j, ps[idx j]? = some (p j))
    (size : ∀ i, (a.site i).length = m) :
    let b := chart w cs ps a m p start idx
    ∃ i, i < max 1 (live b).length ∧ ∀ x : Selection D cs,
      (∀ ts, accept b (List.finRange cs.length) (width w ps a) (Table64.choose b i)
        (selectedAt w cs ps a x ts).report) ∧
      Lead52.decode w cs ps a x (entry b (List.finRange cs.length) (width w ps a)
        (Table64.choose b i)) = mark w cs t x := by
  intro b
  obtain ⟨xs₀,inc₀,eq₀⟩ := Index.word (Profile50.painted D) cs
  obtain ⟨expd,result⟩ := leading D cs.get typed t valid start (pick cs ⟨xs₀,inc₀,eq₀⟩)
  let rs := List.finRange cs.length
  have link := reads w cs ps a m size p start idx cover
  have pick_ok : ∃ i, i < max 1 (live b).length ∧ ∀ x : Selection D cs, ∀ ts,
      accept b rs (width w ps a) (Table64.choose b i) (selectedAt w cs ps a x ts).report := by
    rcases result with ⟨zero,_⟩|⟨k,win,_⟩
    · have emp : live b = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j _
        have : b.label j = .zero := (sign_zero _).mpr (zero j)
        simp [this]
      obtain ⟨all,eq⟩ := choose_nil b 0 emp
      refine ⟨0,by omega,fun x ts r hr => ?_⟩
      rw [eq] at hr
      simp [races] at hr
    · have nz : b.label k ≠ .zero := mt (sign_zero _).mp win.2.1
      obtain ⟨i,hi,at_i⟩ := List.mem_iff_getElem.mp
        (List.mem_filter.mpr ⟨b.full k,decide_eq_true nz⟩ : k ∈ live b)
      obtain ⟨nz',eq⟩ := choose_get b i (List.getElem?_eq_some_iff.mpr ⟨hi,at_i⟩)
      refine ⟨i,Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _),fun x ts => ?_⟩
      rw [eq]
      refine (race_iff rs (link x ts) k nz').mpr ?_
      exact fun j ne live => win.2.2 (pick cs x) j (b.full j) ne live
  obtain ⟨i,lt,h⟩ := pick_ok
  refine ⟨i,lt,fun x => ⟨h x,?_⟩⟩
  have eq := sound rs (link x []) (fun r => (column D cs.get (pick cs x) r).2)
    (Table64.choose b i) (h x []) (Natural.divisible w.ivK)
  have eval : obs (tapes D cs.get) t (pick cs x) =
        t.eval (ops P.N.F) (Trajectory.read (x.val.map (active D))) := by
    unfold obs
    rw [tape_eq]
  rw [mark,← eval,expd]
  simp only [selectedAt,Cert50.selected,List.flatMap_map] at eq
  exact eq

end EH26.Frame.Winner74
