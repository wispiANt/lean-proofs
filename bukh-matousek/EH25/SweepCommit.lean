module

public import EH25.SweepPhysical

@[expose] public section

/-! From a simulated block trace to one complete physical traversal. -/
namespace EH25.SweepPhysical
open SweepOnline
variable {P H Z A B Y C : Type} {d : Nat}

structure Input (Y P A : Type) where
  point : Y → P
  label : Y → A
  fallback : Y

namespace Input
variable (i : Input Y P A)

noncomputable def slot (xs : List Y) (a : A) : Y := by
  classical
  exact if h : ∃ y ∈ xs, i.label y = a then h.choose else i.fallback

theorem slot_spec (xs : List Y) (a : A) (h : ∃ y ∈ xs, i.label y = a) :
    i.slot xs a ∈ xs ∧ i.label (i.slot xs a) = a := by
  unfold slot
  rw [dite_eq_left h]
  exact h.choose_spec

structure Ready (record : P → A) (ps : List P) (bs : List (List Y)) : Prop where
  complete : Complete i.label bs
  positions : ∀ ys, Picks ys bs → (ys.map i.point).Sublist ps
  records : ∀ b ∈ bs, ∀ y ∈ b, i.label y = record (i.point y)

end Input

abbrev Key (Y P H : Type) := Cursor P H × List Y
abbrev Log (Y P H B : Type) := Turn (Cursor P H) (List Y) B
abbrev Marks (Y P H B C : Type) (d : Nat) := Entry (Cursor P H) (List Y) C B d
abbrev Report (Y P H C : Type) := Key Y P H → List (Key Y P H) → List (List Y) → C

namespace Field
variable [DecidableEq P] (q : Field P H Z A B) (i : Input Y P A)

noncomputable def turn (x : Key Y P H) (b : B) : Visit P Z B :=
  let p := i.point (i.slot x.2 (q.prior b))
  ⟨p,q.forecast x.1 p,b⟩

noncomputable def sim (f : Report Y P H C) : Step (Cursor P H) (List Y) B C where
  advance s xs
    | none => s
    | some b => q.commit s (i.point (i.slot xs (q.prior b))) b
  signs := f

noncomputable def visible (ts : List (Log Y P H B)) :=
  ts.filterMap (fun t => t.2.map (q.turn i t.1))

theorem targets {ps : List P} {bs : List (List Y)} {ts : List (Log Y P H B)}
    (ready : i.Ready q.record ps bs) (order : ts.map (fun t => t.1.2) = bs) :
    ((q.visible i ts).map Visit.pos).Sublist ps ∧
      ∀ v ∈ q.visible i ts, q.prior v.reply = q.record v.pos := by
  let ys := ts.filterMap (fun t => t.2.map (fun b => i.slot t.1.2 (q.prior b)))
  have pick : Picks ys bs := by
    suffices h : ∀ us : List (Log Y P H B), Complete i.label (us.map (fun t => t.1.2)) →
        Picks (us.filterMap (fun t => t.2.map (fun b => i.slot t.1.2 (q.prior b))))
          (us.map (fun t => t.1.2)) by
      rw [← order]
      exact h ts (by rw [order]; exact ready.complete)
    intro us
    induction us with
    | nil => exact fun _ => .nil
    | cons t us ih =>
      intro all
      obtain ⟨⟨s,x⟩,_|b⟩ := t
      · exact .skip _ (ih (fun y hy => all _ (List.mem_cons_of_mem _ hy)))
      · exact .keep (i.slot_spec _ _ (all x (by simp) (q.prior b))).1
          (ih (fun y hy => all _ (List.mem_cons_of_mem _ hy)))
  constructor
  · have eq : (q.visible i ts).map Visit.pos = ys.map i.point := by
      unfold visible ys
      rw [List.map_filterMap,List.map_filterMap]
      apply congrArg (fun f => List.filterMap f ts)
      funext t
      cases t with
      | mk x b => cases b <;> rfl
    rw [eq]
    exact ready.positions ys pick
  · intro v hv
    obtain ⟨t,ht,eq⟩ := List.mem_filterMap.mp hv
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp eq
    have m : t.1.2 ∈ bs := order ▸ List.mem_map.mpr ⟨t,ht,rfl⟩
    obtain ⟨inside,label⟩ := i.slot_spec _ _ (ready.complete _ m (q.prior b))
    exact label.symm.trans (ready.records _ m _ inside)

theorem assemble {f : Report Y P H C} {ps : List P} {bs : List (List Y)}
    {ts : List (Log Y P H B)} {h : H}
    (play : (q.sim i f).Played (ps,h) bs ts)
    (sub : ((q.visible i ts).map Visit.pos).Sublist ps)
    (legal : ∀ v ∈ q.visible i ts, q.prior v.reply = q.record v.pos) :
    ∃ vs, q.Played h ps vs ∧ (q.visible i ts).Sublist vs := by
  induction ts generalizing bs ps h with
  | nil =>
    obtain ⟨vs,hv⟩ := q.fill h ps
    exact ⟨vs,hv,List.nil_sublist _⟩
  | cons t ts ih =>
    cases bs with
    | nil => simp [Step.Played] at play
    | cons x bs =>
      obtain ⟨⟨u,y⟩,ans⟩ := t
      obtain ⟨eq,rfl,rest⟩ := play
      subst u
      cases ans with
      | none => exact ih rest sub legal
      | some b =>
        let v := q.turn i ((ps,h),x) b
        change (v.pos::(q.visible i ts).map Visit.pos).Sublist ps at sub
        change ∀ z ∈ v::q.visible i ts, _ at legal
        obtain ⟨tail,front⟩ := q.insert h ps v.pos b _ sub (legal v (by simp))
        obtain ⟨ws,run,seen⟩ := ih rest tail
          (fun z hz => legal z (List.mem_cons_of_mem _ hz))
        obtain ⟨vs,hv,showing⟩ := front ws run
        exact ⟨vs,hv,(seen.cons_cons v).trans showing⟩

theorem physical {f : Report Y P H C} {ps : List P} {bs : List (List Y)}
    {ts : List (Log Y P H B)} {h : H}
    (ready : i.Ready q.record ps bs) (play : (q.sim i f).Played (ps,h) bs ts) :
    ∃ vs, q.Played h ps vs ∧ (q.visible i ts).Sublist vs := by
  obtain ⟨sub,legal⟩ := q.targets i ready (Step.blocks play)
  exact q.assemble i play sub legal

end Field
end EH25.SweepPhysical
