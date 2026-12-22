module

public import EH26.TranslateForward

/-! Read a public strategy out of a winning local play. Choosing a
continuation by its actual child does not use the current reply to
determine the current offer. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

variable {n : Nat} {r : Board u} {c : StateR u} {s : ArchiveR u} {xs : List (Visit u)}


def Plan (r : Board u) (n : Nat) (xs : List (Visit u)) (c : StateR u) (s : ArchiveR u) :=
  ∃ f : Leaves u → ArchiveR u,
  (∀ w, Matches n c w → Finish r n w (f w)) ∧
  (∀ w, Matches n c w → ∀ x : Visit u, x.1 < n → x ∉ xs → f w x.1 x.2 = s x.1 x.2) ∧
  ∀ w v, Matches n c w → Matches n c v → ∀ x ∈ xs,
    (∀ y : Visit u, y.1 < n → rawRel r.chron y x → reply r w y = reply r v y) →
    f w x.1 x.2 = f v x.1 x.2

theorem plan_of (m : ∀ i, i < n → r.label i ∈ labels u) (h : Linear r.chron n)
    (t : xs.Pairwise (rawRel r.chron)) (inR : ∀ x ∈ xs, x.1 < n)
    (win : Play r n xs c s) : Plan r n xs c s := by
  induction xs generalizing c s with
  | nil =>
    exact ⟨fun _ => s,fun _ => at_end win,fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ e => False.elim (by contradiction)⟩
  | cons x xs ih =>
    obtain ⟨z,ok⟩ := win
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp t
    have hx := inR x List.mem_cons_self
    have branch (b : Bit u) : Plan r n xs (next r x c b) (write x s z) := by
      by_cases e : possible (r.label x.1) x.2 (c x.1) b
      · exact ih ord (fun i hi => inR i (List.mem_cons_of_mem x hi)) (ok b (.inl e))
      · have no (w : Leaves u) (p : Matches n (next r x c b) w) : False := by
          obtain ⟨a,q⟩ := (match_next hx).mp p
          exact e (allowed a hx q)
        exact ⟨fun _ => s,fun _ p => False.elim (no _ p),fun _ p => False.elim (no _ p),
          fun _ _ p => False.elim (no _ p)⟩
    let bit (w : Leaves u) : Bit u := ix _ (Nat.succ_pos _) (reply r w x)
    have follow (w : Leaves u) (p : Matches n c w) : Matches n (next r x c (bit w)) w := by
      apply (match_next hx).mpr
      refine ⟨p,?_⟩
      simp only [bit,ix,dif_pos (Nat.lt_succ_of_le (reply_bound m p.1 hx))]
    let f := fun w => (branch (bit w)).choose w
    have here (w : Leaves u) (p : Matches n c w) : f w x.1 x.2 = z := by
      have no : x ∉ xs := fun e => h.irrefl x hx (lt x e)
      exact ((branch (bit w)).choose_spec.2.1 w (follow w p) x hx no).trans
        (by rw [write_read,if_pos rfl])
    refine ⟨f,fun w p => (branch (bit w)).choose_spec.1 w (follow w p),?_,?_⟩
    · intro w p y hy no
      obtain ⟨ne,ny⟩ := not_or.mp (mt List.mem_cons.mpr no)
      exact ((branch (bit w)).choose_spec.2.1 w (follow w p) y hy ny).trans
        (by rw [write_read,if_neg ne])
    · intro w v p q y hy hist
      rcases List.mem_cons.mp hy with e|e
      · rw [e,here w p,here v q]
      · have eq : bit w = bit v := by unfold bit; rw [hist _ hx (lt _ e)]
        have a := follow w p
        unfold f
        rw [eq] at a ⊢
        exact (branch (bit v)).choose_spec.2.2 w v a (follow v q) y e hist

theorem strategy_of (win : (spec u).rawWin n r) : StrategyR r n := by
  obtain ⟨m,h,xs,l,w⟩ := win
  obtain ⟨f,a,_,b⟩ := plan_of (r:=r) m h.chron l.sorted (fun i => (l.all i).mp) w
  exact ⟨f,fun y z p q i hi => b y z ⟨p,fun _ _ => rfl⟩ ⟨q,fun _ _ => rfl⟩
    _ ((l.all i).mpr hi),fun y p => a y ⟨p,fun _ _ => rfl⟩⟩

end EH26.Geo.Words.Game.Translate
