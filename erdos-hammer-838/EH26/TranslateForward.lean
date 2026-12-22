module

public import EH26.TranslateState

/-! A chronological policy supplies the next local move. It can use the
full public history, but every surviving word agrees on that history. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

variable {n : Nat} {r : Board u} {c : StateR u} {s : ArchiveR u} {xs : List (Visit u)}


def Aligned (r : Board u) (n : Nat) (xs : List (Visit u)) (c : StateR u) :=
  ∀ x : Visit u, x.1 < n → x ∉ xs →
    ∀ y ≤ (kind x.2.1).last, ∀ z ≤ (kind x.2.1).last,
    c x.1 x.2.1 y = true → c x.1 x.2.1 z = true →
    response (r.label x.1) x.2 y = response (r.label x.1) x.2 z

theorem Aligned.step {x : Visit u} (h : Aligned r n (x::xs) c) (b : Bit u) :
    Aligned r n xs (next r x c b) := by
  intro i hi no y hy z hz p q
  obtain ⟨py,ey⟩ := (next_iff _ _ _ _ (place i) _).mp p
  obtain ⟨pz,ez⟩ := (next_iff _ _ _ _ (place i) _).mp q
  by_cases e : i = x
  · subst i; exact (ey rfl).trans (ez rfl).symm
  · exact h i hi (by simp [no,e]) y hy z hz py pz

theorem Aligned.unique (m : ∀ i, i < n → r.label i ∈ labels u)
    (h : Aligned r n [] c) {w : Leaves u} (p : Matches n c w) (x : Place u) (hx : x.1 < n)
    (y : Nat) (hy : y ≤ (kind x.2).last) (py : c x.1 x.2 y = true) : y = w x := by
  have g := good_of (m _ hx) x.2
  let a := Schedule.arena g.1
  have same (t : Nat) : a.tree 0 t y = a.tree 0 t (w x) := by
    by_cases ht : t < width u
    · exact h (x.1,x.2,⟨t,ht⟩) hx (by simp) _ hy _ (p.1 x hx) py (p.2 x hx)
    · have b : ¬ t < (r.label x.1 x.2).stop := fun k => ht (Nat.lt_of_lt_of_le k g.2.1)
      change (r.label x.1 x.2).q 0 t y = (r.label x.1 x.2).q 0 t (w x)
      simp [Render.Schedule.q,b]
  rcases Nat.lt_trichotomy y (w x) with l|l|l
  · obtain ⟨t,ne⟩ := a.conflict (r:=0) (by decide) l (p.1 x hx)
    exact False.elim (ne (same t))
  · exact l
  · obtain ⟨t,ne⟩ := a.conflict (r:=0) (by decide) l hy
    exact False.elim (ne (same t).symm)

theorem before {x y : Visit u} (h : Linear r.chron n)
    (t : (x::xs).Pairwise (rawRel r.chron)) (hx : x.1 < n) (hy : y.1 < n)
    (lt : rawRel r.chron y x) : y ∉ x::xs := by
  intro p
  rcases List.mem_cons.mp p with eq|m
  · subst y; exact h.irrefl x hx lt
  exact h.irrefl x hx (h.trans _ _ _ hx hy hx ((List.pairwise_cons.mp t).1 y m) lt)

theorem play_of (m : ∀ i, i < n → r.label i ∈ labels u) (h : Linear r.chron n)
    {f : Leaves u → ArchiveR u} (causal : Causal r n f)
    (ok : ∀ w, Fits n w → Finish r n w (f w))
    (t : xs.Pairwise (rawRel r.chron)) (inR : ∀ x ∈ xs, x.1 < n)
    (align : Aligned r n xs c) (ex : ∃ w, Matches n c w)
    (old : ∀ w, Matches n c w → ∀ x : Visit u, x.1 < n → x ∉ xs → f w x.1 x.2 = s x.1 x.2) :
    Play r n xs c s := by
  induction xs generalizing c s with
  | nil =>
    obtain ⟨w,p⟩ := ex
    obtain ⟨a,v,z,g,e⟩ := ok w p.1
    apply close (w:=w) _ (align.unique m p)
    refine ⟨a,v,z,?_,e⟩
    intro x hx
    have eq : s x.1 = f w x.1 := funext fun i => (old w p (x.1,i) hx (by simp)).symm
    rw [eq]
    exact g x hx
  | cons x xs ih =>
    obtain ⟨w,p⟩ := ex
    have hx := inR x List.mem_cons_self
    let z := f w x.1 x.2
    refine ⟨z,fun b hb => ih (s:=write x s z) (List.pairwise_cons.mp t).2
      (fun i hi => inR i (List.mem_cons_of_mem x hi))
      (align.step b) (extend_word m p hx hb) ?_⟩
    intro v q y hy no
    have a := ((match_next hx).mp q).1
    rw [write_read]
    split
    next eq =>
      subst y
      apply causal v w a.1 p.1 x hx
      intro i hi lt
      exact align i hi (before h t hx hi lt) _ (a.1 (place i) hi)
        _ (p.1 (place i) hi) (a.2 (place i) hi) (p.2 (place i) hi)
    next ne => exact old v a y hy (by simp [ne,no])

theorem raw_of (m : ∀ i, i < n → r.label i ∈ labels u) (h : Orders (precedence u) n r)
    (g : StrategyR r n) (l : Listing r.chron n xs) : (spec u).rawWin n r := by
  obtain ⟨f,a,e⟩ := g
  refine ⟨m,h,xs,l,play_of m h.chron a e l.sorted (fun x => (l.all x).mp)
    (fun x hx no => False.elim (no ((l.all x).mpr hx))) ⟨fun _ => 0,fun _ _ => Nat.zero_le _,
      fun _ _ => rfl⟩ (fun _ _ x hx no => False.elim (no ((l.all x).mpr hx)))⟩

end EH26.Geo.Words.Game.Translate
