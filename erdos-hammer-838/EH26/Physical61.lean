module

public import EH26.Round60

/-! Physical58 trace transfer generalized to forward certificates. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Physical61
open Std Lean.Grind Trajectory Linear Cert50 Syntax60 Round60
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open EH25.SweepOnline Erdos838.Sweep Terminal57 Rank54
variable {A B I M : Type} (C : Cert A B) (U : Ultra I) (p : Input C U M)
local notation "K" => Scalar U
local notation "V" => valuation U
local notation "tp" => tapes C U M p
local notation "reportOf" => fun f : Nat → B =>
  Slate.report (Value55.template (f ∘ p.rank) p.xs (p.entries f) (p.marks f))
private theorem rigid {n : Nat} (q : Nat → Nat) (bound : ∀ i, i < n → q i < n)
    (inc : ∀ i, i < n → ∀ j, j < i → q j < q i) (i : Nat) (hi : i < n) : q i = i := by
  have span (j d : Nat) (hj : j + d < n) : q j + d ≤ q (j+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have := ih (by omega)
      have := inc (j+d+1) hj (j+d) (by omega)
      change q j + d.succ ≤ q (j+d+1); omega
  have lo := span 0 i (by omega)
  simp only [Nat.zero_add] at lo
  have up := span i (n-1-i) (by omega)
  have := bound (i+(n-1-i)) (by omega)
  omega

variable (ix : Index → Nat)
local notation "positions" => orient C.l.back (p.xs.map ix)

theorem position (i : Nat) (hi : i < p.xs.length) :
    (positions)[i]? = some (ix (p.loc i)) := by
  have bnd (j) (hj : j < p.xs.length) : p.rankPos j < p.xs.length := (p.get j hj).choose
  obtain ⟨k,e⟩ := p.get i hi
  rw [← e,List.get_eq_getElem]
  have ord := p.order
  cases h : C.l.back with
  | false =>
    simp [before,h] at ord
    have eq := rigid p.rankPos bnd ord i hi
    simp [orient,eq,hi]
  | true =>
    simp [before,h] at ord
    have eq := rigid (n:=p.xs.length) (fun j => p.xs.length - 1 - p.rankPos j)
      (by intro j hj; omega) (by
        intro j hj t ht
        have := ord j hj t ht
        have := bnd j hj
        have := bnd t (by omega)
        omega) i hi
    have rev : p.xs.length - 1 - i = p.rankPos i := by omega
    rw [orient,if_pos rfl,List.getElem?_eq_getElem (by simpa using hi),List.getElem_reverse]
    simp [rev]

private theorem lookup {F : Type} [Lean.Grind.Field F] {l : Round A B}
    (ts : l.Trace F) (t : EH25.SweepPhysical.Visit Nat (Fin l.width → F) B)
    (mem : t ∈ ts) (uniq : ∀ u ∈ ts, u.pos = t.pos → u = t) :
    l.records ts t.pos = t.reply ∧ l.moves ts t.pos = t.move := by
  induction ts with
  | nil => simp at mem
  | cons u ts ih =>
    by_cases h : t.pos = u.pos
    · have e := uniq u List.mem_cons_self h.symm
      subst u
      simp [Round.records,Round.moves]
    · have ne : t ≠ u := fun e => h (by rw [e])
      simpa only [Round.records,Round.moves,if_neg h] using
        ih ((List.mem_cons.mp mem).resolve_left ne) (fun v hv => uniq v (.tail _ hv))

variable (r : Nat → A) (v0 : Nat → Tape (Scalar U))
theorem match_trace (inj : ∀ x ∈ p.xs, ∀ y ∈ p.xs, ix x = ix y → x = y)
    (tape : ∀ x ∈ p.xs, Trajectory.tail (p.tape x) = v0 (ix x))
    (h : C.l.Stack K) (len : h.length = p.xs.length)
    (f : Nat → B) (z : Index → Fin C.l.width → K)
    (hit : ∀ x ∈ p.xs, ∃ u ∈ h, u.i = p.rank x ∧ u.z = z x ∧ u.b = f (p.rank x)) :
    let ts := C.l.placed (positions) h
    ∀ x ∈ p.xs, C.l.records ts (ix x) = f (p.rank x) ∧
      C.l.update v0 ts (ix x) = played (tp) p.rank z x := by
  let ts := C.l.placed (positions) h
  let want : Index → EH25.SweepPhysical.Visit Nat (Fin C.l.width → K) B :=
    fun x => ⟨ix x,z x,f (p.rank x)⟩
  have sub : p.xs.map want ⊆ ts := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨t,ht,ei,ez,eb⟩ := hit x hx
    obtain ⟨lt,loc⟩ := coverage C U p x hx
    refine List.mem_map.mpr ⟨t,List.mem_reverse.mpr ht,?_⟩
    simp [ei,ez,eb,position C U p ix _ lt,loc,want]
  have nd : (p.xs.map want).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact p.nd.imp_of_mem fun {x y} hx hy ne e =>
      ne (inj x hx y hy (congrArg EH25.SweepPhysical.Visit.pos e))
  intro _ x hx
  have unique : ∀ u ∈ ts, u.pos = (want x).pos → u = want x := by
    intro u hu he
    have mem : u ∈ p.xs.map want := by
      apply Classical.byContradiction; intro bad
      have absurd := Geo.cover (List.nodup_cons.mpr ⟨bad,nd⟩) (List.cons_subset.mpr ⟨hu,sub⟩)
      simp [ts,Round.placed,len] at absurd
      omega
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    rw [inj y hy x hx he]
  obtain ⟨ans,mov⟩ := lookup (l:=C.l) ts (want x) (sub (List.mem_map_of_mem hx)) unique
  change C.l.moves ts (ix x) = z x at mov
  refine ⟨ans,?_⟩
  change C.l.update v0 ts (ix x) = _
  rw [Round.update,mov,played,tapes,(coverage C U p x hx).2,tape x hx]
  rfl

variable [DecidableEq B] [IntModule M] [LT M]
def Recovered (h : List (Visit (Fin C.l.width → K) B)) (f : Nat → B) :=
  ∃ (g : Entries (Gamma U)) (z : Index → Fin C.l.width → K),
    (Value55.selected V C.tests (f ∘ p.rank) p.tape g p.xs).report = (reportOf) f ∧
    (∀ x ∈ p.xs, ∃ v ∈ h, v.i = p.rank x ∧ v.z = z x ∧ v.b = f (p.rank x)) ∧
    let new := Value55.selected V C.tests (f ∘ p.rank) p.tape g
    let prev := Value55.selected V C.priorTests (f ∘ p.rank) (played (tp) p.rank z)
      (Terminal57.retained g C.recipe.oldCommon C.recipe.oldLocal)
    (∀ x ∈ p.xs, Typed (.play C.s C.l) (played (tp) p.rank z x)) ∧
    (∀ us, us.Sublist p.xs → C.recipe.back (Linear.divisible U) (new us) = prev us)
theorem predecessor
    (inj : ∀ x ∈ p.xs, ∀ y ∈ p.xs, ix x = ix y → x = y)
    (old : ∀ i, i < p.xs.length → p.old i = r (ix (p.loc i)))
    (tape : ∀ x ∈ p.xs, Trajectory.tail (p.tape x) = v0 (ix x))
    (win : Erdos838.Sweep.Wins (fun i b => C.l.prior b = p.old i)
        (fun h => ∃ word, h.length = p.xs.length ∧
          (∀ i, i < p.xs.length → C.l.prior (word i) = p.old i) ∧
          Recovered C U p h word) p.xs.length []) :
    C.l.predecessor (p.xs.map ix) (goal C U M p ix) r v0 := by
  refine C.l.of_visits r _ v0 _ _ _ ?_ ?_ (by rw [List.length_map]; exact win)
  · intro i j hj b hb
    have lt : i < p.xs.length := by
      have := (List.getElem?_eq_some_iff.mp hj).choose
      cases e : C.l.back <;> simp [orient,e] at this <;> exact this
    rw [position C U p ix i lt] at hj
    cases hj
    exact hb.trans (old i lt).symm
  · rintro h _ ⟨f,len,allowed,g,z,rep,hit,typed,back⟩
    let ts := C.l.placed (positions) h
    have eq := match_trace C U p ix v0 inj tape h len f z hit
    refine ⟨f,g,allowed,rep,fun x hx => (eq x hx).1,?_,?_,?_⟩
    · intro x hx
      rw [(eq x hx).2]
      exact typed x hx
    · intro us hu
      rw [back us hu]
      exact (Physical58.selected_eq U C.priorTests _ _ _ _ _ us (fun x hx => eq x (hu.subset hx))).symm
    · intro us vs hu hv rule ok
      rw [Rules.holds,back us hu,back vs hv] at ok
      rw [Physical58.selected_eq U C.priorTests (C.l.records ts ∘ ix) _ (C.l.update v0 ts ∘ ix) _ _ us (fun x hx => eq x (hu.subset hx)),
          Physical58.selected_eq U C.priorTests (C.l.records ts ∘ ix) _ (C.l.update v0 ts ∘ ix) _ _ vs (fun x hx => eq x (hv.subset hx))]
      exact ok

end EH26.Frame.Physical61
