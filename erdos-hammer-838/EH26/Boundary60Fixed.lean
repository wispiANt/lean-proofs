module

public import EH26.Boundary60Step

/-! A deterministic plan only needs a tuple-wise correctness
lemma for its rational table. The choice of all moves, placement,
typing and joint type of the resulting observations follow here. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Boundary60
open Std Lean.Grind Linear Trajectory Cert50 Valued
open EH25.SweepOnline EH26.Sweep.Scalar
open Valued.Indexed hiding Index Source
open Det53 Forward56
variable {A B C G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] (U : Ultra Trials) (s : Schedule A) (l : Round A B)
  (r : Nat → A) (v : Nat → Tape (Scalar U)) (ix : Index → Nat)
  (xs : List Index) (color : Index → A) (paint : Index → C)
  (p : Plan C) (b : Entries G) (ms : Marks G)
  (d : Divisible G) (recipe : Recipe C) (T : Tests)
local notation "K" => Scalar U
local notation "V" => valuation U
local notation "L" => Word53.lower p.source
local notation "tpl" => Value55.template paint xs b ms
local notation "path" => orient l.back (xs.map ix)

theorem lookup (ps : List Nat) (z : Nat → Vec K l.width) (i : Nat) (hi : i ∈ ps) :
    let ts : l.Trace K := ps.map fun j => ⟨j,z j,l.extend (r j)⟩
    l.records ts i = l.extend (r i) ∧ l.moves ts i = z i := by
  induction ps with
  | nil => contradiction
  | cons j ps ih =>
    by_cases h : i = j
    · subst i
      simp [Round.records,Round.moves]
    simpa only [List.map_cons,Round.records,Round.moves,if_neg h] using
      ih ((List.mem_cons.mp hi).resolve_left h)

theorem fixed {cap : Trials → Nat} (tall : Tall U cap)
    (state : State U s L xs ix color ms r v)
    (pos : 0 < xs.length)
    (pass : Word53.word p.source (tpl).report)
    (unique : ∀ x ∈ xs, ∀ b, l.prior b = color x → b = l.extend (color x))
    (test : C → Formula)
    (listed : ∀ x ∈ xs, (paint x,l.width,test (paint x)) ∈ p.sites)
    (recover : ∀ a : Entries (Gamma U),
      (Value55.selected V L paint (v ∘ ix) a xs).report = (tpl).report →
      ∀ y : List K, y.length = p.shared →
      let w := bindWorld (world (Value55.data xs (v ∘ ix) a)) y
      eval V (w (.base ()) []) p.common →
      ∀ z : Index → Vec K l.width, ∀ us, us.Sublist xs →
        (∀ x ∈ us, ∃ i : Fin xs.length, xs.get i = x ∧
          eval V (bindWorld w (List.ofFn (z x)) (.base ()) [i]) (test (paint x))) →
        recipe.fill (Linear.divisible U) a.common (us.map fun x => (paint x,a.site x)) =
          Value55.actual V T (fun x => Trajectory.push (pad (z x)) (v (ix x))) us) :
    l.Step r U (xs.map ix) v (State U (.play s l) T xs ix (l.extend ∘ color)
      (recipe.back d tpl).tests) := by
  obtain ⟨inj,records,typed,sig,same⟩ := state
  have mem (i : Nat) : i ∈ path ↔ ∃ x ∈ xs, ix x = i := by
    cases e : l.back <;> simp [orient]
  have siteAt (i : Nat) : ∃ j : Fin xs.length, i ∈ path → ix (xs.get j) = i := by
    by_cases hi : i ∈ path
    · obtain ⟨x,hx,rfl⟩ := (mem i).mp hi
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hx
      exact ⟨j,fun _ => congrArg ix hj⟩
    exact ⟨⟨0,pos⟩,fun h => False.elim (hi h)⟩
  obtain ⟨site,hit⟩ := Classical.axiomOfChoice siteAt
  have inside (x) (hx : x ∈ xs) := (mem (ix x)).mpr ⟨x,hx,rfl⟩
  have inv (x) (hx : x ∈ xs) : xs.get (site (ix x)) = x :=
    inj _ (List.get_mem _ _) _ hx (hit _ (inside x hx))
  refine Terminal57.Fixed.step U tall d p paint (v ∘ ix) xs b ms l r (xs.map ix) v _
    sig same pass ?_ site (fun i => test (paint (xs.get (site i))))
    (fun i _ => listed _ (List.get_mem _ _)) ?_
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := (mem i).mp hi
    rw [records x hx]
    exact unique x hx
  intro a rep y len w common z hz ts
  have look (x) (hx : x ∈ xs) := lookup U l r (path) z _ (inside x hx)
  refine ⟨inj,fun x hx => (look x hx).1.trans (congrArg l.extend (records x hx)),?_,?_⟩
  · intro x hx
    exact ⟨typed x hx,fun j hj => by simp [Round.update,Trajectory.push,pad,Nat.not_lt.mpr hj]⟩
  have h := reconstruct recipe (Linear.divisible U) d paint xs a b
    ((parts xs).flatMap (Value55.actual V L (v ∘ ix))) ms rep
  have eq (us) (hu : us ∈ parts xs) :
      recipe.fill (Linear.divisible U) a.common (us.map fun x => (paint x,a.site x)) =
        Value55.actual V T (l.update v ts ∘ ix) us := by
    have sub := parts_mem.mp hu
    have k := recover a rep y len common (z ∘ ix) us sub (by
      intro x hx
      have m := sub.subset hx
      refine ⟨site (ix x),inv x m,?_⟩
      have ok := hz _ (inside x m)
      rw [inv x m] at ok
      exact ok)
    rw [k]
    have mapEq : us.map (fun x => Trajectory.push (pad (z (ix x))) (v (ix x))) =
        us.map (l.update v ts ∘ ix) := by
      apply List.map_congr_left
      intro x hx
      change _ = Trajectory.push (pad (l.moves ts (ix x))) (v (ix x))
      rw [(look x (sub.subset hx)).2]
    unfold Value55.actual
    rw [← mapEq]
    rfl
  have rewriteTests : (recipe.back (Linear.divisible U) (Value55.template paint xs a
      ((parts xs).flatMap (Value55.actual V L (v ∘ ix))))).tests =
      (parts xs).flatMap (Value55.actual V T (l.update v ts ∘ ix)) := by
    simp only [Recipe.back,Value55.template,parts_map,List.flatMap_map]
    exact congrArg List.flatten (List.map_congr_left eq)
  rw [rewriteTests] at h
  exact h

end EH26.Frame.Boundary60
