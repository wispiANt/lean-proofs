module

public import EH26.SweepSymbols

/-! Decide every rational comparison on every word via compression to
bounded words and rational kernel descent. -/

@[expose] public section
namespace EH26.Sweep.Pivot
open Erdos838.Group Flags
variable {A : Nat} {D L I : Type}

def choices (A n : Nat) : List (Word A) :=
  (List.finRange A).flatMap fun a =>
    (List.finRange n).flatMap fun (i : Fin n) =>
      (arrays (List.finRange A) a n).map fun f => ⟨n,i,i.isLt,f,a⟩

theorem fin_mem {n : Nat} (x : Fin n) : x ∈ List.finRange n := by
  rw [List.mem_iff_getElem]
  exact ⟨x.val,by simp,by simp⟩

theorem choices_size {n : Nat} {w : Word A} (h : w ∈ choices A n) : w.n = n := by
  obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  rfl

theorem choices_cover {n : Nat} (w : Word A) (hn : w.n = n) :
    ∃ c, (⟨w.n,w.p,w.hp,c,w.alt⟩ : Word A) ∈ choices A n ∧ ∀ i, i < w.n → c i = w.color i := by
  subst n
  obtain ⟨c,hc,eq⟩ := arrays_cover (List.finRange A) w.alt w.color w.n (fun _ _ => fin_mem _)
  exact ⟨c,List.mem_flatMap.mpr ⟨w.alt,fin_mem _,List.mem_flatMap.mpr
    ⟨⟨w.p,w.hp⟩,fin_mem _,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩,eq⟩

theorem legal_copy {t : Table A D L (Coef I)} {r : Nat} (w : Word A)
    (c : Nat → Fin A) (hc : ∀ i, i < w.n → c i = w.color i)
    (e : Expr D) (h : e.Legal t r w) :
    e.Legal t r ⟨w.n,w.p,w.hp,c,w.alt⟩ := by
  induction e with
  | atom d j =>
    refine ⟨h.small,h.fits,h.strict,?_⟩
    have eq : pattern ⟨w.n,w.p,w.hp,c,w.alt⟩ j (t.arity d) = pattern w j (t.arity d) := by
      apply List.map_congr_left
      intro i hi
      exact Prod.ext (hc _ (h.fits i (List.mem_range.mp hi))) rfl
    rw [eq]
    change t.allowed d (c w.p) w.alt _
    rw [hc w.p w.hp]
    exact h.available
  | add _ _ ix iy | sub _ _ ix iy => exact ⟨ix h.1,iy h.2⟩

variable (t : Base A D L I) (cat : Catalog t) (d : Directions I) (o : OrderTable L)
    (r : Nat)

def labelList (ls : Enum L) : Labels L := ⟨ls.list,ls.all⟩

def fixed (w : Word A) :=
  d.check (names d o cat.labels w.n false) (names d o cat.labels w.n true)
    (generators t cat w r)

theorem fixed_iff [DecidableEq (Coef I)] (w : Word A) (h : OrderChecks (reader d o) w.n) :
    fixed t cat d o r w = true ↔
      Agrees (weighted t) (reader d o) w (labelList cat.labels) r := by
  have rep (e : Expr (D × Rat)) (s : Bool) :
      d.leading (column t w e) (names d o cat.labels w.n s) =
      scan (weighted t) (reader d o) w e (labelList cat.labels) s := by
    obtain ⟨_,p⟩ := scan_reports (weighted t) (reader d o) w e (labelList cat.labels) h s
    exact leading_report d o cat.labels s h p
  rw [fixed,d.check_iff]
  constructor
  · intro agree e he
    rw [← rep e false,← rep e true]
    exact agree _ (expression_span t cat w r e he)
  · intro agree x hx
    rcases span_expression t cat w r x hx with rfl | ⟨e,he,rfl⟩
    · have z (ls : List (Bool × L × Nat)) : d.leading (zero _ _) ls = none :=
        (d.all_zero _ _).mpr (fun _ _ => (d.vanishes _).mpr (fun _ => rfl))
      rw [z,z]
    · rw [rep,rep]
      exact agree e he

def test [DecidableEq L] :=
  valid d o cat.labels && (choices A (bound r A)).all (fixed t cat d o r)

/-- The executable checker quantifies over neither expressions nor
rational multipliers. The right side includes both through Fails. -/
theorem test_iff [DecidableEq L] :
    test t cat d o r = true ↔
      OrderChecks (reader d o) 3 ∧ ∀ w, ¬Fails (weighted t) (reader d o) r w := by
  classical
  rw [test,Bool.and_eq_true,valid_iff,List.all_eq_true]
  refine and_congr_right_iff.mpr ?_
  intro ord
  rw [bounded_iff]
  constructor
  · intro all w hn
    obtain ⟨c,hc,eq⟩ := choices_cover w hn
    let u : Word A := ⟨w.n,w.p,w.hp,c,w.alt⟩
    have no := (agrees_iff (weighted t) (reader d o) u (labelList cat.labels)
      (three_indices _ ord u.n) (r := r)).mp
      ((fixed_iff t cat d o r u (three_indices _ ord _)).mp (all u hc))
    rintro ⟨e,i,j,x,y,legal,left,right,ne⟩
    exact no ⟨e,i,j,x,y,legal_copy w c eq e legal,left,right,ne⟩
  · intro h w hw
    have ok := three_indices _ ord w.n
    exact (fixed_iff t cat d o r w ok).mpr
      ((agrees_iff _ _ _ _ ok).mpr (h w (choices_size hw)))

end EH26.Sweep.Pivot
