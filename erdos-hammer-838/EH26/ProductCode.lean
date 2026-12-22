module

public import EH26.ProductRealize

/-! The completion index for an extension is its position in the
source word's stage fiber. The charge includes a positive stage digit. -/

@[expose] public section
namespace EH26.Geo.Words
open Erdos838.Core EH25.Opt Erdos838.Geometry

theorem index_exists (l : List Word) :
    ∃ f : Word → Nat, (∀ x ∈ l, f x < l.length) ∧
      ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 0,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨f,p,q⟩ := ih
    refine ⟨fun x => if x = a then 0 else f x + 1,?_,?_⟩
    · intro x hx
      rw [List.length_cons]
      dsimp only
      split
      · exact Nat.succ_pos _
      · next e => exact Nat.succ_lt_succ (p x ((List.mem_cons.mp hx).resolve_left e))
    · intro x hx y hy e
      by_cases h : x = a <;> by_cases g : y = a <;> simp [h,g] at e ⊢
      exact q x ((List.mem_cons.mp hx).resolve_left h) y ((List.mem_cons.mp hy).resolve_left g) e

noncomputable def index (ts : List Word) (w : Word) := (index_exists ts).choose w

variable {u : Family} {p : EH25.Opt.Point} {i b : Nat → Nat}
    {c k m n : Nat} {ts : List Word} {g : Strategy c (u.entry ∘ i)}

namespace Strategy.Enumeration
variable (e : Enumeration g ts n)

noncomputable def stage (x y : Fin ts.length) :=
  let r := g.first (e.word x) (e.word y)
  (u.entry (i r)).edge (key (e.word x) r) (key (e.word y) r)

theorem stage_info (hu : u ∈ Family.all k)
    (hi : ∀ r ∈ List.range c, i r ∈ u.menu.d.entries)
    (h : g.Ready ts n) (sp : ∀ w ∈ ts, Spells c (u.entry ∘ i) w)
    (x y : Fin ts.length) (lt : x < y) :
    1 ≤ e.stage x y ∧ e.stage x y < u.k ∧
      e.word y ∈ fiber ts (List.range c) (obs u.menu i (e.stage x y)) (e.word x) := by
  have f := h.firsts _ (e.mem x) _ (e.mem y) (e.different lt)
  have t := (h.pair (e.mem x) (e.mem y) (e.different lt) (Rat.le_of_lt (e.ordered _ _ lt))).1
  have a := sp _ (e.mem x)
  have d := sp _ (e.mem y)
  have z := Code.edge_range _ (legal hu (hi _ (List.mem_range.mpr f.bound))) t (d _ f.bound)
  exact ⟨z.1,z.2,fiber_iff.mpr ⟨e.mem y,f.agree a d t⟩⟩

noncomputable def code (hu : u ∈ Family.all k)
    (hi : ∀ r ∈ List.range c, i r ∈ u.menu.d.entries)
    (h : g.Ready ts n) (sp : ∀ w ∈ ts, Spells c (u.entry ∘ i) w)
    (pack : Packed u.menu p c i u.k m b ts) :
    e.product.Code (price u i b) where
  header := u.k
  stage := e.stage
  width := b
  index x y := Words.index (fiber ts (List.range c)
    (obs u.menu i (e.stage x y)) (e.word x)) (e.word y)
  pos x y lt := (e.stage_info hu hi h sp x y lt).1
  fits x y lt := Nat.lt_trans (e.stage_info hu hi h sp x y lt).2.1 (power_growth _)
  small x y lt := by
    obtain ⟨_,t,v⟩ := e.stage_info hu hi h sp x y lt
    exact Nat.lt_of_lt_of_le ((index_exists _).choose_spec.1 _ v) (pack.fits _ (e.mem x) _ t)
  unique x y z xy xz eq same := by
    have a := (e.stage_info hu hi h sp x y xy).2.2
    have d := (e.stage_info hu hi h sp x z xz).2.2
    rw [eq] at a same
    exact e.injective ((index_exists _).choose_spec.2 _ a _ d same)
  pays _ _ _ := Nat.le_refl _

end Strategy.Enumeration

/-- From the geometry and the selected words to all three finite
witnesses: a valid product, its completion code and its type budgets. -/
theorem realize (hu : u ∈ Family.all k) (hp : u.menu.Domain p)
    (hi : ∀ r ∈ List.range c, i r ∈ u.menu.d.entries)
    (g : Strategy c (u.entry ∘ i)) (pack : Packed u.menu p c i u.k m b ts) :
    ∃ v : Product ts.length, v.copies = c ∧ Nonempty (v.Code (price u i b)) ∧
      v.Valid ∧ ∀ d, v.Bounds (price u i b) d (load u i b d) := by
  have sp := fun w hw => pack.spell hp hi (w:=w) hw
  obtain ⟨n,h⟩ := (g.ready sp (fun _ hw _ hv => pack.distinct hw hv)).some
  obtain ⟨e⟩ := h.sort pack.nd
  exact ⟨e.product,rfl,⟨e.code hu hi h sp pack⟩,e.valid h sp,
    fun d => bounds u i b d (fun _ => rfl) (fun _ _ _ _ => rfl)⟩

end EH26.Geo.Words
