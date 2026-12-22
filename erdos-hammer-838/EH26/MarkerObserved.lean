module

public import EH26.MarkerLegal

/-! The retained-tree certificate with actual finite observations.
Tied decision times are allowed only on mutually exclusive paths.
This lets us derive public availability of the whole table in a slot
from the refinement and the fixed (node-indexed) rational drawing. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open RealPlane

variable {D : Type} {k s t x y : Nat} {C : Calendar} {S : System D} {a : Copy}

def Copy.Flat (C : Calendar) (a : Copy) :=
  ∀ x, a.leaves x → ∀ i t, i < t → C.slot i = C.slot t → 0 < a.tree t x → a.tree i x = 0

theorem on_path (v : a.Valid C S k) (single : a.Flat C)
    (hx : a.leaves x) (hy : a.addr C (C.slot t) x y)
    (px : 0 < a.tree t x) : 0 < a.tree t y := by
  have ht := (v.2.finite _ _ hx px).1
  apply (v.2.active t x y hx hy.1 px).mpr
  suffices ∀ i, i ≤ t → SamePast a.tree i x y from this t (Nat.le_refl _)
  intro i hi
  induction i with
  | zero => intro j hj; omega
  | succ i ih =>
    have ih' := ih (by omega)
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · have lt : j < t := by omega
      rcases Nat.eq_or_lt_of_le (C.mono j t (Nat.le_of_lt lt) ht) with e|e
      · have z := single _ hx j t lt e px
        have off : ¬0 < a.tree j y := by
          intro p
          have := (v.2.active j y x hy.1 hx p).mpr (fun u hu => (ih' _ hu).symm)
          omega
        omega
      · exact (addr_read hy e).symm
    · exact ih' _ lt

namespace Drawing

def path (R : Drawing) (δ : Nat → Nat → D) : Path D := ⟨δ,fun _ => R.offers⟩

theorem common_offer (R : Drawing) (δ : Nat → Nat → D) (v : a.Valid C S k) (single : a.Flat C)
    (hx : a.leaves x) (hy : a.addr C s x y) :
    (R.path δ).current C a s y = (R.path δ).current C a s x := by
  funext t
  by_cases e : C.slot t = s
  · subst s
    have rev : a.addr C (C.slot t) y x := by rw [addr_same hy]; exact self_addr hx _ _
    have iff : 0 < a.tree t y ↔ 0 < a.tree t x :=
      ⟨on_path v single hy.1 rev,on_path v single hx hy⟩
    simp [Path.current,iff,path]
  · simp [Path.current,e]

end Drawing

/-- All hypotheses except passive piece constancy concern the
fixed observed records or independent one-band discrete data. -/
structure Observed (k : Nat) (C : Calendar) (S : System D) (d : D)
    (a : Copy) (R : Drawing) (δ : Nat → Nat → D) : Prop where
  valid : a.Valid C S k
  flat : a.Flat C
  support : R.Support a
  clear : R.Clear a
  first : δ 0 0 = d
  shared : ∀ s, s ≤ C.slots → ∀ x, a.leaves x → ∀ y, a.addr C s x y → δ s y = δ s x
  next : ∀ s < C.slots, ∀ x, a.leaves x → S.member s (δ s x) (δ (s+1) x)
  terminal : ∀ x, a.leaves x → S.point (δ C.slots x) = embed (R.point x) ∧
    S.band (δ C.slots x) a.group = R.interval x
  stable : (R.path δ).Stable C a S

variable {d : D} {R : Drawing} {δ : Nat → Nat → D}

theorem Observed.retain (h : Observed k C S d a R δ) : Retained k C S d a (R.path δ) := by
  refine ⟨h.valid,h.first,⟨h.shared,h.next,fun _ _ _ hx _ hy =>
    R.common_offer δ h.valid h.flat hx hy⟩,?_,h.stable⟩
  intro x hx
  obtain ⟨p,b⟩ := h.terminal x hx
  simp only [Drawing.path,p,b]
  exact Drawing.legal h.support h.clear hx

end EH26.Geo.Words.Game.Marker
