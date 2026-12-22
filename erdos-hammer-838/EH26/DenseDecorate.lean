module

public import EH26.DensePlan

/-! The resulting blocks, registered observations, and price drawing
use the very same representatives, even for arbitrarily repeated rows.
Only geometric failure exclusions are used in the construction. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source Laws.Source.Cohort
open Geo.Words.Game Geo.Words.Game.Marker
variable {X P : Type} {k d Z K C G m : Nat} {s : Laws.Source X k d} {w : s.Sample}
    {ρ : Rat} {hz : 0 < Z} {l : Tape X k d K ((k-1)*Z)}

namespace Layout
variable (L : Layout s P G hz l) {z : s.Cohort w} (i : s.Class w)
    (h : z.Setup G ((k-1)*Z) ρ) (b : s.Checks w K ((k-1)*Z) C)

structure Clean : Prop where
  readings : ∀ t, kept i h l b t → L.A.Nonexceptional z i (h.cut l b) t
  clear : ∀ t, kept i h l b t →
    (L.table z i (h.cut l b) t).Clear (L.block z i (h.cut l b) t)
  passive : ∀ t, kept i h l b t → L.Passive z i (h.cut l b) t
  edges : ∀ t, kept i h l b t → (edge s w (h.cut l b) hz).failure s.F (z.tree i t) = false

theorem retained {l : Tape X k d K ((k-1)*Z)} {t : z.u.T i} (ht : kept i h l b t)
    {u : Nat} (hu : u ≤ z.last i (h.cut l b) t) :
    (h.cut l b).erase (z.rep i (h.cut l b) t u) = false ∧
    (h.cut l b).reject (z.tree i t) = false := by
  have e := z.rep_mem i _ t hu
  rw [living i t h l b ht] at e
  unfold live alive at e
  split at e
  · contradiction
  · rename_i no
    exact ⟨by simpa using (List.mem_filter.mp e).2,Bool.eq_false_iff.mpr no⟩

def decorate (c : L.Clean i h b) : Decoration i h l b where
  D := Cells.Data
  A := P
  Ω := X
  system := L.U.tower.system G
  R := L.J.register
  H := schedule k Z hz
  hn := h.many
  block := L.block z i (h.cut l b)
  law := z.distribution i (h.cut l b)
  valid t _ := z.normalized i _ t
  support t _ := z.concentrated i _ t
  registered t ht := ⟨_,_,_,L.registered z i _ t h.groups h.many
    (c.readings t ht) (c.clear t ht) (c.passive t ht)⟩
  group _ _ := rfl
  forks t ht := witnesses i t hz h l b ht
  drawn t ht := ⟨_,Album.draw z i _ t hz L.A h.groups (c.readings t ht)
    (fun _ hu => (retained i h b ht hu).1) (c.edges t ht)⟩

theorem measured (c : L.Clean i h b) (hd : 0 < d) (m : Nat) :
    (L.decorate i h b c).Fits hd hz m :=
  fun j _ t => fits i t hz h l b hd m j

end Layout

end EH26.Dense
