module

public import EH26.CellsRecursive

/-! Only order and equality of the answers at a given time matter.
In particular the final block identifiers of Marker.Blocks need no
bound. Carry the actual triangle associated with each child across
a change of labels. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.RealPlane EH25.Opt
open scoped Classical

structure Pattern (n : Nat) (q r : Tree) : Prop where
  pos : ∀ t i, i ≤ n → (0 < q t i ↔ 0 < r t i)
  lt : ∀ t i j, i ≤ n → j ≤ n → (q t i < q t j ↔ r t i < r t j)

def Aligned (n : Nat) (q r : Tree) (M N : Moves) :=
  ∀ t i, i ≤ n → M t (q t i) = N t (r t i)

variable {n : Nat} {q r : Tree} {M N : Moves}

theorem Pattern.symm (h : Pattern n q r) : Pattern n r q :=
  ⟨fun t i hi => (h.pos t i hi).symm,fun t i j hi hj => (h.lt t i j hi hj).symm⟩

theorem Aligned.symm (h : Aligned n q r M N) : Aligned n r q N M :=
  fun t i hi => (h t i hi).symm

theorem Pattern.eq (h : Pattern n q r) (t i j : Nat) (hi : i ≤ n) (hj : j ≤ n) :
    q t i = q t j ↔ r t i = r t j := by
  have := h.lt t i j hi hj
  have := h.lt t j i hj hi
  omega

theorem Pattern.align (h : Pattern n q r) (M : Moves) :
    ∃ N, Aligned n q r M N := by
  let ok := fun t u => ∃ i ≤ n, r t i = u
  refine ⟨fun t u => if e : ok t u then M t (q t e.choose) else M t 0,fun t i hi => ?_⟩
  have e : ok t (r t i) := ⟨_,hi,rfl⟩
  dsimp only
  rw [dif_pos e,(h.eq t i e.choose hi e.choose_spec.1).mpr e.choose_spec.2.symm]

theorem Pattern.legal {a : Code} {i : Nat} {p : Pt} {I : Interval}
    (h : Pattern a.last q r) (m : Aligned a.last q r M N)
    (hi : i ≤ a.last) (v : LegalPlay a q i M p I) : LegalPlay a r i N p I := by
  constructor
  · intro t ht l u lu hu pl le
    have hl : l ≤ a.last := by omega
    rw [← m _ _ hl,← m _ _ hu]
    exact v.horizontal t ((h.pos _ _ hi).mpr ht) l u lu hu
      ((h.pos _ _ hl).mpr pl) ((h.lt _ _ _ hl hu).mpr le)
  · intro t ht l b u lb bu hu pl x y
    have hl : l ≤ a.last := by omega
    have hb : b ≤ a.last := by omega
    rw [← m _ _ hl,← m _ _ hb,← m _ _ hu]
    exact v.three t ((h.pos _ _ hi).mpr ht) l b u lb bu hu
      ((h.pos _ _ hl).mpr pl) ((h.lt _ _ _ hl hb).mpr x) ((h.lt _ _ _ hb hu).mpr y)
  · intro s t st ht l b u lb bu hu pl x y z w k
    have hl : l ≤ a.last := by omega
    have hb : b ≤ a.last := by omega
    rw [← m _ _ hl,← m _ _ hb,← m _ _ hu]
    exact v.mixedLeft s t st ((h.pos _ _ hi).mpr ht) l b u lb bu hu
      ((h.pos _ _ hl).mpr pl) ((h.lt _ _ _ hl hb).mpr x) ((h.eq _ _ _ hb hu).mpr y)
      ((h.eq _ _ _ hi hb).mpr z) ((h.pos _ _ hb).mpr w) ((h.lt _ _ _ hb hu).mpr k)
  · intro s t st ht l b u lb bu hu pb x y z w k
    have hl : l ≤ a.last := by omega
    have hb : b ≤ a.last := by omega
    rw [← m _ _ hl,← m _ _ hb,← m _ _ hu]
    exact v.mixedRight s t st ((h.pos _ _ hi).mpr ht) l b u lb bu hu
      ((h.pos _ _ hb).mpr pb) ((h.lt _ _ _ hb hu).mpr x) ((h.eq _ _ _ hl hb).mpr y)
      ((h.eq _ _ _ hi hb).mpr z) ((h.pos _ _ hl).mpr w) ((h.lt _ _ _ hl hb).mpr k)
  · intro t ht
    rw [← m _ _ hi]
    exact v.own t ((h.pos _ _ hi).mpr ht)
  · intro t ht l li pl e
    have hl : l ≤ a.last := by omega
    rw [← m _ _ hl]
    exact v.leftBand t ((h.pos _ _ hi).mpr ht) l li
      ((h.pos _ _ hl).mpr pl) ((h.lt _ _ _ hl hi).mpr e)
  · intro t ht u iu hu e
    rw [← m _ _ hu]
    exact v.rightBand t ((h.pos _ _ hi).mpr ht) u iu hu ((h.lt _ _ _ hi hu).mpr e)

end EH26.Cells
