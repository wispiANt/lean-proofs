module

public import TreeSwitchZero.CensusExamples
public import TreeSwitchZero.ExpansionPerron

@[expose] public section


/-! Transfer of local bounds. The same coverage theorem suffices for the
signing and local branches when the order is at least three. -/

namespace TreeSwitchZero
open Finset Matrix TreeSwitch TreePilot Polynomial CensusCheck
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def LocalAt (A : Matrix V V ℝ) (v : V) : Prop :=
  let D := visibleSimple A v
  2 * (blocks A).card ≤ Fintype.card V + D.card + 1 ∧
    (2 * (blocks A).card = Fintype.card V + D.card + 1 →
      X - 1 ∈ blocks A ∧ X - 1 ∉ D)

def CheckedLocal (rs : List Representative) : Prop :=
  ∀ r ∈ rs, ∀ v, LocalAt ((adj r.N).map (Int.castRingHom ℝ)) v

lemma blocks_reindex (A : Matrix V V ℝ) (e : V ≃ W) :
    blocks (reindex e e A) = blocks A := by
  simp only [blocks, charpoly_reindex]

omit [DecidableEq V] [DecidableEq W] in
lemma support_reindex (A : Matrix V V ℝ) (e : V ≃ W) (l : ℝ) (w : W) :
    w ∈ supportAt (reindex e e A) l ↔ e.symm w ∈ supportAt A l := by
  simp only [supportAt, mem_filter, mem_univ, true_and, reindex_apply, submatrix_mulVec_equiv]
  constructor
  · rintro ⟨x,hx,hn⟩
    refine ⟨x ∘ e, ?_, by simpa⟩
    ext i
    simpa using congrFun hx (e i)
  · rintro ⟨x,hx,hn⟩
    refine ⟨x ∘ e.symm, ?_, hn⟩
    have : (x ∘ e.symm) ∘ e = x := by ext; simp
    rw [Equiv.symm_symm, this, hx]
    rfl

lemma visible_reindex (A : Matrix V V ℝ) (e : V ≃ W) (w : W) :
    visibleSimple (reindex e e A) w = visibleSimple A (e.symm w) := by
  simp only [visibleSimple, blocks_reindex, charpoly_reindex, support_reindex]

lemma local_reindex (A : Matrix V V ℝ) (e : V ≃ W) (w : W)
    (h : LocalAt A (e.symm w)) : LocalAt (reindex e e A) w := by
  simpa only [LocalAt, blocks_reindex, visible_reindex, Fintype.card_congr e] using h

theorem large_visible {rs : List Representative} (hc : Covers rs) (hl : CheckedLocal rs)
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.IsTree) (v : V)
    (hn : 3 ≤ Fintype.card V)
    (h : Fintype.card V + 1 < 2 * (blocks (G.adjMatrix ℝ)).card) :
    LocalAt (G.adjMatrix ℝ) v := by
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  have iso := SimpleGraph.Iso.comap e G
  have eq : H.adjMatrix ℝ = reindex e.symm e.symm (G.adjMatrix ℝ) := by
    ext i j
    simp [H, SimpleGraph.adjMatrix_apply, reindex_apply]
  have hb : Fintype.card V + 1 < 2 * (blocks (H.adjMatrix ℝ)).card := by
    rwa [eq, blocks_reindex]
  obtain ⟨r, hr, u, hu⟩ := hc H (iso.isTree_iff.mpr ht) hn hb
  let f := u.trans e
  have adjEq : G.adjMatrix ℝ = reindex f f ((adj r.N).map (Int.castRingHom ℝ)) := by
    ext i j
    obtain ⟨i, rfl⟩ := f.surjective i
    obtain ⟨j, rfl⟩ := f.surjective j
    have he : G.Adj (f i) (f j) ↔ j ∈ r.N i := hu i j
    simp [SimpleGraph.adjMatrix_apply, he, reindex_apply, adj, apply_ite]
  rw [adjEq]
  exact local_reindex _ _ _ (hl r hr _)

end TreeSwitchZero
