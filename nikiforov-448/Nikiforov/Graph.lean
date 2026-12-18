module

public import Nikiforov.Statement

@[expose] public section
open SimpleGraph
open scoped Classical
namespace Nikiforov
variable {n r : ℕ} {G H : SimpleGraph (Fin n)} {p : ℝ}

theorem energy_roots (p : ℝ) (G : SimpleGraph (Fin n)) :
    energy p G = ((G.adjMatrix ℝ).charpoly.roots.map (fun x => |x| ^ p)).sum := by
  rw [(G.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues, Multiset.map_map,
    energy, Finset.sum_eq_multiset_sum]
  rfl

theorem energy_iso (p : ℝ) (e : G ≃g H) : energy p G = energy p H := by
  rw [energy_roots, energy_roots, ← e.reindex_adjMatrix ℝ, Matrix.charpoly_reindex]

theorem one_part (p : ℝ) (hG : G.Colorable 1) : UniqueMaximum (schatten p) 1 G := by
  rw [colorable_one_iff] at hG
  unfold UniqueMaximum
  rw [turanGraph_one, hG]
  exact ⟨le_rfl, iff_of_true rfl ⟨Iso.refl⟩⟩

theorem from_strict (hp : 0 < p)
    (h : ¬ Nonempty (G ≃g turanGraph n r) → energy p G < energy p (turanGraph n r)) :
    UniqueMaximum (schatten p) r G := by
  rw [norm_iff_energy hp]
  by_cases e : Nonempty (G ≃g turanGraph n r)
  · have he := energy_iso p e.some
    exact ⟨he.le, iff_of_true he e⟩
  exact ⟨(h e).le, iff_of_false (h e).ne e⟩

/-- Nonadjacency is an equivalence relation, allowing one class. -/
def CompleteParts (G : SimpleGraph (Fin n)) := Equivalence (fun i j => ¬ G.Adj i j)

/-- The comparison left to prove by transfers among complete multipartite graphs. -/
def BalancedBound (n r : ℕ) (p : ℝ) :=
  ∀ G : SimpleGraph (Fin n), G.CliqueFree (r+1) → CompleteParts G →
    UniqueMaximum (energy p) r G

/-- A strict local improvement at a nonedge with unequal rows. -/
def CloneStep (n : ℕ) (p : ℝ) :=
  ∀ (G : SimpleGraph (Fin n)) (u v : Fin n), ¬ G.Adj u v →
    (∃ w, G.Adj u w ∧ ¬ G.Adj v w) →
    energy p G < energy p (G.replaceVertex u v) ∨
    energy p G < energy p (G.replaceVertex v u)

theorem cliqueFree_of_steps (hp : 0 < p)
    (bal : BalancedBound n r p) (step : CloneStep n p) (hG : G.CliqueFree (r+1)) :
    UniqueMaximum (schatten p) r G := by
  apply from_strict hp
  intro hne
  let S := Finset.univ.filter (fun A : SimpleGraph (Fin n) => A.CliqueFree (r+1))
  have mem : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image S (energy p) ⟨G,mem⟩
  have cf := (Finset.mem_filter.mp hA).2
  have parts : ∀ X ∈ S, energy p A ≤ energy p X → CompleteParts X := by
    intro X hX hle
    have free := (Finset.mem_filter.mp hX).2
    have hclone (i j : Fin n) : energy p (X.replaceVertex i j) ≤ energy p X :=
      (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, free.replaceVertex i j⟩)).trans hle
    refine ⟨fun i => X.loopless.irrefl i, fun h e => h e.symm, ?_⟩
    intro i j k hij hjk hik
    exact (step X i j hij ⟨k,hik,hjk⟩).elim (hclone i j).not_gt (hclone j i).not_gt
  have htop := (bal A cf (parts A hA le_rfl)).1
  refine lt_of_le_of_ne ((hmax _ mem).trans htop) ?_
  intro he
  exact hne ((bal G hG (parts G mem (htop.trans he.ge))).2.mp he)

end Nikiforov
