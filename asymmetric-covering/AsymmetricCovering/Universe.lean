module
public import AsymmetricCovering.LineWeb
import Mathlib.Tactic.Ring

@[expose] public section
namespace AsymmetricCovering.Web
open Finset
noncomputable section
variable {X A L W : Type} [Fintype A] [Fintype X] [Fintype W] [DecidableEq A]
  [DecidableEq X] [DecidableEq W] [DecidableEq L] (G : Web X A L)

def vertices (W : Type) [Fintype W] [DecidableEq W] : Finset (Vertex X A L W) :=
  univ.image Sum.inl ∪ univ.biUnion (fun w => univ.biUnion fun a =>
    (univ.image (G.line a)).image fun l => Sum.inr (w,a,l))

theorem supports {p : ℕ} (e : Edge X W p) : G.tile e ⊆ G.vertices W := by
  intro v hv
  rcases e with ⟨x,w⟩ | i
  · rcases v with y | ⟨u,a,l⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · obtain ⟨rfl,rfl⟩ := (G.on_line.mp hv)
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,mem_biUnion.mpr
        ⟨a,mem_univ _,mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))⟩⟩)
  simp [tile] at hv

theorem vertices_size (M : ℕ) (hM : 0 < M)
    (hline : ∀ a, (univ.image (G.line a)).card * M = Fintype.card X)
    (q : ℕ) (hw : Fintype.card W ≤ q*M) :
    (G.vertices W).card ≤ (1+q*Fintype.card A)*Fintype.card X := by
  let n := Fintype.card X
  let r := Fintype.card A
  let U := fun (w : W) (a : A) =>
    (univ.image (G.line a)).image (fun l => (Sum.inr (w,a,l) : Vertex X A L W))
  have hU (w : W) (a : A) : (U w a).card * M ≤ n :=
    (Nat.mul_le_mul_right M card_image_le).trans (hline a).le
  have hv (w : W) : (univ.biUnion (U w)).card * M ≤ r*n := by
    apply (Nat.mul_le_mul_right M card_biUnion_le).trans
    rw [sum_mul]
    simpa [r] using sum_le_sum (s := univ) (fun a _ => hU w a)
  have hV : (univ.biUnion (fun w => univ.biUnion (U w))).card * M ≤ (q*M)*(r*n) := by
    apply (Nat.mul_le_mul_right M card_biUnion_le).trans
    rw [sum_mul]
    apply (sum_le_sum (s := univ) (fun w _ => hv w)).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hw
  have hW : (univ.biUnion (fun w => univ.biUnion (U w))).card ≤ q*r*n := by
    apply le_of_mul_le_mul_right _ hM
    exact hV.trans (le_of_eq (by ring))
  rw [add_mul,one_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans card_univ.le) hW)

theorem tile_live {p : ℕ} (x : X) (w : W) (live : Vertex X A L W → Prop)
    [DecidablePred live] :
    G.tile (p := p) (.inl (x,w)) ⊆ (G.vertices W).filter live ↔
      live (.inl x) ∧ ∀ a, live (.inr (w,a,G.line a x)) := by
  constructor
  · intro h
    exact ⟨(mem_filter.mp (h (G.point.mpr rfl))).2,
      fun a => (mem_filter.mp (h (G.on_line.mpr ⟨rfl,rfl⟩))).2⟩
  · rintro ⟨hp,hl⟩ v hv
    apply mem_filter.mpr
    refine ⟨G.supports _ hv,?_⟩
    rcases v with y|⟨u,a,l⟩
    · rw [G.point.mp hv]; exact hp
    · obtain ⟨rfl,rfl⟩ := G.on_line.mp hv
      exact hl a
end
end AsymmetricCovering.Web
