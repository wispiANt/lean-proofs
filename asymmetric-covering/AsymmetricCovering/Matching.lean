module

public import AsymmetricCovering.Queries
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One offer in a linear uniform hypergraph, following Ye §4.1.
The padded offer set stays fixed. Only active edges and live vertices change. -/

@[expose] public section
namespace AsymmetricCovering
open Finset
noncomputable section

structure Board (E V : Type) where
  tile : E → Finset V
  pool : Finset E
  active : Finset E
  live : Finset V

namespace Board
variable {E V : Type} [DecidableEq E] [DecidableEq V] (G : Board E V)

def star (v : V) := G.active.filter (fun e => v ∈ G.tile e)
def deg (v : V) : ℝ := (G.star v).card
def near (v : V) := (G.star v).biUnion (fun e => (G.tile e).erase v)
def removed (e : E) := if e ∈ G.active then G.tile e else ∅
def nextBoard (e : E) : Board E V :=
  { G with active := G.active.filter (fun f => Disjoint (G.tile f) (G.removed e))
           live := G.live \ G.removed e }

structure Good (k : ℕ) (B : ℝ) : Prop where
  sub : G.active ⊆ G.pool
  inside : ∀ e ∈ G.active, G.tile e ⊆ G.live
  uniform : ∀ e ∈ G.active, (G.tile e).card = k+1
  linear : ∀ e ∈ G.active, ∀ f ∈ G.active, e ≠ f → (G.tile e ∩ G.tile f).card ≤ 1
  bound : ∀ v, G.deg v ≤ B

variable {G} {k : ℕ} {B : ℝ}

theorem Good.next (h : G.Good k B) (e : E) : (G.nextBoard e).Good k B := by
  refine ⟨fun _ hf => h.sub (mem_filter.mp hf).1, ?_, ?_, ?_, ?_⟩
  · intro f hf v hv
    obtain ⟨ha,hd⟩ := mem_filter.mp hf
    exact mem_sdiff.mpr ⟨h.inside f ha hv, disjoint_left.mp hd hv⟩
  · exact fun f hf => h.uniform f (mem_filter.mp hf).1
  · exact fun f hf g hg => h.linear f (mem_filter.mp hf).1 g (mem_filter.mp hg).1
  · intro v
    apply le_trans _ (h.bound v)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro f hf
    obtain ⟨ha,hv⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,hv⟩

omit [DecidableEq E] in
theorem Good.separate (h : G.Good k B) (v : V) :
    (↑(G.star v) : Set E).PairwiseDisjoint (fun e => (G.tile e).erase v) := by
  intro e he f hf hef
  obtain ⟨ha,hv⟩ := mem_filter.mp he
  obtain ⟨hb,hw⟩ := mem_filter.mp hf
  apply disjoint_left.mpr
  intro w we wf
  exact (mem_erase.mp we).1 (card_le_one.mp (h.linear e ha f hb hef)
    w (mem_inter.mpr ⟨(mem_erase.mp we).2,(mem_erase.mp wf).2⟩) v (mem_inter.mpr ⟨hv,hw⟩))

omit [DecidableEq E] in
theorem Good.near_card (h : G.Good k B) (v : V) :
    ((G.near v).card : ℝ) = k * G.deg v := by
  have eq : (G.near v).card = ∑ _e ∈ G.star v, k := by
    rw [near, card_biUnion (h.separate v)]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨ha,hv⟩ := mem_filter.mp he
    rw [card_erase_of_mem hv, h.uniform e ha, Nat.add_sub_cancel]
  rw [eq, sum_const, smul_eq_mul, Nat.cast_mul, mul_comm]
  rfl

omit [DecidableEq E] in
theorem Good.near_inside (h : G.Good k B) (v : V) : G.near v ⊆ G.live := by
  intro w hw
  obtain ⟨e,he,hwe⟩ := mem_biUnion.mp hw
  exact h.inside e (mem_filter.mp he).1 (mem_erase.mp hwe).2

omit [DecidableEq E] in
theorem near_symm {v w : V} (hw : w ∈ G.near v) : v ∈ G.near w := by
  obtain ⟨e,he,hwe⟩ := mem_biUnion.mp hw
  obtain ⟨ha,hv⟩ := mem_filter.mp he
  obtain ⟨hne,hw⟩ := mem_erase.mp hwe
  exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨ha,hw⟩,mem_erase.mpr ⟨hne.symm,hv⟩⟩

def loss (G : Board E V) (e : E) (v : V) : ℝ := (G.near v ∩ G.removed e).card

theorem Good.drop (h : G.Good k B) (e : E) (v : V) (hv : v ∉ G.removed e) :
    (G.nextBoard e).deg v = G.deg v - G.loss e v := by
  let t := fun f => (G.tile f).erase v ∩ G.removed e
  have hd : (↑(G.star v) : Set E).PairwiseDisjoint t := by
    intro f hf g hg hfg
    exact (h.separate v hf hg hfg).mono inter_subset_left inter_subset_left
  have hc : G.near v ∩ G.removed e = (G.star v).biUnion t := by
    ext w
    simp only [near, t, mem_inter, mem_biUnion]
    constructor
    · rintro ⟨⟨f,hf,hw⟩,hm⟩; exact ⟨f,hf,hw,hm⟩
    · rintro ⟨f,hf,hw,hm⟩; exact ⟨⟨f,hf,hw⟩,hm⟩
  have hs : (G.nextBoard e).star v =
      (G.star v).filter (fun f => Disjoint (G.tile f) (G.removed e)) := by
    ext f
    constructor
    · intro h0
      obtain ⟨h1,h2⟩ := mem_filter.mp h0
      obtain ⟨h3,h4⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3,h2⟩,h4⟩
    · intro h0
      obtain ⟨h1,h2⟩ := mem_filter.mp h0
      obtain ⟨h3,h4⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3,h2⟩,h4⟩
  have eq : ((G.nextBoard e).star v).card + (G.near v ∩ G.removed e).card = (G.star v).card := by
    have hb : ((G.star v).filter (fun f => Disjoint (G.tile f) (G.removed e))).card =
        ∑ f ∈ G.star v, (if Disjoint (G.tile f) (G.removed e) then 1 else 0 : ℕ) := by simp
    rw [hs,hc,card_biUnion hd,hb, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ G.star v, 1 := by
        apply sum_congr rfl
        intro f hf
        obtain ⟨ha,hf⟩ := mem_filter.mp hf
        by_cases hh : Disjoint (G.tile f) (G.removed e)
        · have hz : t f = ∅ := disjoint_iff_inter_eq_empty.mp (hh.mono_left (erase_subset _ _))
          simp [hh,hz]
        · have he : e ∈ G.active := by
            by_contra hn
            simp [removed,hn] at hh
          have hn : f ≠ e := by
            rintro rfl
            exact hv (by simpa [removed,he] using hf)
          have hu : (t f).card ≤ 1 := by
            have hi : t f ⊆ G.tile f ∩ G.tile e := by
              simp only [t,removed,ite_eq_left he]
              exact inter_subset_inter (erase_subset _ _) Subset.rfl
            exact (card_le_card hi).trans (h.linear f ha e he hn)
          obtain ⟨w,hw,hwe⟩ := not_disjoint_iff.mp hh
          have hl : 0 < (t f).card := card_pos.mpr
            ⟨w,mem_inter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; contradiction,hw⟩,hwe⟩⟩
          rw [ite_eq_right hh]
          omega
      _ = _ := by simp
  rw [eq_sub_iff_add_eq]
  unfold deg loss
  exact_mod_cast eq

end Board
end
end AsymmetricCovering
