module

public import FranklWangUniform.FiveBound

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section
variable {n : ℕ} {p : EndpointParameters} {Q : Finset (Fin n)} {F : Family n}

def TriangleLayer (Q : Finset (Fin n)) (F : Family n) (l : ℕ) :=
  ∃ W, W.card = 3 ∧ InitialIn W Q ∧
    F ∩ Q.powersetCard l = (Q.powersetCard l).filter fun A => 2 ≤ (A ∩ W).card

def StarLayer (Q : Finset (Fin n)) (F : Family n) (l : ℕ) :=
  ∃ W, W.card = 1 ∧ InitialIn W Q ∧
    F ∩ Q.powersetCard l = (Q.powersetCard l).filter (W ⊆ ·)

theorem initial_self (Q : Finset (Fin n)) : InitialIn Q Q :=
  ⟨Subset.rfl,fun _ _ _ h => ((mem_sdiff.mp h).2 (mem_sdiff.mp h).1).elim⟩

theorem large_local (hq : Q.card = p.q) (hf : F ⊆ Q.powerset)
    (hi : PairwiseIntersecting 1 F) (hm : IncreasingOn Q F) (hs : ShiftedIn Q F)
    (hd : 5 ≤ p.d) :
    localScore p Q F ≤ 2*p.l/(p.q : ℚ) ∧
    (localScore p Q F = 2*p.l/(p.q : ℚ) → p.P = 0 ∧ TriangleLayer Q F p.l) := by
  have hgap : p.l+1 < p.d := by
    by_cases h : p.d = 5
    · have := p.small h.le; omega
    have := (p.large (by omega)).2.1
    omega
  have h5 : 5 ≤ Q.card := by rw [hq,EndpointParameters.q]; omega
  obtain ⟨R,G,hr,hc,hg,hi',hm',hs',le,hfix⟩ :=
    reduce_to_five hgap hq (initial_self Q) h5 hf hi hm hs
  obtain ⟨le',he⟩ := five_bound hc hg hi' hm' hs' hd
  rw [hc,full_score hq hf hm] at le hfix
  refine ⟨le.trans le',fun h => ?_⟩
  have e := le'.antisymm (h.ge.trans le)
  obtain ⟨hp,W,hw,hw',hmodel⟩ := he e
  refine ⟨hp,W,hw,initial_trans hw' hr,?_⟩
  ext A
  by_cases ha : A ∈ Q.powersetCard p.l
  · obtain ⟨ha',hc'⟩ := mem_powersetCard.mp ha
    have h' := hfix (e.le.trans h.ge) A ha' hc'
    rw [inter_eq_left.mpr ha',hmodel _ inter_subset_right,inter_assoc,inter_eq_right.mpr hw'.1] at h'
    simp [ha,← h']
  simp [ha]

end
end FranklWangUniform.Local
