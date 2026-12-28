module

public import Joined.Tree.CappedMerger
public import Joined.Tree.DesignatedCappedCertificate

@[expose] public section

open Finset Window

namespace WindowTree

variable {m N n : ℕ}

/-- The completed designated test on a zero-start pool. -/
def designatedCompletedPool (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (π : OrderPair m N) (z : ℤ) : Row n :=
  chainPool (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
    (b*A.K) (b*A.g-R.card) z ∪ R

noncomputable def designatedCompletedCutoff (A : CompletedOrderData m N n) (R : Row n) (b : ℕ)
    (π : OrderPair m N) : ℤ := lastPassing (A.lo b) (A.hi b) (fun z => A.test b (designatedCompletedPool A R b π z))

set_option maxHeartbeats 1000000 in
/-- The repaired conditional greedy read is dominated by the actual
parent cutoff. The exceptional replacement is charged solely to the
failure to repair the parent's designated pool at its repair rank. -/
theorem designated_repair_dominates {r a b : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (R S : Row n) (hRS : Disjoint R S)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R∪S))
    (ha : 0 < a) (hb : 0 < b) (hclip : 20*A.L ≤ A.M) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (hR : 4*R.card ≤ a*A.g) (hS : 4*S.card ≤ b*A.g)
    (cap₁ cap₂ : AdjacentRankCap) (π : GreedyOrderPair m N) :
    let x := designatedCappedBlock A R a cap₁ π.1.1 π.2 0 0
    let y := designatedCappedBlock A S b cap₂ π.1.2 π.2
      (((a*A.K : ℕ) : ℤ)+x).toNat (((a*A.g-R.card : ℕ) : ℤ)-x).toNat
    let g := x+y
    let lo := A.lo (a+b)
    let hi := A.hi (a+b)
    let mid := A.mid (a+b)
    let P z := A.test (a+b) (designatedCompletedPool A (R∪S) (a+b) π.2 z)
    let c := designatedCompletedCutoff A (R∪S) (a+b) π.2
    g ∈ Icc lo hi ∧ c ∈ Icc lo hi ∧ (¬g ≤ mid ∨ P mid → g ≤ c) := by
  intro x y g lo hi mid P c
  have hcert := designated_capped_greedy_certificate A hD hd hsep R S hRS hfree ha hb hclip hab hba hrows
    hMK hMg hI hO hrg hR hS cap₁ cap₂ π
  change g ∈ Icc lo hi ∧ (P g ∨ g ≤ mid) at hcert
  have h₀ : lo ≤ hi := completed_clip_ordered A (a+b)
  have hc : c ∈ Icc lo hi := mem_Icc.mpr (lastPassing_bounds h₀ P)
  refine ⟨hcert.1,hc,?_⟩
  intro hg
  have hmid : mid ≤ hi := by
    change -((a+b : ℕ) : ℤ)*A.L ≤ ((a+b : ℕ) : ℤ)*A.L
    have h : 0 ≤ (((a+b : ℕ) : ℤ)*A.L) := by positivity
    linarith
  by_cases hlo : g = lo
  · exact hlo ▸ (mem_Icc.mp hc).1
  have hpos : lo < g := lt_of_le_of_ne (mem_Icc.mp hcert.1).1 (Ne.symm hlo)
  have hguard (z : ℤ) : z ∈ Ioc lo hi → P z → z ≤ c := by
    intro hz hp
    classical
    change z ≤ lastPassing lo hi P
    unfold lastPassing
    exact le_max' _ z (mem_insert_of_mem (mem_filter.mpr ⟨hz,hp⟩))
  rcases hcert.2 with hp | hg'
  · exact hguard g (mem_Ioc.mpr ⟨hpos,(mem_Icc.mp hcert.1).2⟩) hp
  · rcases hg with hn | hp
    · exact (hn hg').elim
    · exact hg'.trans (hguard mid (mem_Ioc.mpr ⟨hpos.trans_le hg',hmid⟩) hp)

end WindowTree
