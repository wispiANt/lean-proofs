module

public import InducedPlanar.Blocks
public import InducedPlanar.Corners

@[expose] public section

open SimpleGraph Papers.arxiv_2604_25829
namespace PlanarTuran
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def deficit (G : SimpleGraph V) := 3*Nat.card V - 6 - G.edgeSet.ncard

private theorem sumBound {b : V → ℕ} {B : ℕ}
    (hs : (∑ u, b u) ≤ 4 * deficit G)
    (hd : ∀ u, G.degree u ≤ (b u + 1)*B) (T : Finset V) :
    ∑ u ∈ T, G.degree u ≤ B*T.card + B*(4*deficit G) := by
  have h := Finset.sum_le_sum (s := T) (fun v _ => hd v)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one,
    Nat.mul_comm _ B,Nat.add_comm _ T.card,Nat.mul_add] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans hs)) _)

theorem path_gap (k : ℕ) (_hk : 5 ≤ k) : Gap (pathGraph k) := by
  let B := runBound k + 1
  apply gap_of_core (C := (B+2)^k * (1+B*4)) (by positivity)
  intro V _ G _ hp h2 hd hf
  obtain ⟨b,hs,hd',_⟩ := corners hp h2 hd (k := k) (fun _ S _ => hf.induce S)
  refine ⟨?_,by omega⟩
  obtain ⟨a⟩ := (h2.connected (by decide)).nonempty
  have h := balls (G := G) (k := k) {a} B (B*(4*deficit G))
    (sumBound (b := b) (by unfold deficit; omega) hd') (by
      intro x
      obtain ⟨p,hl⟩ := shortWalk hf (h2.preconnected (by decide) x a)
      exact ⟨a,by simp,p,by omega⟩)
  apply h.trans
  rw [Finset.card_singleton,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  change 1 + B * (4 * deficit G) ≤ (1+B*4)*(deficit G+1)
  rw [Nat.add_mul 1 (B*4),Nat.one_mul,Nat.mul_assoc B,Nat.mul_add 4,Nat.mul_add B]
  omega

/-- In the absence of either fan, clean vertices of degree at least six
must have degree six and cannot surround another such vertex. -/
def High (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  6 ≤ G.degree u ∧ CycleAt G u (G.degree u)

theorem fan_bound (link : LinkFree G 5)
    (hp : G.IsTopologicallyPlanar) (h2 : G.IsVertexConnected 2)
    (hd : ∀ v, 3 ≤ G.degree v)
    (six : ∀ u, High G u → G.degree u ≤ 6)
    (low : ∀ u, High G u → ∃ v, G.Adj u v ∧ ¬High G v) :
    let B := runBound 5 + 1
    Nat.card V ≤ (B+2) * (14+(2*B+1)*4+B*4) * (deficit G + 1) ∧
    G.edgeSet.ncard + 6 ≤ 3*Nat.card V := by
  classical
  intro B
  obtain ⟨b,hs,hd',hc⟩ := corners hp h2 hd link
  refine ⟨?_,by omega⟩
  have bs : (∑ u, b u) ≤ 4 * deficit G := by unfold deficit; omega
  let S := Finset.univ.filter fun u => ¬High G u
  have localSum (u : V) : G.degree u + (if u ∈ S then 1 else 0) ≤ 6+(2*B+1)*b u := by
    by_cases h : b u = 0
    · by_cases h' : High G u
      · have := six u h'
        simp [S,h',h,this]
      have hh : ¬6 ≤ G.degree u := fun hh => h' ⟨hh,hc u h⟩
      split <;> omega
    have hh : G.degree u ≤ (b u + 1)*B := hd' u
    have le : B ≤ B*b u := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul,Nat.mul_comm (b u),Nat.one_mul] at hh
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    split <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => localSum v)
  rw [Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges,← Set.ncard_coe_finset G.edgeFinset,G.coe_edgeFinset,
    Finset.sum_boole,Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    smul_eq_mul,← Finset.mul_sum] at hsum
  simp only [Nat.cast_id] at hsum
  have ss : S.card ≤ 12 + 2*deficit G + (2*B+1)*(4*deficit G) := by
    have := Nat.mul_le_mul_left (2*B+1) bs
    unfold deficit at *
    omega
  have h := balls (G := G) (k := 1) S B (B*(4*deficit G)) (sumBound bs hd') (by
    intro x
    by_cases hx : High G x
    · obtain ⟨y,e,hy⟩ := low x hx
      exact ⟨y,by simp [S,hy],e.toWalk,by simp⟩
    exact ⟨x,by simp [S,hx],.nil,by simp⟩)
  apply h.trans
  rw [pow_one,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul (14+_) (B*4),Nat.add_mul 14,Nat.mul_assoc (2*B+1),Nat.mul_assoc B,
    Nat.mul_add 4,Nat.mul_add (2*B+1),Nat.mul_add B,Nat.mul_add 14]
  omega

end PlanarTuran
