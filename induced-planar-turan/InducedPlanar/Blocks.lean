module

public import InducedPlanar.Separator
public import InducedPlanar.Dichotomy

@[expose] public section

open SimpleGraph Papers.arxiv_2604_25829
namespace PlanarTuran
variable {W : Type*} {F : SimpleGraph W} {C : ℕ}

/-- A bound on two-connected hosts of minimum degree three. -/
def CoreBound (F : SimpleGraph W) (C : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
    G.IsTopologicallyPlanar → G.IsVertexConnected 2 → (∀ v, 3 ≤ G.degree v) →
    G.IsInducedSubgraphFree F →
    Nat.card V ≤ C*(3*Nat.card V - 6 - G.edgeSet.ncard + 1) ∧
    G.edgeSet.ncard + 6 ≤ 3*Nat.card V

private theorem split {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 4 ≤ Nat.card V) (h2 : ¬ G.IsVertexConnected 2) (hd : ∀ v, 3 ≤ G.degree v)
    (ih : ∀ S : Set V, S.ncard < Nat.card V →
      C * (G.induce S).edgeSet.ncard ≤ (3*C-1)*(S.ncard-1)) :
    C * G.edgeSet.ncard ≤ (3*C-1)*(Nat.card V-1) := by
  classical
  have h3 : ¬ G.IsVertexConnected 3 := fun h => h2 (h.anti (by decide))
  obtain ⟨X,hx,hp',hc⟩ := smallCut hn h3
  have hnc := hp'
  simp only [Preconnected,not_forall] at hp'
  obtain ⟨u,v,huv⟩ := hp'
  let J := G.induce Xᶜ
  let A : Set V := {a | ∃ ha : a ∈ Xᶜ, J.Reachable u ⟨a,ha⟩}
  let S := X ∪ A
  let T := Aᶜ
  have ua : u.val ∈ A := ⟨u.property, Reachable.refl _⟩
  have va : v.val ∉ A := fun h => huv h.choose_spec
  have close (a b) (ha : a ∈ A) (hb : b ∉ X) (he : G.Adj a b) : b ∈ A := by
    obtain ⟨h,r⟩ := ha
    exact ⟨hb,r.trans (show J.Adj ⟨a,h⟩ ⟨b,hb⟩ from he).reachable⟩
  have hs : 4 ≤ S.ncard := four_le_ncard_of_closed_nbhd (Or.inr ua) (hd u.val)
    (fun b he => or_iff_not_imp_left.mpr fun hb => close _ _ ua hb he)
  have ht : 4 ≤ T.ncard := four_le_ncard_of_closed_nbhd va (hd v.val)
    (fun b he hb => va (close _ _ hb v.property he.symm))
  have hxT : X ⊆ T := fun _ h ha => ha.choose h
  have hcard : S.ncard + T.ncard = Nat.card V + X.ncard := by
    have eq : S.ncard = X.ncard + A.ncard :=
      Set.ncard_union_eq (Set.disjoint_left.mpr (fun _ h ha => hxT h ha))
    have eq' : A.ncard + T.ncard = Nat.card V := Set.ncard_add_ncard_compl A
    omega
  have hx1 : X.ncard ≠ 2 := fun he => h2 (hc he)
  have cov := edge_cover G S T 0 (by decide) (by simp) (by
    intro a b e
    by_cases ha : a ∈ A
    · exact .inl ⟨.inr ha,or_iff_not_imp_left.mpr fun hb => close a b ha hb e⟩
    by_cases hb : b ∈ A
    · exact .inl ⟨or_iff_not_imp_left.mpr (fun h => close b a hb h e.symm),.inr hb⟩
    exact .inr ⟨ha,hb⟩)
  apply le_trans (Nat.mul_le_mul_left C cov)
  rw [Nat.mul_add]
  apply le_trans (Nat.add_le_add (ih S (by omega)) (ih T (by omega)))
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem allHosts (pos : 0 < C) (core : CoreBound F C) (k : ℕ)
    {V : Type} [Finite V] {G : SimpleGraph V} (eq : Nat.card V = k)
    (hp : G.IsTopologicallyPlanar) (hf : G.IsInducedSubgraphFree F) :
    C * G.edgeSet.ncard ≤ (3*C-1)*(k-1) := by
  classical
  induction k using Nat.strong_induction_on generalizing V with
  | ind k ih =>
    let _ : Fintype V := Fintype.ofFinite V
    let _ : DecidableRel G.Adj := Classical.decRel _
    by_cases hs : k ≤ 1
    · have sub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp
        (by rw [← Nat.card_eq_fintype_card,eq]; exact hs)
      have hem : G.edgeSet = ∅ := edgeSet_eq_empty.mpr (bot_unique
        fun x y e => (e.ne (sub.elim x y)).elim)
      simp [hem]
    by_cases hd : ∃ v, G.degree v ≤ 2
    · obtain ⟨v,hv⟩ := hd
      have hcard : Nat.card ↥({v}ᶜ : Set V) = k - 1 := by
        rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton,eq]
      have h := ih (k-1) (by omega) hcard (hp.induce _) (hf.induce _)
      rw [edgeSet_ncard_delete_vertex G v,Nat.mul_add]
      have he : C * G.degree v ≤ 3*C-1 := by have := Nat.mul_le_mul_left C hv; omega
      apply le_trans (Nat.add_le_add h he)
      rw [← Nat.mul_succ,Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k-1)]
    push Not at hd
    rw [← eq]
    by_cases h2 : G.IsVertexConnected 2
    · obtain ⟨h,h'⟩ := core hp h2 hd hf
      have hh := Nat.mul_le_mul_left C h'
      rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub,Nat.mul_one,
        Nat.mul_left_comm C 3] at h
      rw [Nat.mul_add,Nat.mul_left_comm C 3] at hh
      rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]
      omega
    have hn : 4 ≤ Nat.card V := by
      obtain ⟨v⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card V by omega) |>.1
      have h := degree_lt_card_verts (G := G) v
      rw [← Nat.card_eq_fintype_card] at h
      have := hd v
      omega
    exact split hn h2 hd fun S hl => ih _ (by omega) (Nat.card_coe_set_eq S)
      (hp.induce S) (hf.induce S)

theorem gap_of_core (pos : 0 < C) (core : CoreBound F C) : Gap F := by
  refine ⟨C,pos,fun n => ?_⟩
  have le : inducedPlanarExtremalNumber n F ≤ (3*C-1)*n / C := by
    apply inducedPlanarExtremalNumber_le_iff.mpr
    intro G hp hf
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
    exact (allHosts pos core n (Nat.card_fin n) hp hf).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm _ C,Nat.sub_mul,Nat.one_mul,
    Nat.mul_assoc] at le
  rw [Nat.mul_left_comm C 3]
  have := Nat.mul_le_mul_right n pos
  rw [Nat.one_mul] at this
  omega
end PlanarTuran
