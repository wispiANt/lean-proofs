module
public import West.StallBounds
public import West.StallGE
public import West.StallSum
public import West.Minimal

/-! # Stalling in an intermediate shadow -/

public section
namespace Papers.arxiv_2606_16921
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

namespace Stall
variable {V : Type*} [Fintype V] {H : Hypergraph V} {x : V} {G : SimpleGraph V}
  {f : Set V → ℝ} {X : Finset V}

lemma short_one (P : Partial H x G) (hs : IsSpanning H) (hf : IsExactFracEdgeCover H f)
    (ha : (cut G).card = 1) (hl : (small x (Comps G)).card = 1) :
    shorts H f x (Comps G) = 1 := by
  classical
  obtain ⟨K,hk⟩ := Finset.card_eq_one.mp hl
  have hm : K ∈ small x (Comps G) := by rw [hk]; exact Finset.mem_singleton_self _
  obtain ⟨hK,hc,_⟩ := Finset.mem_filter.mp hm
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hc
  rw [shorts,hk,Finset.sum_singleton,Finset.sum_singleton,lowWeightAt_def,
    ← hf.2 v (hs ▸ Set.mem_univ v),vertexCoverWeight_def]
  congr 1
  ext e
  simp only [Finset.mem_filter]
  refine ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun ⟨he,hv⟩ ↦ ⟨he,?_,hv⟩⟩
  have hr := (P.rank e (mem_edgeFinset.mp he)).2
  have hn := Set.ncard_inter_add_ncard_sdiff_eq_ncard e (({v} : Finset V) : Set V)
  have hi : (e ∩ (({v} : Finset V) : Set V)).ncard = 1 := by
    rw [Finset.coe_singleton,Set.inter_singleton_of_mem hv, Set.ncard_singleton]
  by_contra! hh
  have ht := confined P (mem_edgeFinset.mp he) hK ⟨v,hv,Finset.mem_singleton_self _⟩
    (Or.inl (by omega))
  have hc := Set.ncard_le_ncard (ht.trans Set.inter_subset_right)
  rw [Set.ncard_coe_finset] at hc
  omega

lemma short_disjoint (P : Partial H x G) (hf : IsExactFracEdgeCover H f)
    (hp : penalty H f < 1) (hX : X ∈ Comps G) (hx : x ∈ X) (hbig : X.card ≠ 1)
    (hl : (small x (Comps G)).card = 1) :
    lowWeightAt H f x + shorts H f x (Comps G) < 3 / 2 := by
  classical
  obtain ⟨K,hk⟩ := Finset.card_eq_one.mp hl
  have hm : K ∈ small x (Comps G) := by rw [hk]; exact Finset.mem_singleton_self _
  obtain ⟨hK,hc,_⟩ := Finset.mem_filter.mp hm
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hc
  rw [shorts,hk,Finset.sum_singleton,Finset.sum_singleton,short_eq,short_eq,
    ← Finset.sum_add_distrib]
  refine lt_of_le_of_lt (b := 3/2*penalty H f) ?_ (by linarith)
  rw [penalty,Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  rw [← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hf.1 e (mem_edgeFinset.mp he))
  have hh : x ∈ e → v ∉ e := fun hxe hve ↦
    (cross P (mem_edgeFinset.mp he) hX hK (by rintro rfl; simp at hbig)
      ⟨x,hxe,hx⟩ ⟨v,hve,Finset.mem_singleton_self _⟩).2.1 hxe
  unfold inc cost
  split_ifs <;> norm_num
  all_goals grind

lemma short_range {W : Type*} [Finite W] {H : Hypergraph W} {f : Set W → ℝ}
    (hs : IsSpanning H) (hf : IsExactFracEdgeCover H f) (x : W) :
    0 ≤ lowWeightAt H f x ∧ lowWeightAt H f x ≤ 1 := by
  classical
  rw [lowWeightAt_def]
  refine ⟨Finset.sum_nonneg fun e he ↦ hf.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1),?_⟩
  rw [← hf.2 x (hs ▸ Set.mem_univ x),vertexCoverWeight_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_)
    fun e he _ ↦ hf.1 e (mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2.2⟩

lemma structure_of_stop (P : Partial H x G) (hs : IsSpanning H)
    (hfc : (shadowGraph H).IsFactorCritical)
    (hf : IsExactFracEdgeCover H f) (hp : penalty H f < 1)
    (hm : ∀ v, lowWeightAt H f v ≤ lowWeightAt H f x)
    (hr : (cut G).card + 1 = (Comps G).card) (ha : 1 ≤ (cut G).card)
    (hh : ∀ K ∈ Comps G, westIsHighComp H f K) :
    (cut G).card = 2 ∧ (small x (Comps G)).card = 2 ∧ lowWeightAt H f x < 1 := by
  classical
  have hc := counts x (Comps G)
  have hr' : ((cut G).card : ℝ) + 1 = (Comps G).card := by exact_mod_cast hr
  have hb := short_range hs hf x
  have hu := shorts_le hm (Comps G)
  have hbud := fun {c d g : ℝ} (R : Rates G x (Comps G) c d g) ↦
    budget P hs hf hp hh (Finset.Subset.refl _) R
  by_cases hx : {x} ∈ Comps G
  · rw [ite_eq_left hx] at hc
    have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
    push_cast at hc'
    exfalso
    apply single (h := (big (Comps G)).card) hu hb.2
    · have h := hbud (c := 2) (d := 2) (g := 2) (by
        constructor <;> norm_num
        intro K hK hxK
        exact (Finset.disjoint_left.mp (apart (Finset.mem_filter.mp hK).1 hx
          (by rintro rfl; exact (Finset.mem_filter.mp hK).2 (Finset.card_singleton _)))
          hxK (Finset.mem_singleton_self _)).elim)
      linarith
    · intro hz
      have h := hbud (c := 1) (d := -1) (g := 3) (by
        constructor <;> norm_num
        intro K hK hxK
        exact (Finset.disjoint_left.mp (apart (Finset.mem_filter.mp hK).1 hx
          (by rintro rfl; exact (Finset.mem_filter.mp hK).2 (Finset.card_singleton _)))
          hxK (Finset.mem_singleton_self _)).elim)
      rw [hz,Nat.cast_zero] at hu hc'
      linarith
  rw [ite_eq_right hx,add_zero] at hc
  have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
  push_cast at hc'
  have htwo : 2 ≤ (big (Comps G)).card + (small x (Comps G)).card := by omega
  suffices (big (Comps G)).card = 1 ∧ (small x (Comps G)).card = 2 ∧
      lowWeightAt H f x < 1 from ⟨by omega,this.2⟩
  by_cases hex : ∃ K ∈ big (Comps G), x ∈ K
  · obtain ⟨X,hX,hxX⟩ := hex
    obtain ⟨hX',hXl⟩ := Finset.mem_filter.mp hX
    have hpos := Finset.card_pos.mpr (show (big (Comps G)).Nonempty from ⟨X,hX⟩)
    apply large hpos htwo _ hu hb.2 hb.1
    · have h := hbud (c := 3/2) (d := 1) (g := 4) (by constructor <;> norm_num [hx])
      linarith
    · have h := hbud (c := 3) (d := 4) (g := 1) (by constructor <;> norm_num [hx])
      linarith
    · intro hl
      let F := (Comps G).erase X
      have hsm : small x F = small x (Comps G) := by
        ext K
        simp only [small,F,Finset.mem_filter,Finset.mem_erase]
        grind
      have hbF : big F = (big (Comps G)).erase X := by
        ext K
        simp only [big,F,Finset.mem_filter,Finset.mem_erase]
        tauto
      have hR : Rates G x F 1 2 2 := by
        refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,by norm_num [hsm,hl]⟩
        · exact fun _ _ haX ↦ (not_cut hX' hxX haX).elim
        · simp [F,hx]
        · intro K hK hxK
          obtain ⟨hn,hk⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hK).1
          exact (Finset.disjoint_left.mp (apart hk hX' hn) hxK hxX).elim
      have h := budget P hs hf hp hh (Finset.erase_subset X (Comps G)) hR
      rw [hbF,show shorts H f x F = shorts H f x (Comps G) by rw [shorts,shorts,hsm]] at h
      have he := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_erase_add_one hX)
      have he' := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_erase_add_one hX')
      push_cast at he he'
      linarith
    · exact short_disjoint P hf hp hX' hxX hXl
    · intro hl hs'
      exact short_one P hs hf (by omega) hs'
    · intro hl
      obtain ⟨K,hK⟩ := Finset.card_pos.mp
        (show 0 < ((big (Comps G)).erase X).card by
          have := Finset.card_erase_add_one hX
          omega)
      obtain ⟨hn,hk⟩ := Finset.mem_erase.mp hK
      obtain ⟨hk',hl'⟩ := Finset.mem_filter.mp hk
      have := closed_cut P hfc ha hk' hl' (Finset.disjoint_right.mp (apart hk' hX' hn) hxX)
      omega
  · push Not at hex
    apply outside htwo _ hu hb.2
    · have h := hbud (c := 1) (d := 0) (g := 3) (by
        constructor <;> norm_num [hx]
        exact hex)
      linarith
    · have h := hbud (c := 4) (d := 6) (g := 0) (by constructor <;> norm_num [hx])
      linarith
    · intro hz
      have h := hbud (c := 2) (d := 4) (g := 2) (by
        constructor <;> norm_num [hx,Finset.card_eq_zero.mp hz])
      linarith
    · intro hl
      obtain ⟨K,hK⟩ := Finset.card_pos.mp hl
      obtain ⟨hk,hl'⟩ := Finset.mem_filter.mp hK
      have := closed_cut P hfc ha hk hl' (hex K hK)
      omega

end Stall

open Classical in
theorem west_stall {V : Type*} [Fintype V] {H : Hypergraph V}
    (hmin : IsMinimalWestCounterexample H) {f : Set V → ℝ}
    (hf_exact : IsExactFracEdgeCover H f) (hf_low : penalty H f < 1)
    {x : V} (hx_max : ∀ v : V, lowWeightAt H f v ≤ lowWeightAt H f x)
    {G : SimpleGraph V} (hG_ge : initialShadowGraph H x ≤ G)
    (hAr : (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card)
    (hA_ge1 : 1 ≤ (G.gallaiEdmondsA Finset.univ).card)
    (hhigh : ∀ K ∈ G.gallaiEdmondsComps Finset.univ, westIsHighComp H f K)
    (hstall : ∀ K ∈ G.gallaiEdmondsComps Finset.univ, 3 ≤ K.card → x ∉ K →
      ∀ u ∈ K, ∀ w, {u,w} ∈ E(H) → w ∉ K → G.Adj u w) :
    ∃ y z a b : V, y ≠ z ∧ x ≠ y ∧ x ≠ z ∧ {y} ∈ G.gallaiEdmondsComps Finset.univ ∧
      {z} ∈ G.gallaiEdmondsComps Finset.univ ∧ a ≠ b ∧ G.gallaiEdmondsA Finset.univ = {a,b} ∧
      lowWeightAt H f x < 1 := by
  classical
  obtain ⟨ha,hs,hb⟩ := Stall.structure_of_stop ⟨hmin.1.2.2.1,hG_ge,hstall⟩
    hmin.1.1 hmin.1.2.2.2.1 hf_exact hf_low hx_max hAr hA_ge1 hhigh
  obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp ha
  obtain ⟨K,L,hne,hKL⟩ := Finset.card_eq_two.mp hs
  have hK : K ∈ Stall.small x (Stall.Comps G) := by rw [hKL]; exact Finset.mem_insert_self _ _
  have hL : L ∈ Stall.small x (Stall.Comps G) := by
    rw [hKL]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨hk,hk1,hxk⟩ := Finset.mem_filter.mp hK
  obtain ⟨hl,hl1,hxl⟩ := Finset.mem_filter.mp hL
  obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp hk1
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp hl1
  exact ⟨y,z,a,b,fun h ↦ hne (h ▸ rfl),fun h ↦ hxk (Finset.mem_singleton.mpr h),
    fun h ↦ hxl (Finset.mem_singleton.mpr h),hk,hl,hab,heq,hb⟩

end Papers.arxiv_2606_16921
