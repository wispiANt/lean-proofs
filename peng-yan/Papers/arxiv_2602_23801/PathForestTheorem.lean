module

-- Modified for this edition. Kept the decreasing chains and rigidity argument.

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2602_23801.PathForestSurgery

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

namespace PathForest

/-! ### 1. Decreasing Reachable-Color Chains and Rigidity of Color-Maximal Path-Forests -/

section Rigidity
variable {V α : Type*} {G : SimpleGraph V} {t : ℕ}

/-- Decreasing-index reachable-color chain `L = [(s₀, x₀), …, (sₘ, xₘ)]` starting from color
`c` and terminating in `P.reachableColors χ 0`. -/
def IsValidChain (P : PathForest G t) (χ : G.EdgeLabeling α) :
    α → List (Fin t × V) → Prop
  | c, [] => c ∈ P.reachableColors χ 0
  | c, (s, x) :: L =>
    ∃ (hx : x ∉ P.startSet) (hadj : G.Adj (P.startPt s) x),
      c = P.predColor χ x hx ∧
      x ∈ coloredNeighbors G χ (P.reachableColors χ s.val) (P.startPt s) ∧
      IsValidChain P χ (χ ⟨s(P.startPt s, x), hadj⟩) L

lemma isValidChain_def (P : PathForest G t) (χ : G.EdgeLabeling α) (c : α)
    (L : List (Fin t × V)) :
    P.IsValidChain χ c L = match L with
      | [] => c ∈ P.reachableColors χ 0
      | (s, x) :: L =>
        ∃ (hx : x ∉ P.startSet) (hadj : G.Adj (P.startPt s) x),
          c = P.predColor χ x hx ∧
          x ∈ coloredNeighbors G χ (P.reachableColors χ s.val) (P.startPt s) ∧
          P.IsValidChain χ (χ ⟨s(P.startPt s, x), hadj⟩) L := by
  cases L <;> rfl

@[simp] theorem isValidChain_nil_iff (P : PathForest G t) (χ : G.EdgeLabeling α) (c : α) :
    P.IsValidChain χ c [] ↔ c ∈ P.reachableColors χ 0 := Iff.rfl

@[simp] theorem isValidChain_cons_iff (P : PathForest G t) (χ : G.EdgeLabeling α) (c : α)
    (s : Fin t) (x : V) (L : List (Fin t × V)) :
    P.IsValidChain χ c ((s, x) :: L) ↔
      ∃ (hx : x ∉ P.startSet) (hadj : G.Adj (P.startPt s) x),
        c = P.predColor χ x hx ∧
        x ∈ coloredNeighbors G χ (P.reachableColors χ s.val) (P.startPt s) ∧
        P.IsValidChain χ (χ ⟨s(P.startPt s, x), hadj⟩) L := Iff.rfl

/-- Every pair `(s, x)` in a valid chain has `x ∉ P.startSet`, `G.Adj (P.startPt s) x`, and
`x ∈ coloredNeighbors G χ (P.reachableColors χ s.val) (P.startPt s)`. -/
theorem isValidChain_notStart_and_adj {P : PathForest G t} {χ : G.EdgeLabeling α} :
    ∀ {c : α} {L : List (Fin t × V)}, IsValidChain P χ c L →
      ∀ p ∈ L, p.2 ∉ P.startSet ∧ G.Adj (P.startPt p.1) p.2 ∧
        p.2 ∈ coloredNeighbors G χ (P.reachableColors χ p.1.val) (P.startPt p.1)
  | _, [], _, p, hp => by simp at hp
  | _, (s, x) :: L, ⟨hx, hadj, _, hmem, hRest⟩, p, hp => by
    rw [List.mem_cons] at hp
    exact hp.elim (fun h ↦ h ▸ ⟨hx, hadj, hmem⟩) (isValidChain_notStart_and_adj hRest p)

/-- Either a valid chain is empty with `c ∈ P.reachableColors χ 0`, or some pair in `L` introduces
a color in `P.reachableColors χ 0`. -/
theorem isValidChain_exists_c0 {P : PathForest G t} {χ : G.EdgeLabeling α} :
    ∀ {c : α} {L : List (Fin t × V)}, IsValidChain P χ c L →
      (L = [] ∧ c ∈ P.reachableColors χ 0) ∨
      ∃ p ∈ L, ∃ hadj : G.Adj (P.startPt p.1) p.2,
        χ ⟨s(P.startPt p.1, p.2), hadj⟩ ∈ P.reachableColors χ 0
  | _, [], hc => .inl ⟨rfl, hc⟩
  | _, (s, x) :: L, ⟨_, hadj, _, _, hRest⟩ => by
    rcases isValidChain_exists_c0 hRest with ⟨rfl, hc0⟩ | ⟨p, hp, hadjP, hc0⟩
    · exact .inr ⟨(s, x), List.mem_cons_self, hadj, hc0⟩
    · exact .inr ⟨p, List.mem_cons_of_mem _ hp, hadjP, hc0⟩

/-- In a valid chain starting at `c`, every `P.predColor χ p.2` for `p ∈ L` equals either `c` or
an added start-edge color `χ ⟨s(P.startPt q.1, q.2), hadj⟩` for some `q ∈ L`. -/
theorem isValidChain_cover_predColor {P : PathForest G t} {χ : G.EdgeLabeling α} :
    ∀ {c : α} {L : List (Fin t × V)}, IsValidChain P χ c L →
      ∀ p ∈ L, ∀ hp : p.2 ∉ P.startSet,
        P.predColor χ p.2 hp = c ∨
          ∃ q ∈ L, ∃ hadj : G.Adj (P.startPt q.1) q.2,
            P.predColor χ p.2 hp = χ ⟨s(P.startPt q.1, q.2), hadj⟩
  | _, [], _, p, hpL, _ => by simp at hpL
  | _, (s, x) :: L, ⟨hx, hadj, hcEq, _, hRest⟩, p, hpL, hp => by
    rcases List.mem_cons.mp hpL with rfl | hpRest
    · exact .inl ((P.predColor_congr χ hp hx rfl).trans hcEq.symm)
    · exact (isValidChain_cover_predColor hRest p hpRest hp).elim
        (fun hHead ↦ .inr ⟨(s, x), List.mem_cons_self, hadj, hHead⟩)
        (fun ⟨q, hq, hadjQ, hEqQ⟩ ↦ .inr ⟨q, List.mem_cons_of_mem _ hq, hadjQ, hEqQ⟩)

private lemma suffix_of_mem_isValidChain {P : PathForest G t} {χ : G.EdgeLabeling α}
    {x₀ : V} (hx₀ : x₀ ∉ P.startSet) :
    ∀ {c' : α} {L : List (Fin t × V)}, IsValidChain P χ c' L → x₀ ∈ L.map Prod.snd →
      ∃ L' : List (Fin t × V), L' <:+ L ∧ IsValidChain P χ (P.predColor χ x₀ hx₀) L'
  | _, [], _, hIn => by simp at hIn
  | _, (s₁, x₁) :: L, ⟨hx₁, hadj₁, _, hmem₁, hRest⟩, hIn => by
    rw [List.map_cons, List.mem_cons] at hIn
    rcases hIn with rfl | hInRest
    · exact ⟨(s₁, x₀) :: L, List.suffix_refl _,
        hx₁, hadj₁, P.predColor_congr χ hx₀ hx₁ rfl, hmem₁, hRest⟩
    · obtain ⟨L', hSuf, hV⟩ := suffix_of_mem_isValidChain hx₀ hRest hInRest
      exact ⟨L', hSuf.trans (List.suffix_cons _ _), hV⟩

/-- Every color `c ∈ P.reachableColors χ k` (`k ≤ t`) is witnessed by a valid chain with
strictly decreasing path indices below `k` and pairwise distinct non-start vertices. -/
theorem exists_isValidChain_nodup (P : PathForest G t) (χ : G.EdgeLabeling α) :
    ∀ {k : ℕ} {c : α}, k ≤ t → c ∈ P.reachableColors χ k →
      ∃ L : List (Fin t × V), IsValidChain P χ c L ∧
        L.Pairwise (fun a b ↦ b.1 < a.1) ∧ (∀ p ∈ L, p.1.val < k) ∧ (L.map Prod.snd).Nodup
  | 0, c, _, hc => ⟨[], hc, List.Pairwise.nil, by simp, List.nodup_nil⟩
  | k + 1, c, hk, hc => by
    classical
    have hkt : k < t := Nat.lt_of_succ_le hk
    rw [P.reachableColors_succ_of_lt χ hkt] at hc
    rcases hc with hc_prev | ⟨x₀, hx₀, rfl⟩
    · obtain ⟨L, hV, hP, hLt, hN⟩ := exists_isValidChain_nodup P χ hkt.le hc_prev
      exact ⟨L, hV, hP, fun p hp ↦ (hLt p hp).trans (Nat.lt_succ_self k), hN⟩
    · obtain ⟨hadj₀, hc₀⟩ := mem_coloredNeighbors_iff.mp hx₀.1
      obtain ⟨L, hV, hP, hLt, hN⟩ := exists_isValidChain_nodup P χ hkt.le hc₀
      by_cases hIn : x₀ ∈ L.map Prod.snd
      · obtain ⟨L', hSuf, hV'⟩ := suffix_of_mem_isValidChain hx₀.2 hV hIn
        exact ⟨L', hV', hP.sublist hSuf.sublist,
          fun p hp ↦ (hLt p (hSuf.sublist.subset hp)).trans (Nat.lt_succ_self k),
          hN.sublist (hSuf.sublist.map _)⟩
      · refine ⟨(⟨k, hkt⟩, x₀) :: L, ⟨hx₀.2, hadj₀, rfl, hx₀.1, hV⟩,
          List.pairwise_cons.mpr ⟨fun p hp ↦ hLt p hp, hP⟩, fun p hp ↦ ?_,
          List.nodup_cons.mpr ⟨hIn, hN⟩⟩
        exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ Nat.lt_succ_self k)
          (fun hp' ↦ (hLt p hp').trans (Nat.lt_succ_self k))

/-- Forest surgery subgraph induced by a list `L : List (Fin t × V)` of `(startIdx, vertex)`
replacements. -/
def listSurgerySubgraph (P : PathForest G t) (L : List (Fin t × V))
    (hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2) : G.Subgraph :=
  P.surgerySubgraph (fun ℓ ↦ (L.get ℓ).1) (fun ℓ ↦ (L.get ℓ).2) hAdj

lemma listSurgerySubgraph_def (P : PathForest G t) (L : List (Fin t × V))
    (hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2) :
    P.listSurgerySubgraph L hAdj =
      P.surgerySubgraph (fun ℓ ↦ (L.get ℓ).1) (fun ℓ ↦ (L.get ℓ).2) hAdj := (rfl)

@[simp] theorem listSurgerySubgraph_verts (P : PathForest G t) (L : List (Fin t × V))
    (hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2) :
    (P.listSurgerySubgraph L hAdj).verts = Set.univ :=
  P.surgerySubgraph_verts _ _ hAdj

@[simp, grind =] theorem listSurgerySubgraph_adj (P : PathForest G t) (L : List (Fin t × V))
    (hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2) (u v : V) :
    (P.listSurgerySubgraph L hAdj).Adj u v ↔
      (P.toSubgraph.Adj u v ∧ ∀ ℓ : Fin L.length, s(u, v) ≠ P.predEdge (L.get ℓ).2) ∨
        ∃ ℓ : Fin L.length, s(u, v) = s(P.startPt (L.get ℓ).1, (L.get ℓ).2) :=
  P.surgerySubgraph_adj _ _ hAdj u v

theorem mem_edgeSet_listSurgerySubgraph (P : PathForest G t) (L : List (Fin t × V))
    (hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2) (e : Sym2 V) :
    e ∈ (P.listSurgerySubgraph L hAdj).edgeSet ↔
      (e ∈ P.toSubgraph.edgeSet ∧ ∀ ℓ : Fin L.length, e ≠ P.predEdge (L.get ℓ).2) ∨
        ∃ ℓ : Fin L.length, e = s(P.startPt (L.get ℓ).1, (L.get ℓ).2) :=
  P.mem_edgeSet_surgerySubgraph _ _ hAdj e

/-- A chain satisfying `L.Pairwise (fun a b ↦ b.1 < a.1)` has strictly decreasing first
coordinates. -/
theorem strictAnti_get_fst {L : List (Fin t × V)}
    (hP : L.Pairwise (fun a b ↦ b.1 < a.1)) :
    StrictAnti (fun ℓ : Fin L.length ↦ (L.get ℓ).1) :=
  fun _ _ hab ↦ List.pairwise_iff_get.mp hP _ _ hab

/-- A chain with `(L.map Prod.snd).Nodup` has injective second coordinates. -/
theorem injective_get_snd {L : List (Fin t × V)} (hN : (L.map Prod.snd).Nodup) :
    Function.Injective (fun ℓ : Fin L.length ↦ (L.get ℓ).2) := fun a b hab ↦ by
  have hInj := List.nodup_iff_injective_get.mp hN
  have hEq : (L.map Prod.snd).get (a.cast (List.length_map _).symm) =
      (L.map Prod.snd).get (b.cast (List.length_map _).symm) := by simpa using hab
  have hval : a.val = b.val := by simpa using congrArg Fin.val (hInj hEq)
  exact Fin.ext hval

/-- **Rigidity of color-maximal path-forests**: if `P : PathForest G t` maximizes
`subgraphColorCount · χ` over all `t`-component spanning linear forests of `G` under an edge
labeling `χ`, then every reachable non-start neighbor
`x ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet` has a
globally unique predecessor color `P.predColor χ x` among all non-start vertices of `P`. -/
theorem predColor_ne_of_isColorMaximal [Finite V] {χ : G.EdgeLabeling α}
    (P : PathForest G t)
    (hmax : ∀ F : G.Subgraph, IsSpanningLinearForest F →
      Nat.card F.coe.ConnectedComponent = t →
      subgraphColorCount F χ ≤ subgraphColorCount P.toSubgraph χ)
    (i : Fin t) {x y : V}
    (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet)
    (hy : y ∉ P.startSet) (hne : y ≠ x) :
    P.predColor χ x hx.2 ≠ P.predColor χ y hy := by
  suffices ∀ (k : ℕ) (i : Fin t), i.val = k → ∀ {x y : V}
      (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet)
      (hy : y ∉ P.startSet), y ≠ x → P.predColor χ x hx.2 ≠ P.predColor χ y hy from
    this i.val i rfl hx hy hne
  intro k; induction k using Nat.strongRecOn with | ind k ih =>
  rintro i rfl x y hx hy hne hEq
  obtain ⟨hadj_x, hc_x⟩ := mem_coloredNeighbors_iff.mp hx.1
  obtain ⟨L, hV, hP, hLt, hN⟩ := P.exists_isValidChain_nodup χ i.isLt.le hc_x
  have hx_not_L : x ∉ L.map Prod.snd := fun hxL ↦ by
    obtain ⟨p, hpL, hpEq⟩ := List.mem_map.mp hxL
    obtain ⟨hpNS, _, hpMem⟩ := isValidChain_notStart_and_adj hV p hpL
    exact ih p.1.val (hLt p hpL) p.1 rfl ⟨hpMem, hpNS⟩ hy (fun h ↦ hne (h.trans hpEq))
      ((P.predColor_congr χ hpNS hx.2 hpEq).trans hEq)
  have hy_not_L : y ∉ L.map Prod.snd := fun hyL ↦ by
    obtain ⟨p, hpL, hpEq⟩ := List.mem_map.mp hyL
    obtain ⟨hpNS, _, hpMem⟩ := isValidChain_notStart_and_adj hV p hpL
    exact ih p.1.val (hLt p hpL) p.1 rfl ⟨hpMem, hpNS⟩ hx.2 (fun h ↦ hne (hpEq.symm.trans h.symm))
      ((P.predColor_congr χ hpNS hy hpEq).trans hEq.symm)
  let L' : List (Fin t × V) := (i, x) :: L
  have hV' : IsValidChain P χ (P.predColor χ x hx.2) L' := ⟨hx.2, hadj_x, rfl, hx.1, hV⟩
  have hP' : L'.Pairwise (fun a b ↦ b.1 < a.1) :=
    List.pairwise_cons.mpr ⟨fun p hp ↦ hLt p hp, hP⟩
  have hN' : (L'.map Prod.snd).Nodup := List.nodup_cons.mpr ⟨hx_not_L, hN⟩
  have hNS' : ∀ ℓ : Fin L'.length, (L'.get ℓ).2 ∉ P.startSet := fun ℓ ↦
    (isValidChain_notStart_and_adj hV' _ (L'.get_mem ℓ)).1
  have hAdj' : ∀ ℓ : Fin L'.length, G.Adj (P.startPt (L'.get ℓ).1) (L'.get ℓ).2 := fun ℓ ↦
    (isValidChain_notStart_and_adj hV' _ (L'.get_mem ℓ)).2.1
  let F₁ := P.listSurgerySubgraph L' hAdj'
  have hsInj := (strictAnti_get_fst hP').injective
  have hxInj := injective_get_snd hN'
  have hF₁_slf : IsSpanningLinearForest F₁ :=
    P.isSpanningLinearForest_surgerySubgraph hsInj hxInj hNS' hAdj'
  have hF₁_comp : Nat.card F₁.coe.ConnectedComponent = t :=
    P.card_connectedComponent_surgerySubgraph hsInj hxInj hNS' hAdj'
  have hAddMem : ∀ p ∈ L', ∀ hadj : G.Adj (P.startPt p.1) p.2,
      χ ⟨s(P.startPt p.1, p.2), hadj⟩ ∈ subgraphColorSet F₁ χ := fun p hp hadj ↦ by
    obtain ⟨ℓ, rfl⟩ := List.get_of_mem hp
    exact mem_subgraphColorSet_iff.mpr ⟨⟨s(P.startPt (L'.get ℓ).1, (L'.get ℓ).2), hadj⟩,
      (P.mem_edgeSet_listSurgerySubgraph L' hAdj' _).mpr (.inr ⟨ℓ, rfl⟩), rfl⟩
  have hy_not_L' : ∀ ℓ : Fin L'.length, (L'.get ℓ).2 ≠ y := fun ℓ hEqY ↦
    (List.mem_cons.mp (hEqY ▸ List.mem_map_of_mem (L'.get_mem ℓ) : y ∈ L'.map Prod.snd)).elim
      hne hy_not_L
  have hSubColor : subgraphColorSet P.toSubgraph χ ⊆ subgraphColorSet F₁ χ := by
    classical
    intro c hc; obtain ⟨z, hz, rfl⟩ := (P.mem_subgraphColorSet_toSubgraph_iff χ).mp hc
    by_cases hzMem : z ∈ L'.map Prod.snd
    · obtain ⟨p, hpL', hpEq⟩ := List.mem_map.mp hzMem
      have hpNS : p.2 ∉ P.startSet := hpEq.symm ▸ hz
      rw [P.predColor_congr χ hz hpNS hpEq.symm]
      rcases isValidChain_cover_predColor hV' p hpL' hpNS with hHead | ⟨q, hq, hadjQ, hEqQ⟩
      · rw [hHead, hEq]
        exact mem_subgraphColorSet_iff.mpr ⟨⟨P.predEdge y, P.predEdge_mem_graph_edgeSet hy⟩,
          (P.mem_edgeSet_listSurgerySubgraph L' hAdj' _).mpr (.inl ⟨P.predEdge_mem_edgeSet hy,
            fun ℓ hpe ↦ hy_not_L' ℓ (P.predEdge_eq_imp (hNS' ℓ) hy hpe.symm)⟩),
          (P.predColor_def χ y hy).symm⟩
      · rw [hEqQ]; exact hAddMem q hq hadjQ
    · exact mem_subgraphColorSet_iff.mpr ⟨⟨P.predEdge z, P.predEdge_mem_graph_edgeSet hz⟩,
        (P.mem_edgeSet_listSurgerySubgraph L' hAdj' _).mpr (.inl ⟨P.predEdge_mem_edgeSet hz,
          fun ℓ hpe ↦ hzMem (P.predEdge_eq_imp (hNS' ℓ) hz hpe.symm ▸
            List.mem_map_of_mem (L'.get_mem ℓ))⟩),
        (P.predColor_def χ z hz).symm⟩
  obtain ⟨pLast, hpLast, hadjLast, hc0Last⟩ :
      ∃ p ∈ L', ∃ hadj : G.Adj (P.startPt p.1) p.2,
        χ ⟨s(P.startPt p.1, p.2), hadj⟩ ∈ P.reachableColors χ 0 :=
    (isValidChain_exists_c0 hV').elim (fun ⟨hNil, _⟩ ↦ absurd hNil (List.cons_ne_nil _ _)) id
  rw [P.reachableColors_zero] at hc0Last
  have hStrict : subgraphColorSet P.toSubgraph χ ⊂ subgraphColorSet F₁ χ :=
    lt_of_le_of_ne hSubColor fun hEqSet ↦ hc0Last.2 (hEqSet ▸ hAddMem pLast hpLast hadjLast)
  have hLtCol := subgraphColorCount_lt_of_ssubset χ hStrict
  have hLeCol := hmax F₁ hF₁_slf hF₁_comp; omega

/-- Specialization of `predColor_ne_of_isColorMaximal` under proper edge coloring and the
color-count upper-bound assumption `(subgraphColorCount P.toSubgraph χ : ℝ) < (c - δ) * |V|`. -/
theorem predColor_ne_of_isColorMaximal_of_lt [Fintype V] {χ : G.EdgeLabeling α}
    (P : PathForest G t)
    (hmax : ∀ F : G.Subgraph, IsSpanningLinearForest F →
      Nat.card F.coe.ConnectedComponent = t →
      subgraphColorCount F χ ≤ subgraphColorCount P.toSubgraph χ)
    {c δ : ℝ} (i : Fin t) {x y : V}
    (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet)
    (hy : y ∉ P.startSet) (hne : y ≠ x) :
    G.IsProperEdgeColoring χ →
      (subgraphColorCount P.toSubgraph χ : ℝ) < (c - δ) * (Fintype.card V : ℝ) →
      P.predColor χ x hx.2 ≠ P.predColor χ y hy :=
  fun _ _ ↦ P.predColor_ne_of_isColorMaximal hmax i hx hy hne

end Rigidity

end PathForest
end Papers.arxiv_2602_23801
