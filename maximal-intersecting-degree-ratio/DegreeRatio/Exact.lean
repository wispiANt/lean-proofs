module

public import DegreeRatio.Disproof

@[expose] public section

/-! For fixed `r ≥ 4` the excess is constant from `n = 2r^(r+1)` on. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Nat
namespace DegreeRatio

/-! ### Layers that only look at a fixed finite part of the ground set -/

section Candidate
variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

/-- Look only at the trace on `X`. -/
def lift (P : Finset X → Prop) (S : Finset (X ⊕ R)) : Prop := P S.toLeft

/-- A finite pattern of rank `k+1` with members of size at least `k`, and at least one of size `k`. -/
structure Cand (P : Finset X → Prop) (k : ℕ) : Prop where
  mono : ∀ S T, S ⊆ T → P S → P T
  inter : ∀ S T, P S → P T → (S ∩ T).Nonempty
  max : ∀ S, S.card ≤ k + 1 → ¬ P S → ∃ T, P T ∧ T.card ≤ k + 1 ∧ Disjoint T S
  ge : ∀ S, P S → k ≤ S.card
  core : ∃ S, P S ∧ S.card = k

variable {P : Finset X → Prop} {k : ℕ}

lemma Cand.admissible (h : Cand P k) (hn : 2 * (k + 1) ≤ Fintype.card (X ⊕ R)) :
    Admissible (k + 1) (layer (k + 1) (lift P : Finset (X ⊕ R) → Prop)) := by
  refine layer_admissible hn (fun S T hST => h.mono _ _ (toLeft_subset_toLeft hST)) ?_ ?_ ?_
  · intro S T _ _ hS hT
    obtain ⟨x, hx⟩ := h.inter _ _ hS hT
    rw [mem_inter, mem_toLeft, mem_toLeft] at hx
    exact ⟨_, mem_inter.2 hx⟩
  · intro S hS hP
    obtain ⟨T, hT, hTc, hd⟩ := h.max S.toLeft (card_toLeft_le.trans hS.le) hP
    refine ⟨disjSum T ∅, by unfold lift; rwa [toLeft_disjSum], by simpa using hTc, ?_⟩
    rw [disjoint_left]
    rintro (x | y) hx hxS
    · exact disjoint_left.1 hd (by simpa using hx) (by simpa using hxS)
    · simp at hx
  · intro x
    obtain ⟨S, hS, hSc⟩ := h.core
    refine ⟨insert x (disjSum S ∅), ?_, (card_insert_le _ _).trans (by simp [hSc]),
      mem_insert_self _ _⟩
    refine h.mono S _ (fun y hy => ?_) hS
    simp [hy]

/-- A point outside `X` lies on one edge for each member of size `k`. -/
lemma Cand.degree_out (h : Cand P k) (y : R) :
    degree (layer (k + 1) (lift P : Finset (X ⊕ R) → Prop)) (Sum.inr y) = (layer k P).card := by
  unfold degree
  symm
  refine card_bij (fun S _ => disjSum S {y}) ?_ ?_ ?_
  · intro S hS
    rw [mem_layer] at hS
    simp [lift, hS.1, hS.2]
  · intro S _ T _ he
    simpa using congrArg toLeft he
  · intro S hS
    simp only [mem_filter, mem_layer] at hS
    obtain ⟨⟨hc, hP⟩, hy⟩ := hS
    have hy' : y ∈ S.toRight := by simpa using hy
    have h1 := h.ge _ hP
    have h2 := card_pos.2 ⟨y, hy'⟩
    rw [← card_toLeft_add_card_toRight] at hc
    refine ⟨S.toLeft, mem_layer.2 ⟨by omega, hP⟩, ?_⟩
    have : S.toRight = {y} := by
      obtain ⟨w, hw⟩ := card_eq_one.1 (by omega : S.toRight.card = 1)
      rw [hw] at hy' ⊢
      rw [mem_singleton.1 hy']
    rw [← this, toLeft_disjSum_toRight]

/-- The degree of a point of `X`. -/
lemma Cand.degree_in (h : Cand P k) (x : X) :
    degree (layer (k + 1) (lift P : Finset (X ⊕ R) → Prop)) (Sum.inl x)
      = degree (layer (k + 1) P) x + degree (layer k P) x * Fintype.card R := by
  classical
  let I1 : Finset (Finset (X ⊕ R)) :=
    ((layer (k + 1) P).filter fun S => x ∈ S).image fun S => disjSum S ∅
  let I2 : Finset (Finset (X ⊕ R)) :=
    (((layer k P).filter fun S => x ∈ S) ×ˢ (univ : Finset R)).image fun p => disjSum p.1 {p.2}
  have h1 : I1.card = degree (layer (k + 1) P) x :=
    card_image_of_injective _ fun S T he => by
      have := congrArg toLeft he; rwa [toLeft_disjSum, toLeft_disjSum] at this
  have h2 : I2.card = degree (layer k P) x * Fintype.card R := by
    rw [card_image_of_injective, card_product, card_univ]
    · rfl
    · rintro ⟨S, y⟩ ⟨T, z⟩ he
      have e1 := congrArg toLeft he
      have e2 := congrArg toRight he
      simp only [toLeft_disjSum, toRight_disjSum, singleton_inj] at e1 e2
      rw [e1, e2]
  have hd : Disjoint I1 I2 := by
    rw [disjoint_left]
    intro S h1 h2
    obtain ⟨A, -, rfl⟩ := mem_image.1 h1
    obtain ⟨p, -, he⟩ := mem_image.1 h2
    have := congrArg toRight he
    rw [toRight_disjSum, toRight_disjSum] at this
    exact singleton_ne_empty _ this
  rw [← h1, ← h2, ← card_union_of_disjoint hd]
  unfold degree
  congr 1
  ext S
  simp only [I1, I2, mem_union, mem_image, mem_filter, mem_layer, mem_product, mem_univ, and_true]
  constructor
  · rintro ⟨⟨hc, hP⟩, hx⟩
    have hx' : x ∈ S.toLeft := by simpa using hx
    have h1 := h.ge _ hP
    rw [← card_toLeft_add_card_toRight] at hc
    rcases Nat.eq_zero_or_pos S.toRight.card with h0 | h0
    · refine Or.inl ⟨S.toLeft, ⟨⟨by omega, hP⟩, hx'⟩, ?_⟩
      rw [← card_eq_zero.1 h0, toLeft_disjSum_toRight]
    · obtain ⟨w, hw⟩ := card_eq_one.1 (by omega : S.toRight.card = 1)
      refine Or.inr ⟨(S.toLeft, w), ⟨⟨by simp only; omega, hP⟩, hx'⟩, ?_⟩
      simp only
      rw [← hw, toLeft_disjSum_toRight]
  · rintro (⟨T, ⟨⟨hc, hP⟩, hx⟩, rfl⟩ | ⟨⟨T, w⟩, ⟨⟨hc, hP⟩, hx⟩, rfl⟩)
    · exact ⟨⟨by simpa using hc, by unfold lift; rwa [toLeft_disjSum]⟩, by simpa using hx⟩
    · exact ⟨⟨by simpa using hc, by unfold lift; rwa [toLeft_disjSum]⟩, by simpa using hx⟩

end Candidate

/-! ### From a maximizing family to a pattern -/

section Extract
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {F : Finset (Finset V)}

lemma Admissible.mem_iff (hF : Admissible r F) {S : Finset V} :
    S ∈ F ↔ S.card = r ∧ ∃ T ∈ minCovers r F, T ⊆ S := by
  constructor
  · intro hS
    exact ⟨hF.uniform S hS, exists_minCover (hF.isCover hS) (hF.uniform S hS).le⟩
  · rintro ⟨hc, T, hT, hTS⟩
    exact hF.mem_of_cover hc ((mem_minCovers.1 hT).2.1.mono hTS)

lemma Admissible.minCovers_inter (hF : Admissible r F) (hn : 2 * r ≤ Fintype.card V)
    {S T : Finset V} (hS : S ∈ minCovers r F) (hT : T ∈ minCovers r F) : (S ∩ T).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h
  rw [mem_minCovers] at hS hT
  obtain ⟨A, hTA, hAS, hA⟩ := exists_subsuperset_card_eq (s := T) (t := Sᶜ) (n := r)
    (subset_compl_iff_disjoint_left.2 h) hT.1 (by rw [card_compl]; omega)
  have hAF := hF.mem_of_cover hA (hT.2.1.mono hTA)
  exact (hS.2.1 A hAF).ne_empty (disjoint_iff_inter_eq_empty.1 (subset_compl_iff_disjoint_right.1 hAS))

/-- A cover of size at most `r-2` forces a large minimum degree. -/
lemma Admissible.degree_ge_of_small_cover (hF : Admissible r F) (hn : r ≤ Fintype.card V)
    {T : Finset V} (hT : IsCover F T) (hc : T.card + 2 ≤ r) (x : V) :
    Fintype.card V - r + 1 ≤ degree F x := by
  obtain ⟨K, hK, hKc⟩ := exists_superset_card_eq (s := insert x T) (n := r - 1)
    ((card_insert_le _ _).trans (by omega)) (by omega)
  have h := card_ext_one K
  rw [show Fintype.card V - r + 1 = Fintype.card V - K.card by omega, ← h]
  refine card_le_card fun S hS => ?_
  simp only [mem_filter, mem_univ, true_and] at hS ⊢
  exact ⟨hF.mem_of_cover (by omega) (hT.mono ((subset_insert _ _).trans (hK.trans hS.1))),
    hS.1 (hK (mem_insert_self _ _))⟩

/-- The support of the minimal covers. -/
noncomputable def supp (r : ℕ) (F : Finset (Finset V)) : Finset V := (minCovers r F).biUnion id

lemma subset_supp {T : Finset V} (hT : T ∈ minCovers r F) : T ⊆ supp r F :=
  subset_biUnion_of_mem id hT

/-- The pattern on the support. -/
def pat (r : ℕ) (F : Finset (Finset V)) (Y : Finset {v // v ∈ supp r F}) : Prop :=
  ∃ T ∈ minCovers r F, T ⊆ Y.map (Function.Embedding.subtype _)

/-- Restrict a set to the support. -/
noncomputable def res (r : ℕ) (F : Finset (Finset V)) (T : Finset V) : Finset {v // v ∈ supp r F} :=
  T.subtype _

lemma res_map {T : Finset V} (hT : T ∈ minCovers r F) :
    (res r F T).map (Function.Embedding.subtype _) = T :=
  subtype_map_of_mem fun _ hx => subset_supp hT hx

lemma card_res {T : Finset V} (hT : T ∈ minCovers r F) : (res r F T).card = T.card := by
  rw [← card_map (Function.Embedding.subtype _), res_map hT]

/-- Split the ground set into the support and the rest. -/
noncomputable def split (r : ℕ) (F : Finset (Finset V)) :
    V ≃ {v // v ∈ supp r F} ⊕ {v // v ∉ supp r F} := (Equiv.sumCompl fun v => v ∈ supp r F).symm

lemma Admissible.transport_split (hF : Admissible r F) :
    DegreeRatio.transport (split r F) F = layer r (lift (pat r F)) := by
  ext S
  rw [mem_transport, hF.mem_iff, mem_layer, card_map]
  refine and_congr Iff.rfl (exists_congr fun T => and_congr_right fun hT => ?_)
  constructor
  · intro h x hx
    have hxs := subset_supp hT hx
    obtain ⟨w, hw, hwx⟩ := mem_map.1 (h hx)
    rcases w with w | w
    · simp only [split] at hwx
      simp at hwx
      exact mem_map.2 ⟨w, by simpa using hw, hwx⟩
    · simp only [split] at hwx
      simp at hwx
      exact absurd (hwx ▸ hxs) w.2
  · intro h x hx
    obtain ⟨w, hw, hwx⟩ := mem_map.1 (h hx)
    exact mem_map.2 ⟨Sum.inl w, by simpa using hw, by simpa [split] using hwx⟩

end Extract

/-! ### The optimum -/

lemma rank_bounds {n m : ℕ} (hn : 2 * (m + 3) ^ (m + 3 + 1) ≤ n) :
    (m + 3) ^ (m + 3 + 1) + (m + 3) ^ (m + 3) + (m + 3) ≤ n ∧ (m + 3) * (m + 3) ≤ n := by
  have h1 : m + 3 ≤ (m + 3) ^ (m + 3) := Nat.le_self_pow (by omega) _
  have h2 : (m + 3) ^ (m + 3 + 1) = (m + 3) ^ (m + 3) * (m + 3) := pow_succ _ _
  generalize (m + 3) ^ (m + 3) = a at *
  constructor <;> nlinarith

lemma choose_le_sq (m : ℕ) : (m + 4).choose 2 - 2 ≤ (m + 3) * (m + 3) := by
  rw [Nat.choose_two_right]
  have : (m + 4) * (m + 4 - 1) / 2 ≤ (m + 3) * (m + 3) := by
    apply Nat.div_le_of_le_mul
    simp only [show m + 4 - 1 = m + 3 by omega]
    nlinarith
  omega

lemma excess_gt_one {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * (m + 3) ^ (m + 3 + 1) ≤ n) :
    1 < E n (m + 3) := by
  refine lt_of_lt_of_le ?_ (excess_el hm ((choose_le_sq m).trans (rank_bounds hn).2))
  have hfac : (1 : ℝ) ≤ m ! := by exact_mod_cast Nat.factorial_pos m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h8 : (8 : ℝ) ≤ (m + 1) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := by gcongr; linarith
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

section Optimum
variable {n m : ℕ} {F : Finset (Finset (Fin n))}

/-- A maximizing family has no cover of size at most `r-2`. -/
lemma no_small_cover (hm : 1 ≤ m) (hn : 2 * (m + 3) ^ (m + 3 + 1) ≤ n)
    (hF : Admissible (m + 3) F) (hFM : ratio F = M n (m + 3)) :
    ∀ T ∈ minCovers (m + 3) F, m + 2 ≤ T.card := by
  intro T hT
  obtain ⟨hb1, hb2⟩ := rank_bounds hn
  have hE := excess_gt_one hm hn
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hpow : ((m + 3 : ℕ) : ℝ) ^ (m + 3) = (((m + 3) ^ (m + 3) : ℕ) : ℝ) := by push_cast; rfl
  by_contra hlt
  obtain ⟨x, hx⟩ := exists_minDegree F
  have h1 := hF.degree_ge_of_small_cover (by omega) (mem_minCovers.1 hT).2.1 (by omega) x
  rw [hx, hcard] at h1
  have h2 := hF.ratio_le (by omega) hcard (by omega)
  have h3 : (0 : ℝ) < minDegree F := by exact_mod_cast hF.minDegree_pos
  have h4 : ((m + 3 : ℕ) : ℝ) ^ (m + 3) / minDegree F ≤ 1 := by
    rw [div_le_one h3, hpow]
    exact_mod_cast (by omega : (m + 3) ^ (m + 3) ≤ minDegree F)
  unfold E at hE
  rw [hFM] at h2
  linarith

lemma pat_res {T : Finset (Fin n)} (hT : T ∈ minCovers (m + 3) F) :
    pat (m + 3) F (res (m + 3) F T) := ⟨T, hT, (res_map hT).ge⟩

lemma pat_cand (hF : Admissible (m + 3) F) (hn : 2 * (m + 3) ≤ n)
    (hge : ∀ T ∈ minCovers (m + 3) F, m + 2 ≤ T.card) {y : Fin n} (hy : y ∉ supp (m + 3) F) :
    Cand (pat (m + 3) F) (m + 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro S T hST ⟨A, hA, hAS⟩
    exact ⟨A, hA, hAS.trans (map_subset_map.2 hST)⟩
  · rintro S T ⟨A, hA, hAS⟩ ⟨B, hB, hBT⟩
    obtain ⟨x, hx⟩ := hF.minCovers_inter (by rwa [Fintype.card_fin]) hA hB
    rw [mem_inter] at hx
    have : x ∈ (S ∩ T).map (Function.Embedding.subtype _) := by
      rw [map_inter]; exact mem_inter.2 ⟨hAS hx.1, hBT hx.2⟩
    obtain ⟨w, hw, -⟩ := mem_map.1 this
    exact ⟨w, hw⟩
  · intro S hS hP
    have hnc : ¬ IsCover F (S.map (Function.Embedding.subtype _)) := by
      intro hc
      obtain ⟨T, hT, hTS⟩ := exists_minCover hc (r := m + 3) (by rw [card_map]; omega)
      exact hP ⟨T, hT, hTS⟩
    simp only [IsCover, not_forall] at hnc
    obtain ⟨A, hA, hAS⟩ := hnc
    obtain ⟨-, T, hT, hTA⟩ := hF.mem_iff.1 hA
    refine ⟨res (m + 3) F T, pat_res hT, ?_, ?_⟩
    · rw [card_res hT]; exact (mem_minCovers.1 hT).1
    · rw [disjoint_left]
      intro x hxT hxS
      refine hAS ⟨x.1, mem_inter.2 ⟨hTA (by simpa [res] using hxT), ?_⟩⟩
      exact mem_map.2 ⟨x, hxS, rfl⟩
  · rintro S ⟨T, hT, hTS⟩
    have := card_le_card hTS
    rw [card_map] at this
    exact (hge T hT).trans this
  · obtain ⟨A, hA, hyA⟩ := hF.covers y
    obtain ⟨hAc, T, hT, hTA⟩ := hF.mem_iff.1 hA
    have hlt : T.card < A.card := card_lt_card
      ⟨hTA, fun h => hy (subset_supp hT (h hyA))⟩
    have := hge T hT
    exact ⟨res (m + 3) F T, pat_res hT, by rw [card_res hT]; omega⟩

/-- The members of size `r-1` are minimal covers, so there are at most `r^r`. -/
lemma card_cores (hF : Admissible (m + 3) F)
    (hge : ∀ T ∈ minCovers (m + 3) F, m + 2 ≤ T.card) :
    (layer (m + 2) (pat (m + 3) F)).card ≤ (m + 3) ^ (m + 3) := by
  refine le_trans (card_le_card_of_injOn (t := minCovers (m + 3) F)
    (fun S => S.map (Function.Embedding.subtype _)) ?_
    fun S _ T _ he => map_injective _ he) (card_minCovers hF.uniform)
  intro S hS
  obtain ⟨hSc, T, hT, hTS⟩ := mem_layer.1 hS
  have := eq_of_subset_of_card_le hTS (by rw [card_map, hSc]; exact hge T hT)
  change S.map _ ∈ minCovers (m + 3) F
  rw [← this]
  exact hT

/-- Edges inside the support through a point `p`. -/
lemma degree_inside_le (hF : Admissible (m + 3) F)
    (hge : ∀ T ∈ minCovers (m + 3) F, m + 2 ≤ T.card) (p : {v // v ∈ supp (m + 3) F}) :
    degree (layer (m + 3) (pat (m + 3) F)) p ≤
      degree (layer (m + 2) (pat (m + 3) F)) p *
        (Fintype.card {v // v ∈ supp (m + 3) F} - (m + 2)) + (m + 3) ^ (m + 3) := by
  classical
  let K := (layer (m + 2) (pat (m + 3) F)).filter fun S => p ∈ S
  let Q := (layer (m + 3) (pat (m + 3) F)).filter fun S => p ∈ S
  let Z := Q.filter fun S => ∀ T ∈ K, ¬ T ⊆ S
  have hsub : Q ⊆ (K.biUnion fun T => univ.filter fun S : Finset {v // v ∈ supp (m + 3) F} =>
      T ⊆ S ∧ S.card = T.card + 1) ∪ Z := by
    intro S hS
    by_cases hZ : ∀ T ∈ K, ¬ T ⊆ S
    · exact mem_union_right _ (mem_filter.2 ⟨hS, hZ⟩)
    · push Not at hZ
      obtain ⟨T, hT, hTS⟩ := hZ
      refine mem_union_left _ (mem_biUnion.2 ⟨T, hT, mem_filter.2 ⟨mem_univ _, hTS, ?_⟩⟩)
      rw [(mem_layer.1 (mem_filter.1 hS).1).1, (mem_layer.1 (mem_filter.1 hT).1).1]
  have hZc : Z.card ≤ (m + 3) ^ (m + 3) := by
    have hch : ∀ S, ∃ T, S ∈ Z → T ∈ minCovers (m + 3) F ∧
        insert p.1 T = S.map (Function.Embedding.subtype _) := by
      intro S
      by_cases hS : S ∈ Z
      · obtain ⟨hSQ, hSK⟩ := mem_filter.1 hS
        obtain ⟨hSL, hpS⟩ := mem_filter.1 hSQ
        obtain ⟨hSc, T, hT, hTS⟩ := mem_layer.1 hSL
        refine ⟨T, fun _ => ⟨hT, ?_⟩⟩
        have hpS' : p.1 ∈ S.map (Function.Embedding.subtype _) := mem_map.2 ⟨p, hpS, rfl⟩
        refine eq_of_subset_of_card_le (insert_subset hpS' hTS) ?_
        rw [card_map, hSc]
        have hTge := hge T hT
        by_cases hpT : p.1 ∈ T
        · rw [insert_eq_of_mem hpT]
          by_contra hlt
          have hTc : T.card = m + 2 := by omega
          refine hSK (res (m + 3) F T) (mem_filter.2 ⟨mem_layer.2 ⟨by rw [card_res hT, hTc],
            pat_res hT⟩, by simpa [res] using hpT⟩) ?_
          rw [← map_subset_map (f := Function.Embedding.subtype _), res_map hT]
          exact hTS
        · rw [card_insert_of_notMem hpT]
          omega
      · exact ⟨∅, fun h => absurd h hS⟩
    choose t ht using hch
    refine (card_le_card_of_injOn t (fun S hS => (ht S hS).1) ?_).trans (card_minCovers hF.uniform)
    intro S hS T hT he
    have h1 := (ht S hS).2
    rw [he, (ht T hT).2] at h1
    exact (map_injective _ h1).symm
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ hZc))
  refine card_biUnion_le_card_mul _ _ _ fun T hT => ?_
  rw [card_ext_one, (mem_layer.1 (mem_filter.1 hT).1).1]
  exact le_of_eq (by congr!)

end Optimum

/-- Each point lies on at least as many edges as there are cores, if enough points lie outside. -/
lemma Cand.degree_ge {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    {P : Finset X → Prop} {k : ℕ} (hC : Cand P k) (hR : (layer k P).card ≤ Fintype.card R)
    (w : X ⊕ R) :
    (layer k P).card ≤ degree (layer (k + 1) (lift P : Finset (X ⊕ R) → Prop)) w := by
  rcases w with x | w
  · rw [hC.degree_in]
    rcases Nat.eq_zero_or_pos (degree (layer k P) x) with h0 | h0
    · have hx : ∀ S ∈ layer k P, x ∉ S := by
        intro S hS hxS
        have := card_eq_zero.1 h0
        exact notMem_empty S (this ▸ mem_filter.2 ⟨hS, hxS⟩)
      rw [h0, zero_mul, add_zero]
      refine card_le_card_of_injOn (fun S => insert x S) ?_ ?_
      · intro S hS
        have hS' := mem_layer.1 hS
        refine mem_filter.2 ⟨mem_layer.2 ⟨?_, hC.mono _ _ (subset_insert _ _) hS'.2⟩,
          mem_insert_self _ _⟩
        rw [card_insert_of_notMem (hx S hS), hS'.1]
      · intro S hS T hT he
        have := congrArg (fun S => S.erase x) he
        simpa [erase_insert (hx S hS), erase_insert (hx T hT)] using this
    · have : Fintype.card R ≤ degree (layer k P) x * Fintype.card R :=
        Nat.le_mul_of_pos_left _ h0
      omega
  · rw [hC.degree_out]

/-- The optimum is read off at a point common to all cores. -/
lemma Cand.optimum {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    {P : Finset X → Prop} {n m : ℕ} (hC : Cand P (m + 2))
    (hXR : Fintype.card X + Fintype.card R = n) (hR : (m + 3) ^ (m + 3) + (m + 3) ≤ Fintype.card R)
    (hcores : (layer (m + 2) P).card ≤ (m + 3) ^ (m + 3))
    (ha : ∀ p, degree (layer (m + 3) P) p ≤
      degree (layer (m + 2) P) p * (Fintype.card X - (m + 2)) + (m + 3) ^ (m + 3))
    (hbig : (n : ℝ) - (m + 3 : ℕ) + 1
      < ratio (layer (m + 3) (lift P : Finset (X ⊕ R) → Prop))) :
    0 < (layer (m + 2) P).card ∧ ∃ p, degree (layer (m + 2) P) p = (layer (m + 2) P).card ∧
      ratio (layer (m + 3) (lift P : Finset (X ⊕ R) → Prop))
        = (degree (layer (m + 3) P) p : ℝ) / (layer (m + 2) P).card
          + ((n : ℝ) - Fintype.card X) := by
  have hdo := fun w : R => hC.degree_out w
  have hdi := fun x : X => hC.degree_in (R := R) x
  have hdg := fun w : X ⊕ R => hC.degree_ge (by omega) w
  simp only [show m + 2 + 1 = m + 3 from rfl] at hdo hdi hdg
  have hh0 : 0 < (layer (m + 2) P).card := by
    obtain ⟨S, hS, hSc⟩ := hC.core
    exact card_pos.2 ⟨S, mem_layer.2 ⟨hSc, hS⟩⟩
  refine ⟨hh0, ?_⟩
  generalize layer (m + 3) (lift P : Finset (X ⊕ R) → Prop) = F at *
  have hle : ∀ x, degree (layer (m + 2) P) x ≤ (layer (m + 2) P).card := fun _ => card_filter_le _ _
  generalize (layer (m + 2) P).card = h at *
  have hR0 : 0 < Fintype.card R := by omega
  obtain ⟨y⟩ := Fintype.card_pos_iff.1 hR0
  have hne : Nonempty (X ⊕ R) := ⟨Sum.inr y⟩
  have hmin : minDegree F = h := by
    refine le_antisymm (hdo y ▸ minDegree_le F _) ?_
    obtain ⟨w, hw⟩ := exists_minDegree F
    exact hw ▸ hdg w
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  unfold ratio at hbig ⊢
  rw [hmin] at hbig ⊢
  rw [lt_div_iff₀ hhR] at hbig
  obtain ⟨w, hw⟩ := exists_maxDegree F
  rcases w with p | w
  swap
  · exfalso
    rw [← hw, hdo] at hbig
    have : ((m + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : m + 3 ≤ n)
    nlinarith
  have hp_le := hle p
  have hp : degree (layer (m + 2) P) p = h := by
    by_contra hne
    have hlt : degree (layer (m + 2) P) p + 1 ≤ h := by omega
    exfalso
    have hXk : m + 2 ≤ Fintype.card X := by
      obtain ⟨S, -, hSc⟩ := hC.core
      rw [← hSc]; exact card_le_univ S
    have hΔ : maxDegree F ≤ h * (n - (m + 3) + 1) := by
      rw [← hw, hdi]
      have ha' := ha p
      have e : n - (m + 3) + 1 = (Fintype.card X - (m + 2)) + Fintype.card R := by omega
      calc _ ≤ degree (layer (m + 2) P) p * (n - (m + 3) + 1) + (m + 3) ^ (m + 3) := by
            rw [e, mul_add]; omega
        _ ≤ degree (layer (m + 2) P) p * (n - (m + 3) + 1) + (n - (m + 3) + 1) := by omega
        _ = (degree (layer (m + 2) P) p + 1) * (n - (m + 3) + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hlt
    have hΔ' : (maxDegree F : ℝ) ≤ h * ((n : ℝ) - (m + 3 : ℕ) + 1) := by
      rw [← Nat.cast_sub (by omega : m + 3 ≤ n)]; exact_mod_cast hΔ
    linarith
  refine ⟨p, hp, ?_⟩
  rw [← hw, hdi, hp]
  have : (n : ℝ) - Fintype.card X = Fintype.card R := by
    rw [← hXR]; push_cast; ring
  rw [this]
  push_cast
  field_simp

/-- A maximizing family is described by a pattern of bounded size, and its ratio is an explicit
function of the pattern plus the number of outside points. -/
lemma exists_cand {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * (m + 3) ^ (m + 3 + 1) ≤ n) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (P : Finset X → Prop) (p : X),
      Cand P (m + 2) ∧ Fintype.card X ≤ (m + 3) ^ (m + 3 + 1) ∧ 0 < (layer (m + 2) P).card ∧
      degree (layer (m + 2) P) p = (layer (m + 2) P).card ∧
      M n (m + 3) = (degree (layer (m + 3) P) p : ℝ) / (layer (m + 2) P).card
        + ((n : ℝ) - Fintype.card X) := by
  obtain ⟨hb1, hb2⟩ := rank_bounds hn
  have h2n : 2 * (m + 3) ≤ n := by nlinarith
  have hE := excess_gt_one hm hn
  obtain ⟨F, hF, hFM⟩ := exists_max (by omega : 2 ≤ m + 3) h2n
  have hge := no_small_cover hm hn hF hFM
  have hXc : Fintype.card {v // v ∈ supp (m + 3) F} ≤ (m + 3) ^ (m + 3 + 1) := by
    have h : (supp (m + 3) F).card ≤ _ := card_support_minCovers hF.uniform
    rw [← Fintype.card_coe] at h
    convert h
  have hXR : Fintype.card {v // v ∈ supp (m + 3) F} + Fintype.card {v // v ∉ supp (m + 3) F}
      = n := by
    have h := Fintype.card_congr (split (m + 3) F)
    rw [Fintype.card_sum, Fintype.card_fin] at h
    convert h.symm
  have hR : (m + 3) ^ (m + 3) + (m + 3) ≤ Fintype.card {v // v ∉ supp (m + 3) F} := by omega
  obtain ⟨y⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card {v // v ∉ supp (m + 3) F})
  have hC := pat_cand hF h2n hge y.2
  have hratio := (ratio_transport (split (m + 3) F) F).trans hFM
  rw [hF.transport_split] at hratio
  have hbig : (n : ℝ) - (m + 3 : ℕ) + 1 < M n (m + 3) := by unfold E at hE; linarith
  rw [← hratio] at hbig
  obtain ⟨h0, p, hp, h⟩ := hC.optimum (R := {v // v ∉ supp (m + 3) F}) (n := n) (by convert hXR) hR
    (card_cores hF hge) (fun p => by convert degree_inside_le hF hge p) hbig
  exact ⟨_, _, _, _, p, hC, by convert hXc, h0, hp, hratio ▸ h⟩

/-- For `r = m+3` and `n, n' ≥ 2r^(r+1)`, the excess at `n` is at most that at `n'`. -/
lemma excess_le {n n' m : ℕ} (hm : 1 ≤ m) (hn : 2 * (m + 3) ^ (m + 3 + 1) ≤ n)
    (hn' : 2 * (m + 3) ^ (m + 3 + 1) ≤ n') : E n (m + 3) ≤ E n' (m + 3) := by
  obtain ⟨X, _, _, P, p, hC, hXc, hh0, hp, hM⟩ := exists_cand hm hn
  obtain ⟨hb1, hb2⟩ := rank_bounds hn'
  have hV : Fintype.card (X ⊕ Fin (n' - Fintype.card X)) = n' := by simp; omega
  have hadm := hC.admissible (R := Fin (n' - Fintype.card X)) (by rw [hV]; nlinarith)
  have h1 := div_le_M hV hadm (Sum.inr ⟨0, by omega⟩) (Sum.inl p)
  rw [hC.degree_out, hC.degree_in, hp, Fintype.card_fin] at h1
  have hhR : (0 : ℝ) < (layer (m + 2) P).card := by exact_mod_cast hh0
  push_cast [Nat.cast_sub (by omega : Fintype.card X ≤ n')] at h1
  rw [add_div, mul_div_cancel_left₀ _ hhR.ne'] at h1
  unfold E
  rw [hM]
  change _ ≤ M n' (m + 3) at h1
  linarith

lemma eventually_exact_aux {r : ℕ} (hr : 4 ≤ r) :
    ∃ C : ℚ, 0 < C ∧ ∀ n : ℕ, 2 * r ^ (r + 1) ≤ n → M n r = (n : ℝ) - r + 1 + (C : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ r)
  have hm : 1 ≤ m := by omega
  set N := 2 * (m + 3) ^ (m + 3 + 1) with hN
  obtain ⟨hb1, hb2⟩ := rank_bounds hN.ge
  obtain ⟨F, -, hF⟩ := exists_max (by omega : 2 ≤ m + 3) (by nlinarith : 2 * (m + 3) ≤ N)
  let C : ℚ := (maxDegree F : ℚ) / minDegree F - (N - (m + 3 : ℕ) + 1)
  have hC : (C : ℝ) = E N (m + 3) := by
    unfold E; rw [← hF]; simp only [C, ratio]; push_cast; ring
  refine ⟨C, ?_, fun n hn => ?_⟩
  · have := excess_gt_one hm hN.ge
    rw [← hC] at this
    exact_mod_cast lt_trans zero_lt_one this
  · have : E n (m + 3) = E N (m + 3) :=
      le_antisymm (excess_le hm hn hN.ge) (excess_le hm hN.ge hn)
    rw [hC, ← this]; unfold E; ring

end DegreeRatio
