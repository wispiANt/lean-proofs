module

public import DomaticStars.Main

@[expose] public section

/-! # The domatic number: basic facts, Corollary 2 and growth -/

namespace DomaticStars
open Finset Real Filter

universe u

variable {V : Type*} [Fintype V]

omit [Fintype V] in
lemma HasDisjointTotalDominating.hasDisjointDominating {G : SimpleGraph V} {k : ℕ}
    (h : HasDisjointTotalDominating G k) : HasDisjointDominating G k := by
  obtain ⟨X, h1, h2⟩ := h
  exact ⟨X, h1, fun i v => Or.inr (h2 i v)⟩

/-- The standard bound: at most `δ + 1` disjoint dominating sets. -/
lemma HasDisjointDominating.le [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h : HasDisjointDominating G k) : k ≤ G.minDegree + 1 := by
  classical
  obtain ⟨X, h1, h2⟩ := h
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have h3 : ∀ i, ∃ u ∈ insert v (G.neighborFinset v), u ∈ X i := by
    intro i
    rcases h2 i v with h | ⟨u, hu, ha⟩
    · exact ⟨v, mem_insert_self _ _, h⟩
    · exact ⟨u, mem_insert_of_mem ((G.mem_neighborFinset _ _).2 ha), hu⟩
  choose g hg1 hg2 using h3
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact disjoint_left.1 (h1 i j hne) (hg2 i) (hij ▸ hg2 j)
  calc k = (univ : Finset (Fin k)).card := by simp
    _ ≤ (insert v (G.neighborFinset v)).card :=
        card_le_card_of_injOn g (fun i _ => hg1 i) hinj.injOn
    _ ≤ _ := (card_insert_le _ _).trans (by rw [G.card_neighborFinset_eq_degree, hv])

lemma bddAbove_domatic [Nonempty V] (G : SimpleGraph V) :
    BddAbove {k | HasDisjointDominating G k} := by
  classical
  exact ⟨G.minDegree + 1, fun _ h => h.le⟩

lemma HasDisjointDominating.le_domaticNumber [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (h : HasDisjointDominating G k) : k ≤ domaticNumber G := le_csSup (bddAbove_domatic G) h

/-- The supremum defining the domatic number is attained. -/
lemma hasDisjointDominating_domaticNumber [Nonempty V] (G : SimpleGraph V) :
    HasDisjointDominating G (domaticNumber G) :=
  Nat.sSup_mem ⟨0, show HasDisjointDominating G 0 from
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩ (bddAbove_domatic G)

/-- `DOM(G) ≤ δ(G) + 1`. -/
theorem domaticNumber_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    domaticNumber G ≤ G.minDegree + 1 := (hasDisjointDominating_domaticNumber G).le

lemma one_le_domaticNumber [Nonempty V] (G : SimpleGraph V) : 1 ≤ domaticNumber G :=
  HasDisjointDominating.le_domaticNumber
    ⟨fun _ => univ, fun i j h => absurd (Subsingleton.elim i j) h, fun _ v => Or.inl (mem_univ v)⟩

/-- Agreement with the paper's definition by dominating colourings: every colour appears in every
closed neighbourhood. -/
theorem hasDisjointDominating_iff_colouring (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    HasDisjointDominating G k ↔
      ∃ c : V → Fin k, ∀ v i, ∃ u, (u = v ∨ G.Adj v u) ∧ c u = i := by
  classical
  constructor
  · rintro ⟨X, h1, h2⟩
    refine ⟨fun u => if h : ∃ i, u ∈ X i then h.choose else ⟨0, hk⟩, fun v i => ?_⟩
    have key : ∀ u ∈ X i, (if h : ∃ i, u ∈ X i then h.choose else ⟨0, hk⟩) = i := by
      intro u hu
      have hex : ∃ i, u ∈ X i := ⟨i, hu⟩
      rw [dite_eq_left hex]
      by_contra hne
      exact disjoint_left.1 (h1 _ _ hne) hex.choose_spec hu
    rcases h2 i v with h | ⟨u, hu, ha⟩
    · exact ⟨v, Or.inl rfl, key v h⟩
    · exact ⟨u, Or.inr ha, key u hu⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun i => univ.filter fun u => c u = i, fun i j hij => ?_, fun i v => ?_⟩
    · exact disjoint_filter.2 fun u _ h1 h2 => hij (h1.symm.trans h2)
    · obtain ⟨u, rfl | h, hu⟩ := hc v i
      · exact Or.inl (by simp [hu])
      · exact Or.inr ⟨u, by simp [hu], h⟩

/-- Corollary 2 for total dominating sets. -/
theorem hasDisjointTotalDominating_floor (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : 1 ≤ r) (hfree : InducedFree (doubleStar r) G) (hδ : 1 ≤ G.minDegree) :
    HasDisjointTotalDominating G
      ⌊(G.minDegree : ℝ) / (32 * log G.minDegree + 4 * r + 60)⌋₊ := by
  set δ := G.minDegree with hd
  set k := ⌊(δ : ℝ) / (32 * log δ + 4 * r + 60)⌋₊ with hkdef
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · rw [h0]; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hlog := log_nonneg hδ1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : (0 : ℝ) < 32 * log δ + 4 * r + 60 := by positivity
  have hle : (k : ℝ) * (32 * log δ + 4 * r + 60) ≤ δ :=
    (le_div_iff₀ hden).1 (Nat.floor_le (by positivity))
  have hkδ : (k : ℝ) ≤ δ := by nlinarith
  have hrδ : (r : ℝ) ≤ δ := by nlinarith
  have h1 : log k ≤ log δ := log_le_log (by linarith) hkδ
  have h2 : log r ≤ log δ := log_le_log (by linarith) hrδ
  refine exists_disjoint_total_dominating G hr hk hfree (le_trans ?_ hle)
  rw [mul_comm (4 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have : max (r : ℝ) (15 + 6 * log k + 2 * log r) ≤ r + 15 + 8 * log δ :=
    max_le (by linarith) (by linarith)
  linarith

/-- **Corollary 2.** -/
theorem floor_le_domaticNumber (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : 1 ≤ r) (hfree : InducedFree (doubleStar r) G) (hδ : 1 ≤ G.minDegree) :
    ⌊(G.minDegree : ℝ) / (32 * log G.minDegree + 4 * r + 60)⌋₊ ≤ domaticNumber G := by
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
    omega
  exact (hasDisjointTotalDominating_floor G hr hfree hδ).hasDisjointDominating.le_domaticNumber

/-- The bound of Corollary 2 tends to infinity. -/
lemma tendsto_bound (r : ℕ) :
    Tendsto (fun d : ℕ => ⌊(d : ℝ) / (32 * log d + 4 * r + 60)⌋₊) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => (32 * log x + 4 * r + 60) / x) atTop (nhds 0) := by
    have a : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have b : Tendsto (fun x : ℝ => x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have c := (a.const_mul 32).add (b.const_mul (4 * r + 60 : ℝ))
    simp only [mul_zero, add_zero] at c
    refine c.congr fun x => ?_
    ring
  have h2 : Tendsto (fun x : ℝ => x / (32 * log x + 4 * r + 60)) atTop atTop := by
    have h3 : Tendsto (fun x : ℝ => (32 * log x + 4 * r + 60) / x) atTop
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with x hx
      have h4 := log_nonneg hx
      have h5 : (0 : ℝ) < x := by linarith
      have h6 : (0 : ℝ) < 32 * log x + 4 * r + 60 := by positivity
      exact div_pos h6 h5
    refine h3.inv_tendsto_nhdsGT_zero.congr fun x => ?_
    simp [inv_div]
  exact (tendsto_nat_floor_atTop.comp h2).comp tendsto_natCast_atTop_atTop

/-- **Growth.** For every `r ≥ 1` and every `m`, every `S(r,r)`-free graph of large enough minimum degree has
domatic number at least `m`. -/
theorem exists_minDegree_bound (r m : ℕ) (hr : 1 ≤ r) : ∃ d₀ : ℕ, ∀ (V : Type u) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj], InducedFree (doubleStar r) G →
      d₀ ≤ G.minDegree → m ≤ domaticNumber G := by
  obtain ⟨d₀, h⟩ := eventually_atTop.1 ((tendsto_bound r).eventually_ge_atTop m)
  refine ⟨max 1 d₀, fun V _ G _ hfree hd => ?_⟩
  exact (h _ ((le_max_right _ _).trans hd)).trans
    (floor_le_domaticNumber G hr hfree ((le_max_left _ _).trans hd))

end DomaticStars
