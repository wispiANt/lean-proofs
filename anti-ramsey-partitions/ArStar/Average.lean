module

public import ArStar.Reps
public import ArStar.Gallai

@[expose] public section

/-! From an inequality for one cyclic order to a bound on the number of low colours. -/

namespace ArStar

open Finset Pointwise

/-- Weight of a visible arc of size `a`: the inverse of the probability of being an arc. -/
def wt (k a : ℕ) : ℚ := (2 * k + 1).choose a / (2 * k + 1)

/-- An inequality valid in every cyclic order with at most `tot` arcs. -/
def PerCycleT (tot k : ℕ) (g : ℚ) (lam nu : ℕ → ℕ → ℚ) : Prop :=
  ∀ (J : Finset ℕ) (A : ℕ → Finset (Fin (2 * k + 1))), J.card ≤ tot →
    (∀ j ∈ J, IsArc (A j) ∧ 2 ≤ (A j).card ∧ (A j).card ≤ k) →
    (∀ i ∈ J, ∀ j ∈ J, before A i j → Disjoint (A i) (A j) →
      2 * (A i).card + (A j).card ≤ 2 * k + 1) →
    (∀ i ∈ J, ∀ j ∈ J, before A i j → A i ⊆ A j → 2 * (A i).card ≤ (A j).card) →
    ∑ j ∈ J with (A j).card < k, wt k (A j).card + g * ∑ j ∈ J with (A j).card = k, wt k k ≤
      g * (2 * k).choose (k + 1) +
      ∑ q ∈ J ×ˢ J with before A q.1 q.2 ∧ Disjoint (A q.1) (A q.2),
        lam (A q.1).card (A q.2).card +
      ∑ q ∈ J ×ˢ J with before A q.1 q.2 ∧ A q.1 ⊆ A q.2, nu (A q.1).card (A q.2).card

/-- The same with weights `c a` for the arcs of size `a < k`. -/
def PerCycleW (tot k : ℕ) (g : ℚ) (c : ℕ → ℚ) (lam nu : ℕ → ℕ → ℚ) : Prop :=
  ∀ (J : Finset ℕ) (A : ℕ → Finset (Fin (2 * k + 1))), J.card ≤ tot →
    (∀ j ∈ J, IsArc (A j) ∧ 2 ≤ (A j).card ∧ (A j).card ≤ k) →
    (∀ i ∈ J, ∀ j ∈ J, before A i j → Disjoint (A i) (A j) →
      2 * (A i).card + (A j).card ≤ 2 * k + 1) →
    (∀ i ∈ J, ∀ j ∈ J, before A i j → A i ⊆ A j → 2 * (A i).card ≤ (A j).card) →
    ∑ j ∈ J with (A j).card < k, c (A j).card * wt k (A j).card +
        g * ∑ j ∈ J with (A j).card = k, wt k k ≤
      g * (2 * k).choose (k + 1) +
      ∑ q ∈ J ×ˢ J with before A q.1 q.2 ∧ Disjoint (A q.1) (A q.2),
        lam (A q.1).card (A q.2).card +
      ∑ q ∈ J ×ˢ J with before A q.1 q.2 ∧ A q.1 ⊆ A q.2, nu (A q.1).card (A q.2).card

lemma perCycleT_iff {tot k : ℕ} {g : ℚ} {lam nu : ℕ → ℕ → ℚ} :
    PerCycleT tot k g lam nu ↔ PerCycleW tot k g (fun _ => 1) lam nu := by
  simp only [PerCycleT, PerCycleW, one_mul]

/-- The case without a further bound for the number of arcs. -/
def PerCycle (k : ℕ) (g : ℚ) (lam nu : ℕ → ℕ → ℚ) : Prop := PerCycleT (2 * k) k g lam nu

/-- Bound for the probability that two disjoint sets of sizes `a`, `e` are both arcs. -/
def pr (k a e : ℕ) : ℚ :=
  (2 * k + 1) * ((2 * k + 1 - a - e : ℕ) + 1) /
    ((2 * k + 1).choose a * (2 * k + 1 - a).choose e)

variable {k : ℕ}

lemma card_vis_ge (S : Finset (Fin (2 * k + 1))) (h0 : 0 < S.card) (h1 : S.card < 2 * k + 1) :
    ((2 * k + 1).factorial : ℚ) ≤
      wt k S.card * ((univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter fun σ => IsArc (σ • S)).card := by
  have h := sum_perm_set (fun T : Finset (Fin (2 * k + 1)) => if IsArc T then (1 : ℚ) else 0) S
  rw [Fintype.card_fin, sum_boole, sum_boole] at h
  have h2 : ((2 * k + 1 : ℕ) : ℚ) ≤
      (((powersetCard S.card (univ : Finset (Fin (2 * k + 1)))).filter IsArc).card : ℚ) := by
    exact_mod_cast card_arcs h0 h1
  have hp : (0 : ℚ) < (2 * k + 1 : ℕ) := by positivity
  have hf : (0 : ℚ) ≤ (2 * k + 1).factorial := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hf
  rw [← h] at h3
  unfold wt
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  push_cast at h3 ⊢
  exact h3

lemma card_dpairs {n a e : ℕ} : (dpairs n a e).card = n.choose a * (n - a).choose e := by
  have : dpairs n a e = (powersetCard a (univ : Finset (Fin n))).biUnion fun A =>
      (powersetCard e Aᶜ).image fun E => (A, E) := by
    ext ⟨A, E⟩
    simp only [dpairs, mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ,
      mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨A, h1, E, ⟨subset_compl_iff_disjoint_left.2 h3, h2⟩, rfl, rfl⟩
    · rintro ⟨A', h1, E', ⟨h2, h3⟩, rfl, rfl⟩
      exact ⟨h1, h3, subset_compl_iff_disjoint_left.1 h2⟩
  rw [this, card_biUnion]
  · have : ∀ A ∈ powersetCard a (univ : Finset (Fin n)),
        ((powersetCard e Aᶜ).image fun E => (A, E)).card = (n - a).choose e := by
      intro A hA
      rw [card_image_of_injective _ (fun E E' h => (Prod.mk.inj h).2), card_powersetCard, card_compl,
        (mem_powersetCard.1 hA).2, Fintype.card_fin]
    rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro A _ A' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_image] at hx hx'
    obtain ⟨E, -, rfl⟩ := hx
    obtain ⟨E', -, h⟩ := hx'
    exact hne (Prod.mk.inj h).1.symm

lemma card_pair_vis_le (S E : Finset (Fin (2 * k + 1))) (hd : Disjoint S E) (h0 : 0 < S.card)
    (h1 : 0 < E.card) :
    (((univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter
      fun σ => IsArc (σ • S) ∧ IsArc (σ • E)).card : ℚ) ≤
      (2 * k + 1).factorial * pr k S.card E.card := by
  have hle : S.card + E.card ≤ 2 * k + 1 := by
    rw [← card_union_of_disjoint hd]; simpa using card_le_univ (S ∪ E)
  have h := orbit_sum (G := Equiv.Perm (Fin (2 * k + 1))) (dpairs (2 * k + 1) S.card E.card)
    (fun σ ω h => by
      simp only [dpairs, mem_filter, mem_univ, true_and] at h ⊢
      refine ⟨by rw [Prod.smul_fst, card_smul_finset, h.1],
        by rw [Prod.smul_snd, card_smul_finset, h.2.1], ?_⟩
      have := h.2.2
      rw [Finset.disjoint_left] at this ⊢
      intro x hx hx'
      rw [Prod.smul_fst, mem_smul_finset] at hx
      rw [Prod.smul_snd, mem_smul_finset] at hx'
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, hz, hz'⟩ := hx'
      have : z = y := σ.injective hz'
      subst this; exact this hy hz)
    (fun ω h ω' h' => by
      simp only [dpairs, mem_filter, mem_univ, true_and] at h h'
      obtain ⟨σ, h1, h2⟩ := exists_perm_pair h.2.2 h'.2.2 (h.1.trans h'.1.symm)
        (h.2.1.trans h'.2.1.symm)
      exact ⟨σ, Prod.ext h1 h2⟩)
    (fun q => if IsArc q.1 ∧ IsArc q.2 then (1 : ℚ) else 0) (ω₀ := (S, E))
    (by simp [dpairs, hd])
  rw [Fintype.card_perm, Fintype.card_fin, sum_boole, sum_boole, card_dpairs] at h
  simp only [Prod.smul_fst, Prod.smul_snd] at h
  have h2 := card_arc_pairs (n := 2 * k + 1) h0 h1 hle
  have h2' : (((dpairs (2 * k + 1) S.card E.card).filter
      fun q => IsArc q.1 ∧ IsArc q.2).card : ℚ) ≤
      (2 * k + 1) * ((2 * k + 1 - S.card - E.card : ℕ) + 1) := by exact_mod_cast h2
  have hf : (0 : ℚ) ≤ (2 * k + 1).factorial := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2' hf
  rw [← h] at h3
  have hp : (0 : ℚ) < ((2 * k + 1).choose S.card * (2 * k + 1 - S.card).choose E.card : ℕ) := by
    have h4 := Nat.choose_pos (n := 2 * k + 1) (k := S.card) (by omega)
    have h5 := Nat.choose_pos (n := 2 * k + 1 - S.card) (k := E.card) (by omega)
    exact_mod_cast Nat.mul_pos h4 h5
  unfold pr
  push_cast at h3 hp ⊢
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
  exact h3

section
variable {f : Finset (Fin (2 * k + 1)) → ℕ} (hf : Good f) {R : ℕ → Finset (Fin (2 * k + 1))}
  (hR : IsRep f R)
include hf hR

theorem average_w {tot : ℕ} (hk : 2 ≤ k) {g : ℚ} (hg : 0 ≤ g) {lam nu : ℕ → ℕ → ℚ}
    (hlam : ∀ a e, 0 ≤ lam a e) (hnu : ∀ a e, 0 ≤ nu a e)
    {c : ℕ → ℚ} (hc : ∀ a, 0 ≤ c a) (hP : PerCycleW tot k g c lam nu) (I T L : Finset ℕ) (hI : I ⊆ colours f) (hT : T ⊆ colours f)
    (hL : L ⊆ colours f) (hLs : ∀ i ∈ L, (R i).card = 1) (htot : 2 * k ≤ tot + L.card ∨ (2 * k ≤ tot + 2 ∧ ∃ α, ∀ x, f {x} = α))
    (hIs : ∀ i ∈ I, 2 ≤ (R i).card ∧ (R i).card < k) (hTs : ∀ i ∈ T, (R i).card = k)
    (z : ℕ → ℕ → ℚ) (hz : ∀ u a, 0 ≤ z u a)
    (hz1 : ∀ a e, 2 ≤ a → a < k → a ≤ e → e ≤ k → 2 * a + e ≤ 2 * k + 1 →
      lam a e * pr k a e ≤ z (2 * k + 1 - a - e) a ∧
      (e < k → lam a e * pr k a e ≤ z (2 * k + 1 - a - e) e))
    (hz2 : ∀ a e, 2 ≤ a → 2 * a ≤ e → e ≤ k → nu a e * pr k a (2 * k + 1 - e) ≤ z (e - a) a) :
    ∑ i ∈ I, c (R i).card + g * T.card ≤ g * (2 * k).choose (k + 1) +
      ∑ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I ∧ D ≠ R (f D)), z D.card (R (f D)).card := by
  classical
  have hdis : Disjoint I T := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := hIs i h1; have := hTs i h2; omega
  set U := I ∪ T with hU
  have hUc : U ⊆ colours f := union_subset hI hT
  have hUs : ∀ i ∈ U, 2 ≤ (R i).card ∧ (R i).card ≤ k := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · have := hIs i h; omega
    · have := hTs i h; omega
  have hIU : ∀ i ∈ U, (R i).card < k → i ∈ I := by
    intro i hi h
    rcases mem_union.1 hi with h' | h'
    · exact h'
    · have := hTs i h'; omega
  let V : Equiv.Perm (Fin (2 * k + 1)) → Finset ℕ := fun σ => U.filter fun i => IsArc (σ • R i)
  let Pd := (U ×ˢ U).filter fun q => before R q.1 q.2 ∧ Disjoint (R q.1) (R q.2)
  let Pn := (U ×ˢ U).filter fun q => before R q.1 q.2 ∧ R q.1 ⊆ R q.2
  have hdisj : ∀ (σ : Equiv.Perm (Fin (2 * k + 1))) (A E : Finset (Fin (2 * k + 1))),
      Disjoint (σ • A) (σ • E) ↔ Disjoint A E := by
    intro σ A E
    simp only [Finset.disjoint_left]
    constructor
    · intro h x hx hx'
      exact h (smul_mem_smul_finset hx) (smul_mem_smul_finset hx')
    · intro h x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_smul_finset.1 hx
      obtain ⟨z, hz, hz'⟩ := mem_smul_finset.1 hx'
      have : z = y := σ.injective hz'
      subst this; exact h hy hz
  have hbef : ∀ (σ : Equiv.Perm (Fin (2 * k + 1))) (i j : ℕ),
      before (fun i => σ • R i) i j ↔ before R i j := by
    intro σ i j; unfold before; simp only [card_smul_finset]
  have hsc : ∀ (σ : Equiv.Perm (Fin (2 * k + 1))) (A : Finset (Fin (2 * k + 1))),
      σ • Aᶜ = (σ • A)ᶜ := by
    intro σ A
    ext x
    simp only [mem_compl, mem_smul_finset]
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
      exact hy (σ.injective h ▸ hy')
    · intro h
      refine ⟨σ⁻¹ • x, fun h' => h ⟨_, h', by simp⟩, by simp⟩
  have hgal : ∀ σ : Equiv.Perm (Fin (2 * k + 1)), (V σ).card ≤ tot := by
    intro σ
    have hg : Good fun S => f (σ⁻¹ • S) := by
      constructor
      · intro S h0 h1
        simp only [hsc]
        refine hf.compl _ ?_ ?_
        · simpa [smul_finset_eq_empty] using h0
        · intro h; apply h1
          rw [← smul_inv_smul σ S, h, smul_finset_univ]
      · intro A D hA hD hd hu hne
        simp only [smul_finset_union]
        refine hf.tri _ _ (by simpa [smul_finset_eq_empty] using hA)
          (by simpa [smul_finset_eq_empty] using hD) ((hdisj _ _ _).2 hd) ?_ hne
        intro h; apply hu
        rw [← smul_finset_union] at h
        rw [← smul_inv_smul σ (A ∪ D), h, smul_finset_univ]
    have hgen : ∀ L : Finset ℕ, L ⊆ colours f → (∀ i ∈ L, (R i).card = 1) →
        (V σ ∪ L).card = (V σ).card + L.card ∧ ∀ i ∈ V σ ∪ L, IsArc (σ • R i) ∧ σ • R i ≠ ∅ ∧
          σ • R i ≠ univ ∧ f (σ⁻¹ • σ • R i) = i := by
      intro L hL hLs
      have hVL : Disjoint (V σ) L := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := hUs i (mem_filter.1 h1).1; have := hLs i h2; omega
      refine ⟨card_union_of_disjoint hVL, fun i hi => ?_⟩
      have h2 : IsArc (σ • R i) := by
        rcases mem_union.1 hi with h | h
        · exact (mem_filter.1 h).2
        · obtain ⟨x, hx⟩ := card_eq_one.1 (hLs i h)
          refine ⟨σ x, ?_⟩
          rw [hx, card_smul_finset, card_singleton]
          ext y
          rw [mem_arc, smul_finset_singleton, mem_singleton]
          constructor
          · rintro rfl
            have : pos (σ x) (σ • x) = 0 := pos_self _
            omega
          · intro h
            have h' : pos (σ x) y = pos (σ x) (σ x) := by rw [pos_self]; omega
            exact pos_inj h'
      have h1 : i ∈ colours f := by
        rcases mem_union.1 hi with h | h
        · exact hUc (mem_filter.1 h).1
        · exact hL h
      obtain ⟨a1, a2, a3, -⟩ := hR i h1
      refine ⟨h2, by simpa [smul_finset_eq_empty] using a1, ?_, by simp only [inv_smul_smul]; exact a3⟩
      intro h; apply a2
      rw [← inv_smul_smul σ (R i), h, smul_finset_univ]
    rcases htot with htot | ⟨htot, α, hα⟩
    · obtain ⟨h1, h2⟩ := hgen L hL hLs
      have := card_arc_colours hg (by omega) (V σ ∪ L) (fun i => σ • R i) h2
      omega
    · have hsne : ({0} : Finset (Fin (2 * k + 1))) ≠ univ := by
        intro h
        have := congrArg card h
        rw [card_singleton, card_univ, Fintype.card_fin] at this; omega
      have hαc : α ∈ colours f := mem_colours.2 ⟨{0}, singleton_ne_empty _, hsne, hα 0⟩
      have hα1 : (R α).card = 1 := by
        obtain ⟨a1, a2, a3, a4⟩ := hR α hαc
        have h1 := a4 {0} (singleton_ne_empty _) hsne (hα 0)
        have h2 := card_pos.2 (nonempty_iff_ne_empty.2 a1)
        rw [card_singleton] at h1; omega
      obtain ⟨h1, h2⟩ := hgen {α} (by simpa using hαc) (by simpa using hα1)
      have := card_arc_colours_odd hg (by omega) (α := α) (fun x => by
        rw [smul_finset_singleton]; exact hα _) (V σ ∪ {α}) (fun i => σ • R i) h2
      rw [h1, card_singleton] at this
      omega
  -- one cyclic order
  have hone : ∀ σ : Equiv.Perm (Fin (2 * k + 1)),
      ∑ i ∈ I, (if IsArc (σ • R i) then c (R i).card * wt k (R i).card else 0) +
        g * ∑ i ∈ T, (if IsArc (σ • R i) then wt k (R i).card else 0) ≤
      g * (2 * k).choose (k + 1) +
      ∑ q ∈ Pd, (if IsArc (σ • R q.1) ∧ IsArc (σ • R q.2) then lam (R q.1).card (R q.2).card else 0) +
      ∑ q ∈ Pn, (if IsArc (σ • R q.1) ∧ IsArc (σ • R q.2) then nu (R q.1).card (R q.2).card else 0) := by
    intro σ
    have h := hP (V σ) (fun i => σ • R i) (hgal σ) ?_ ?_ ?_
    · simp only [card_smul_finset, smul_finset_subset_smul_finset_iff, hdisj, hbef] at h
      convert h using 2
      · rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [V, hU, mem_filter, mem_union]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨Or.inl h1, h2⟩, (hIs i h1).2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨hIU i (mem_union.2 h1) h3, h2⟩
      · congr 1
        rw [← sum_filter]
        refine sum_congr ?_ fun i hi => ?_
        · ext i
          simp only [V, hU, mem_filter, mem_union]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨⟨Or.inr h1, h2⟩, hTs i h1⟩
          · rintro ⟨⟨h1 | h1, h2⟩, h3⟩
            · have := hIs i h1; omega
            · exact ⟨h1, h2⟩
        · rw [mem_filter] at hi; rw [hi.2]
      · congr 1
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext q
        simp only [Pd, V, mem_filter, mem_product]; tauto
      · rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext q
        simp only [Pn, V, mem_filter, mem_product]; tauto
    · intro i hi
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      simp only [card_smul_finset]
      exact ⟨h2, hUs i h1⟩
    · intro i hi j hj hb hd
      simp only [card_smul_finset]
      rw [hbef] at hb; simp only [hdisj] at hd
      have := disj_size hf hR (hUc (mem_filter.1 hi).1) (hUc (mem_filter.1 hj).1) hb hd
      simpa using this
    · intro i hi j hj hb hd
      simp only [card_smul_finset]
      rw [hbef] at hb; simp only [smul_finset_subset_smul_finset_iff] at hd
      exact nested_size hf hR (hUc (mem_filter.1 hi).1) (hUc (mem_filter.1 hj).1) hb.ne hd
  -- sum over all orders
  have hsum := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin (2 * k + 1))))) => hone σ
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [sum_comm, sum_comm (t := T), sum_comm (t := Pd), sum_comm (t := Pn)] at hsum
  simp only [← sum_filter, sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin]
    at hsum
  set N : ℚ := ((2 * k + 1).factorial : ℚ) with hN
  have hNpos : 0 < N := by positivity
  have hlt : ∀ i ∈ U, 0 < (R i).card ∧ (R i).card < 2 * k + 1 := by
    intro i hi; have := hUs i hi; omega
  have l1 : N * ∑ i ∈ I, c (R i).card ≤ ∑ i ∈ I, (((univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter
      fun σ => IsArc (σ • R i)).card : ℚ) * (c (R i).card * wt k (R i).card) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := hlt i (mem_union_left _ hi)
    have h := mul_le_mul_of_nonneg_left (card_vis_ge _ this.1 this.2) (hc (R i).card)
    linarith
  have l2 : N * T.card ≤ ∑ i ∈ T, (((univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter
      fun σ => IsArc (σ • R i)).card : ℚ) * wt k (R i).card := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun i hi => ?_
    have := hlt i (mem_union_right _ hi)
    rw [mul_comm]; exact card_vis_ge _ this.1 this.2
  -- the pairs
  have hbk : ∀ i ∈ U, ∀ j ∈ U, before R i j → (R i).card < k ∨ (R i).card = k ∧ (R j).card = k := by
    intro i hi j hj hb
    have := hUs i hi; have := hUs j hj; unfold before at hb; omega
  have hthc : ∀ q ∈ U ×ˢ U, before R q.1 q.2 → (R q.1 ⊆ R q.2 ∨ Disjoint (R q.1) (R q.2)) →
      f (third R q) = q.1 ∨ (f (third R q) = q.2 ∧ (R q.2).card < k ∧ Disjoint (R q.1) (R q.2)) := by
    rintro ⟨i, j⟩ hq a3 a4
    obtain ⟨a1, a2⟩ := mem_product.1 hq
    simp only at a1 a2 a3 a4 ⊢
    obtain ⟨c1, c2, c3⟩ := third_spec hf hR (hUc a1) (hUc a2) a3.ne a4
    have s1 := hUs _ a1; have s2 := hUs _ a2
    rcases c3 with ⟨c3, -⟩ | ⟨c3, -, c4⟩
    · exact Or.inl c3
    · refine Or.inr ⟨c3, ?_, c4⟩
      have hns : ¬ R i ⊆ R j := by
        intro h
        have h5 := disjoint_self_iff_empty _ |>.1 (c4.mono_right h)
        rw [h5] at s1; simp at s1
      have := (hR j (hUc a2)).2.2.2 _ c1 c2 c3
      unfold third at this
      rw [ite_eq_right hns, card_compl, card_union_of_disjoint c4, Fintype.card_fin] at this
      omega
  have r1 : ∀ q ∈ Pd, (((univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter
      fun σ => IsArc (σ • R q.1) ∧ IsArc (σ • R q.2)).card : ℚ) * lam (R q.1).card (R q.2).card ≤
      N * z (third R q).card (R (f (third R q))).card := by
    intro q hq
    simp only [Pd, mem_filter, mem_product] at hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    have a1 := hUs _ h1; have a2 := hUs _ h2
    have a3 := disj_size hf hR (hUc h1) (hUc h2) h3 h4
    rw [Fintype.card_fin] at a3
    have a4 : (R q.1).card ≤ (R q.2).card := by unfold before at h3; omega
    have hns : ¬ R q.1 ⊆ R q.2 := by
      intro h
      have h5 := disjoint_self_iff_empty _ |>.1 (h4.mono_right h)
      rw [h5] at a1; simp at a1
    have e : (third R q).card = 2 * k + 1 - (R q.1).card - (R q.2).card := by
      unfold third
      rw [ite_eq_right hns, card_compl, card_union_of_disjoint h4, Fintype.card_fin]; omega
    have b1 := card_pair_vis_le (R q.1) (R q.2) h4 (by omega) (by omega)
    have b2 : lam (R q.1).card (R q.2).card * pr k (R q.1).card (R q.2).card ≤
        z (third R q).card (R (f (third R q))).card := by
      have b2 := hz1 _ _ a1.1 (by omega) a4 a2.2 a3
      rw [e]
      rcases hthc q (mem_product.2 ⟨h1, h2⟩) h3 (Or.inr h4) with h | ⟨h, h', -⟩
      · rw [h]; exact b2.1
      · rw [h]; exact b2.2 h'
    calc _ ≤ N * pr k (R q.1).card (R q.2).card * lam (R q.1).card (R q.2).card :=
          mul_le_mul_of_nonneg_right b1 (hlam _ _)
      _ = N * (lam (R q.1).card (R q.2).card * pr k (R q.1).card (R q.2).card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 hNpos.le
  have r2 : ∀ q ∈ Pn, (((univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter
      fun σ => IsArc (σ • R q.1) ∧ IsArc (σ • R q.2)).card : ℚ) * nu (R q.1).card (R q.2).card ≤
      N * z (third R q).card (R (f (third R q))).card := by
    intro q hq
    simp only [Pn, mem_filter, mem_product] at hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    have a1 := hUs _ h1; have a2 := hUs _ h2
    have a3 := nested_size hf hR (hUc h1) (hUc h2) h3.ne h4
    have e : (third R q).card = (R q.2).card - (R q.1).card := by
      unfold third
      rw [ite_eq_left h4, card_sdiff_of_subset h4]
    have hd : Disjoint (R q.1) (R q.2)ᶜ := disjoint_compl_right.mono_left h4
    have hc : (R q.2)ᶜ.card = 2 * k + 1 - (R q.2).card := by rw [card_compl, Fintype.card_fin]
    have b1 := card_pair_vis_le (R q.1) (R q.2)ᶜ hd (by omega) (by omega)
    have b2 : nu (R q.1).card (R q.2).card * pr k (R q.1).card (2 * k + 1 - (R q.2).card) ≤
        z (third R q).card (R (f (third R q))).card := by
      rw [e]
      rcases hthc q (mem_product.2 ⟨h1, h2⟩) h3 (Or.inl h4) with h | ⟨h, h', h5⟩
      · rw [h]; exact hz2 _ _ a1.1 a3 a2.2
      · have h6 := disjoint_self_iff_empty _ |>.1 (h5.mono_right h4)
        rw [h6] at a1; simp at a1
    have b3 : ((univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter
        fun σ => IsArc (σ • R q.1) ∧ IsArc (σ • R q.2)).card ≤
        ((univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter
        fun σ => IsArc (σ • R q.1) ∧ IsArc (σ • (R q.2)ᶜ)).card := by
      refine card_le_card fun σ hσ => ?_
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      refine ⟨hσ.1, ?_⟩
      rw [hsc]
      refine hσ.2.compl ?_
      intro h
      have := congrArg card h
      rw [card_smul_finset, card_univ, Fintype.card_fin] at this
      omega
    rw [hc] at b1
    calc _ ≤ N * pr k (R q.1).card (2 * k + 1 - (R q.2).card) * nu (R q.1).card (R q.2).card :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.2 b3).trans b1) (hnu _ _)
      _ = N * (nu (R q.1).card (R q.2).card * pr k (R q.1).card (2 * k + 1 - (R q.2).card)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 hNpos.le
  have hPdn : Disjoint Pd Pn := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Pd, Pn, mem_filter, mem_product] at h1 h2
    have h5 := disjoint_self_iff_empty _ |>.1 (h1.2.2.mono_right h2.2.2)
    have := hUs _ h1.1.1
    rw [h5] at this; simp at this
  have hPm : ∀ q ∈ Pd ∪ Pn, q.1 ∈ U ∧ q.2 ∈ U ∧ before R q.1 q.2 ∧
      (R q.1 ⊆ R q.2 ∨ Disjoint (R q.1) (R q.2)) := by
    intro q hq
    simp only [Pd, Pn, mem_union, mem_filter, mem_product] at hq
    tauto
  have hthird : ∑ q ∈ Pd ∪ Pn, z (third R q).card (R (f (third R q))).card ≤
      ∑ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I ∧ D ≠ R (f D)),
        z D.card (R (f D)).card := by
    have hinj : Set.InjOn (third R) (Pd ∪ Pn : Finset (ℕ × ℕ)) := by
      intro q hq q' hq' h
      obtain ⟨a1, a2, a3, a4⟩ := hPm q hq
      obtain ⟨b1, b2, b3, b4⟩ := hPm q' hq'
      exact third_inj hf hR (hUc a1) (hUc a2) (hUc b1) (hUc b2) a3 b3 a4 b4 h
    rw [← sum_image (f := fun D : Finset (Fin (2 * k + 1)) => z D.card (R (f D)).card) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hz _ _
    intro D hD
    obtain ⟨⟨i, j⟩, hq, rfl⟩ := mem_image.1 hD
    obtain ⟨a1, a2, a3, a4⟩ := hPm _ hq
    simp only at a1 a2 a3 a4
    obtain ⟨c1, c2, c3⟩ := third_spec hf hR (hUc a1) (hUc a2) a3.ne a4
    have hself : ∀ S : Finset (Fin (2 * k + 1)), Disjoint (third R (i, j)) S → third R (i, j) ≠ S := by
      intro S h h'
      rw [← h'] at h; exact c1 (disjoint_self_iff_empty _ |>.1 h)
    have hdi : Disjoint (third R (i, j)) (R i) := by
      unfold third
      split_ifs
      · exact sdiff_disjoint
      · exact disjoint_compl_left.mono_right subset_union_left
    refine mem_filter.2 ⟨mem_proper.2 ⟨c1, c2⟩, ?_⟩
    have s1 := hUs _ a1; have s2 := hUs _ a2
    have hi : (R i).card < k := by
      rcases hbk _ a1 _ a2 a3 with h | ⟨h, h'⟩
      · exact h
      · rcases a4 with h4 | h4
        · have := nested_size hf hR (hUc a1) (hUc a2) a3.ne h4; omega
        · have := disj_size hf hR (hUc a1) (hUc a2) a3 h4
          rw [Fintype.card_fin] at this; omega
    rcases c3 with ⟨c3, -⟩ | ⟨c3, -, c4⟩
    · rw [c3]; exact ⟨hIU i a1 hi, hself _ hdi⟩
    · rw [c3]
      refine ⟨hIU j a2 ?_, hself _ ?_⟩
      swap
      · have hns : ¬ R i ⊆ R j := by
          intro h
          have h5 := disjoint_self_iff_empty _ |>.1 (c4.mono_right h)
          rw [h5] at s1; simp at s1
        unfold third
        rw [ite_eq_right hns]
        exact disjoint_compl_left.mono_right subset_union_right
      by_contra hj
      have hns : ¬ R i ⊆ R j := by
        intro h
        have h5 := disjoint_self_iff_empty _ |>.1 (c4.mono_right h)
        rw [h5] at s1; simp at s1
      have := (hR j (hUc a2)).2.2.2 _ c1 c2 c3
      unfold third at this
      rw [ite_eq_right hns, card_compl, card_union_of_disjoint c4, Fintype.card_fin] at this
      omega
  have r3 := sum_le_sum r1
  have r4 := sum_le_sum r2
  rw [← mul_sum] at r3 r4
  rw [sum_union hPdn] at hthird
  have t1 := mul_le_mul_of_nonneg_left l2 hg
  have t2 := mul_le_mul_of_nonneg_left hthird hNpos.le
  rw [mul_add] at t2
  refine le_of_mul_le_mul_left ?_ hNpos
  linarith

theorem average_gen {tot : ℕ} (hk : 2 ≤ k) {g : ℚ} (hg : 0 ≤ g) {lam nu : ℕ → ℕ → ℚ}
    (hlam : ∀ a e, 0 ≤ lam a e) (hnu : ∀ a e, 0 ≤ nu a e)
    (hP : PerCycleT tot k g lam nu) (I T L : Finset ℕ) (hI : I ⊆ colours f) (hT : T ⊆ colours f)
    (hL : L ⊆ colours f) (hLs : ∀ i ∈ L, (R i).card = 1) (htot : 2 * k ≤ tot + L.card)
    (hIs : ∀ i ∈ I, 2 ≤ (R i).card ∧ (R i).card < k) (hTs : ∀ i ∈ T, (R i).card = k)
    (z : ℕ → ℕ → ℚ) (hz : ∀ u a, 0 ≤ z u a)
    (hz1 : ∀ a e, 2 ≤ a → a < k → a ≤ e → e ≤ k → 2 * a + e ≤ 2 * k + 1 →
      lam a e * pr k a e ≤ z (2 * k + 1 - a - e) a ∧
      (e < k → lam a e * pr k a e ≤ z (2 * k + 1 - a - e) e))
    (hz2 : ∀ a e, 2 ≤ a → 2 * a ≤ e → e ≤ k → nu a e * pr k a (2 * k + 1 - e) ≤ z (e - a) a) :
    (I.card : ℚ) + g * T.card ≤ g * (2 * k).choose (k + 1) +
      ∑ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I), z D.card (R (f D)).card := by
  have h := average_w hf hR hk hg hlam hnu (c := fun _ => 1) (fun _ => zero_le_one) (perCycleT_iff.1 hP)
    I T L hI hT hL hLs (Or.inl htot) hIs hTs z hz hz1 hz2
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hz _ _))
  intro D hD
  rw [mem_filter] at hD ⊢
  exact ⟨hD.1, hD.2.1⟩

theorem average (hk : 2 ≤ k) {g : ℚ} (hg : 0 ≤ g) {lam nu : ℕ → ℕ → ℚ}
    (hlam : ∀ a e, 0 ≤ lam a e) (hnu : ∀ a e, 0 ≤ nu a e)
    (hP : PerCycle k g lam nu) (I T : Finset ℕ) (hI : I ⊆ colours f) (hT : T ⊆ colours f)
    (hIs : ∀ i ∈ I, 2 ≤ (R i).card ∧ (R i).card < k) (hTs : ∀ i ∈ T, (R i).card = k)
    (z : ℕ → ℚ) (hz : ∀ u, 0 ≤ z u)
    (hz1 : ∀ a e, 2 ≤ a → a < k → a ≤ e → e ≤ k → 2 * a + e ≤ 2 * k + 1 →
      lam a e * pr k a e ≤ z (2 * k + 1 - a - e))
    (hz2 : ∀ a e, 2 ≤ a → 2 * a ≤ e → e ≤ k → nu a e * pr k a (2 * k + 1 - e) ≤ z (e - a)) :
    (I.card : ℚ) + g * T.card ≤ g * (2 * k).choose (k + 1) +
      ∑ D ∈ (proper (Fin (2 * k + 1))).filter (fun D => f D ∈ I), z D.card :=
  average_gen hf hR hk hg hlam hnu hP I T ∅ hI hT (empty_subset _) (by simp) (by simp) hIs hTs
    (fun u _ => z u) (fun u _ => hz u) (fun a e a1 a2 a3 a4 a5 => ⟨hz1 a e a1 a2 a3 a4 a5, fun _ =>
      hz1 a e a1 a2 a3 a4 a5⟩) hz2
end

end ArStar
