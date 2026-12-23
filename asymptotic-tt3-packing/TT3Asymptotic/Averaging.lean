module

public import TT3Asymptotic.Defs
public import FracTT3.Basic

public section

/-!
# Averaging fractional packings over small samples

For every map `σ : Fin s → Fin n` pull the tournament back along `σ`. If `σ` is injective, take a
fractional packing of the pulled-back tournament of weight at least `s(s-3)/6`, and otherwise take
zero. The normalized sum over all `n^s` maps is a fractional packing of the original tournament in
which every single triple has weight `O(s/n)`. Sampling with replacement keeps all counts equal to
powers of `n`; it costs only a factor `1 - s²/n` in the total.
-/

namespace TT3Asymptotic

open Finset

variable {n s : ℕ}

/-- A family of maps that are determined by their values off `A` has at most `n^(s-#A)` members. -/
lemma card_le_pow_of_determined (A : Finset (Fin s)) (S : Finset (Fin s → Fin n))
    (h : ∀ σ ∈ S, ∀ τ ∈ S, (∀ i, i ∉ A → σ i = τ i) → σ = τ) :
    S.card ≤ n ^ (s - A.card) := by
  classical
  have h1 : S.card ≤ (univ : Finset ({i // i ∉ A} → Fin n)).card := by
    refine card_le_card_of_injOn (fun σ i => σ i.1) (fun _ _ => by simp) ?_
    intro σ hσ τ hτ hst
    exact h σ hσ τ hτ (fun i hi => congrFun hst ⟨i, hi⟩)
  refine h1.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl]
  simp

lemma card_pair_le {a b : Fin s} (hab : a ≠ b) (u v : Fin n) :
    (univ.filter fun σ : Fin s → Fin n => σ a = u ∧ σ b = v).card ≤ n ^ (s - 2) := by
  have h := card_le_pow_of_determined (n := n) ({a, b} : Finset (Fin s))
    (univ.filter fun σ : Fin s → Fin n => σ a = u ∧ σ b = v) (by
      intro σ hσ τ hτ hst
      simp only [mem_filter, mem_univ, true_and] at hσ hτ
      funext i
      by_cases ha : i = a
      · rw [ha, hσ.1, hτ.1]
      by_cases hb : i = b
      · rw [hb, hσ.2, hτ.2]
      exact hst i (by simp [ha, hb]))
  rwa [card_pair hab] at h

lemma card_triple_le {a b c : Fin s} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u v z : Fin n) :
    (univ.filter fun σ : Fin s → Fin n => σ a = u ∧ σ b = v ∧ σ c = z).card ≤ n ^ (s - 3) := by
  have h := card_le_pow_of_determined (n := n) ({a, b, c} : Finset (Fin s))
    (univ.filter fun σ : Fin s → Fin n => σ a = u ∧ σ b = v ∧ σ c = z) (by
      intro σ hσ τ hτ hst
      simp only [mem_filter, mem_univ, true_and] at hσ hτ
      funext i
      by_cases ha : i = a
      · rw [ha, hσ.1, hτ.1]
      by_cases hb : i = b
      · rw [hb, hσ.2.1, hτ.2.1]
      by_cases hc : i = c
      · rw [hc, hσ.2.2, hτ.2.2]
      exact hst i (by simp [ha, hb, hc]))
  rwa [card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩] at h

lemma card_collision_le {a b : Fin s} (hab : a ≠ b) :
    (univ.filter fun σ : Fin s → Fin n => σ a = σ b).card ≤ n ^ (s - 1) := by
  have h := card_le_pow_of_determined (n := n) ({a} : Finset (Fin s))
    (univ.filter fun σ : Fin s → Fin n => σ a = σ b) (by
      intro σ hσ τ hτ hst
      simp only [mem_filter, mem_univ, true_and] at hσ hτ
      funext i
      by_cases ha : i = a
      · rw [ha, hσ, hτ]; exact hst b (by simpa using hab.symm)
      exact hst i (by simpa using ha))
  simpa using h

/-- Most maps are injective. -/
lemma card_injective_ge :
    n ^ s ≤ (univ.filter fun σ : Fin s → Fin n => Function.Injective σ).card
      + (s * s - s) * n ^ (s - 1) := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin s → Fin n)))
    (fun σ => Function.Injective σ)
  have h2 : (univ.filter fun σ : Fin s → Fin n => ¬ Function.Injective σ).card
      ≤ (s * s - s) * n ^ (s - 1) := by
    have hsub : (univ.filter fun σ : Fin s → Fin n => ¬ Function.Injective σ) ⊆
        (univ : Finset (Fin s)).offDiag.biUnion
          (fun p => univ.filter fun σ : Fin s → Fin n => σ p.1 = σ p.2) := by
      intro σ hσ
      simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hσ
      obtain ⟨a, b, h, hne⟩ := hσ
      simp only [mem_biUnion, mem_offDiag, mem_univ, true_and, mem_filter]
      exact ⟨(a, b), hne, h⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ (n ^ (s - 1)) ?_).trans ?_
    · intro p hp
      exact card_collision_le (by simpa using hp)
    · simp [offDiag_card]
  have h3 : (univ : Finset (Fin s → Fin n)).card = n ^ s := by simp
  omega

/-- The image of an ordered triple under a map. -/
def push (σ : Fin s → Fin n) (t : Fin s × Fin s × Fin s) : Fin n × Fin n × Fin n :=
  (σ t.1, σ t.2.1, σ t.2.2)

/-- One sample. The load bound holds for every ordered pair, with `0` on the diagonal. -/
lemma sample (adj : Fin n → Fin n → Prop) (hT : IsTournament adj) (σ : Fin s → Fin n) :
    ∃ phi : Fin s × Fin s × Fin s → ℝ,
      (∀ t, 0 ≤ phi t) ∧ (∀ t, ¬ TT adj (push σ t) → phi t = 0) ∧
      (∀ p : Fin s × Fin s, ∑ t, phi t * FracTT3.arcInd t p ≤ if p.1 ≠ p.2 then 1 else 0) ∧
      (Function.Injective σ → (s : ℝ) * (s - 3) / 6 ≤ ∑ t, phi t) := by
  classical
  by_cases hσ : Function.Injective σ
  · obtain ⟨phi, h0, h1, h2, h3⟩ := FracTT3.frac_packing_ceil (fun a b => adj (σ a) (σ b))
      (fun u => hT.1 _) (fun u v huv => hT.2 _ _ (fun h => huv (hσ h)))
    refine ⟨phi, h0, fun t ht => h1 t ht, ?_, fun _ => (Int.le_ceil _).trans h3⟩
    rintro ⟨a, b⟩
    by_cases hab : adj (σ a) (σ b)
    · have hne : a ≠ b := by rintro rfl; exact hT.1 _ hab
      simpa [hne] using h2 a b hab
    · have hz : ∑ t, phi t * FracTT3.arcInd t (a, b) = 0 := by
        refine sum_eq_zero fun t _ => ?_
        by_cases ht : FracTT3.TT (fun a b => adj (σ a) (σ b)) t
        · have : FracTT3.arcInd t (a, b) = 0 := by
            unfold FracTT3.arcInd
            rw [ite_eq_right, ite_eq_right, ite_eq_right]
            · simp
            · rintro h; simp only [Prod.mk.injEq] at h; exact hab (h.1 ▸ h.2 ▸ ht.2.2)
            · rintro h; simp only [Prod.mk.injEq] at h; exact hab (h.1 ▸ h.2 ▸ ht.2.1)
            · rintro h; simp only [Prod.mk.injEq] at h; exact hab (h.1 ▸ h.2 ▸ ht.1)
          rw [this, mul_zero]
        · rw [h1 t ht, zero_mul]
      rw [hz]; split_ifs <;> norm_num
  · refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, ?_, fun h => absurd h hσ⟩
    intro p; simp only [zero_mul, sum_const_zero]; split_ifs <;> norm_num

lemma arcInd_nonneg (t : Fin s × Fin s × Fin s) (p : Fin s × Fin s) :
    0 ≤ FracTT3.arcInd t p := by
  unfold FracTT3.arcInd; positivity

lemma one_le_arcInd {t : Fin s × Fin s × Fin s} {p : Fin s × Fin s} (h : p ∈ arcs t) :
    1 ≤ FracTT3.arcInd t p := by
  simp only [arcs, mem_insert, mem_singleton] at h
  unfold FracTT3.arcInd
  have e (q : Prop) [Decidable q] : (0 : ℝ) ≤ if q then 1 else 0 := by split_ifs <;> norm_num
  rcases h with h | h | h
  · rw [ite_eq_left h]; linarith [e (p = (t.2.1, t.2.2)), e (p = (t.1, t.2.2))]
  · rw [ite_eq_left h]; linarith [e (p = (t.1, t.2.1)), e (p = (t.1, t.2.2))]
  · rw [ite_eq_left h]; linarith [e (p = (t.1, t.2.1)), e (p = (t.2.1, t.2.2))]

lemma mem_arcs_push {σ : Fin s → Fin n} {t : Fin s × Fin s × Fin s} {x : Fin n × Fin n}
    (h : x ∈ arcs (push σ t)) : ∃ p ∈ arcs t, σ p.1 = x.1 ∧ σ p.2 = x.2 := by
  simp only [arcs, push, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨(t.1, t.2.1), by simp [arcs], rfl, rfl⟩
  · exact ⟨(t.2.1, t.2.2), by simp [arcs], rfl, rfl⟩
  · exact ⟨(t.1, t.2.2), by simp [arcs], rfl, rfl⟩

lemma TT.distinct {adj : Fin n → Fin n → Prop} (hT : IsTournament adj)
    {t : Fin n × Fin n × Fin n} (h : TT adj t) :
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 :=
  ⟨fun e => hT.1 _ (e ▸ h.1), fun e => hT.1 _ (e ▸ h.2.2), fun e => hT.1 _ (e ▸ h.2.1)⟩

/-- **Averaged packing.** A fractional packing of transitive triples in which every triple has
weight at most `s²/((s-1)n)` and whose total is close to `n²/6`. -/
theorem exists_spread_packing (hs : 3 ≤ s) (hn : 0 < n) (adj : Fin n → Fin n → Prop)
    (hT : IsTournament adj) :
    ∃ w : Fin n × Fin n × Fin n → ℝ,
      (∀ t, 0 ≤ w t) ∧ (∀ t, ¬ TT adj t → w t = 0) ∧
      (∀ x, ∑ t ∈ univ.filter (fun t => x ∈ arcs t), w t ≤ 1) ∧
      (∀ t, w t ≤ (s : ℝ) ^ 2 / ((s - 1) * n)) ∧
      (n : ℝ) ^ 2 * ((s : ℝ) - 3) / (6 * (s - 1)) * (1 - (s : ℝ) ^ 2 / n) ≤ ∑ t, w t := by
  classical
  choose phi h0 h1 h2 h3 using sample (s := s) adj hT
  have hsR : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set N : ℝ := (s : ℝ) * (s - 1) * (n : ℝ) ^ (s - 2) with hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < s - 1 := by linarith
    positivity
  let W : Fin n × Fin n × Fin n → ℝ := fun t =>
    ∑ σ : Fin s → Fin n, ∑ t' ∈ univ.filter (fun t' => push σ t' = t), phi σ t'
  have hW0 : ∀ t, 0 ≤ W t := fun t => sum_nonneg fun σ _ => sum_nonneg fun t' _ => h0 σ t'
  -- sums of `W` over a set of triples
  have hWsum : ∀ (p : Fin n × Fin n × Fin n → Prop) [DecidablePred p],
      ∑ t ∈ univ.filter p, W t
        = ∑ σ : Fin s → Fin n, ∑ t' ∈ univ.filter (fun t' => p (push σ t')), phi σ t' := by
    intro p _
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun t' => p (push σ t')))
      (t := univ.filter p) (g := push σ) (fun t' ht' => by simpa using ht')]
    refine sum_congr rfl fun t ht => sum_congr ?_ fun _ _ => rfl
    ext t'
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ⟨fun h => ⟨h ▸ ht, h⟩, fun h => h.2⟩
  refine ⟨fun t => W t / N, fun t => div_nonneg (hW0 t) hNpos.le, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have : W t = 0 := by
      refine sum_eq_zero fun σ _ => sum_eq_zero fun t' ht' => h1 σ t' ?_
      rw [(mem_filter.mp ht').2]; exact ht
    simp [this]
  · -- loads
    intro x
    rw [← sum_div, div_le_one hNpos, hWsum (fun t => x ∈ arcs t)]
    have key : ∀ σ : Fin s → Fin n,
        ∑ t' ∈ univ.filter (fun t' => x ∈ arcs (push σ t')), phi σ t'
          ≤ ∑ p ∈ (univ : Finset (Fin s)).offDiag,
              if σ p.1 = x.1 ∧ σ p.2 = x.2 then (1 : ℝ) else 0 := by
      intro σ
      calc ∑ t' ∈ univ.filter (fun t' => x ∈ arcs (push σ t')), phi σ t'
          ≤ ∑ t', ∑ p : Fin s × Fin s, (if σ p.1 = x.1 ∧ σ p.2 = x.2 then (1 : ℝ) else 0)
              * (phi σ t' * FracTT3.arcInd t' p) := by
            rw [sum_filter]
            refine sum_le_sum fun t' _ => ?_
            have hnn : ∀ p ∈ (univ : Finset (Fin s × Fin s)),
                0 ≤ (if σ p.1 = x.1 ∧ σ p.2 = x.2 then (1 : ℝ) else 0)
                  * (phi σ t' * FracTT3.arcInd t' p) := by
              intro p _
              have := mul_nonneg (h0 σ t') (arcInd_nonneg t' p)
              split_ifs <;> simp [this]
            split_ifs with hx
            · obtain ⟨p, hp, hpx⟩ := mem_arcs_push hx
              refine le_trans ?_ (single_le_sum hnn (mem_univ p))
              rw [ite_eq_left hpx, one_mul]
              exact le_mul_of_one_le_right (h0 σ t') (one_le_arcInd hp)
            · exact sum_nonneg hnn
        _ = ∑ p : Fin s × Fin s, (if σ p.1 = x.1 ∧ σ p.2 = x.2 then (1 : ℝ) else 0)
              * ∑ t', phi σ t' * FracTT3.arcInd t' p := by
            rw [sum_comm]; simp_rw [mul_sum]
        _ ≤ ∑ p : Fin s × Fin s, (if σ p.1 = x.1 ∧ σ p.2 = x.2 then (1 : ℝ) else 0)
              * (if p.1 ≠ p.2 then 1 else 0) := by
            refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h2 σ p) ?_
            split_ifs <;> norm_num
        _ = _ := by
            have : (univ : Finset (Fin s)).offDiag
                = univ.filter (fun p : Fin s × Fin s => p.1 ≠ p.2) := by ext; simp
            rw [this, sum_filter]
            refine sum_congr rfl fun p _ => ?_
            split_ifs <;> simp
    refine (sum_le_sum fun σ _ => key σ).trans ?_
    rw [sum_comm]
    have hcount : ∀ p ∈ (univ : Finset (Fin s)).offDiag,
        ∑ σ : Fin s → Fin n, (if σ p.1 = x.1 ∧ σ p.2 = x.2 then (1 : ℝ) else 0)
          ≤ (n : ℝ) ^ (s - 2) := by
      intro p hp
      rw [sum_boole]
      exact_mod_cast card_pair_le (by simpa using hp) x.1 x.2
    refine (sum_le_card_nsmul _ _ _ hcount).trans (le_of_eq ?_)
    rw [offDiag_card, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.le_mul_self s), hN]
    push_cast; ring
  · -- single triples
    intro t
    have key : ∀ σ : Fin s → Fin n,
        ∑ t' ∈ univ.filter (fun t' => push σ t' = t), phi σ t'
          ≤ ∑ t' ∈ univ.filter (fun t' : Fin s × Fin s × Fin s =>
                t'.1 ≠ t'.2.1 ∧ t'.1 ≠ t'.2.2 ∧ t'.2.1 ≠ t'.2.2),
              if σ t'.1 = t.1 ∧ σ t'.2.1 = t.2.1 ∧ σ t'.2.2 = t.2.2 then (1 : ℝ) else 0 := by
      intro σ
      rw [sum_filter, sum_filter]
      refine sum_le_sum fun t' _ => ?_
      by_cases ht : push σ t' = t
      · rw [ite_eq_left ht]
        by_cases hz : TT adj (push σ t')
        · obtain ⟨d1, d2, d3⟩ := hz.distinct hT
          have hd : t'.1 ≠ t'.2.1 ∧ t'.1 ≠ t'.2.2 ∧ t'.2.1 ≠ t'.2.2 :=
            ⟨fun e => d1 (congrArg σ e), fun e => d2 (congrArg σ e), fun e => d3 (congrArg σ e)⟩
          rw [ite_eq_left hd, ite_eq_left (by rw [← ht]; exact ⟨rfl, rfl, rfl⟩)]
          have hle := h2 σ (t'.1, t'.2.1)
          rw [ite_eq_left hd.1] at hle
          refine le_trans ?_ hle
          refine le_trans ?_ (single_le_sum
            (fun q _ => mul_nonneg (h0 σ q) (arcInd_nonneg q _)) (mem_univ t'))
          exact le_mul_of_one_le_right (h0 σ t') (one_le_arcInd (by simp [arcs]))
        · rw [h1 σ t' hz]; split_ifs <;> norm_num
      · rw [ite_eq_right ht]; split_ifs <;> norm_num
    have hWt : W t ≤ (s : ℝ) ^ 3 * (n : ℝ) ^ (s - 3) := by
      refine (sum_le_sum fun σ _ => key σ).trans ?_
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ ((n : ℝ) ^ (s - 3)) ?_).trans ?_
      · intro t' ht'
        simp only [mem_filter, mem_univ, true_and] at ht'
        rw [sum_boole]
        exact_mod_cast card_triple_le ht'.1 ht'.2.1 ht'.2.2 t.1 t.2.1 t.2.2
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (univ.filter (fun t' : Fin s × Fin s × Fin s =>
            t'.1 ≠ t'.2.1 ∧ t'.1 ≠ t'.2.2 ∧ t'.2.1 ≠ t'.2.2)).card ≤ s ^ 3 := by
          refine (card_filter_le _ _).trans (le_of_eq ?_)
          simp only [card_univ, Fintype.card_prod, Fintype.card_fin]; ring
        exact_mod_cast this
    have hpow : (n : ℝ) ^ (s - 2) = (n : ℝ) ^ (s - 3) * n := by
      rw [← pow_succ]; congr 1; omega
    have hs1 : (0 : ℝ) < s - 1 := by linarith
    rw [div_le_div_iff₀ hNpos (by positivity), hN, hpow]
    calc W t * ((s - 1) * n) ≤ (s : ℝ) ^ 3 * (n : ℝ) ^ (s - 3) * ((s - 1) * n) :=
          mul_le_mul_of_nonneg_right hWt (by positivity)
      _ = _ := by ring
  · -- total
    have htot : ∑ t, W t = ∑ σ : Fin s → Fin n, ∑ t', phi σ t' := by
      simpa using hWsum (fun _ => True)
    have hinj : ((univ.filter fun σ : Fin s → Fin n => Function.Injective σ).card : ℝ)
        * ((s : ℝ) * (s - 3) / 6) ≤ ∑ t, W t := by
      rw [htot, ← nsmul_eq_mul]
      refine le_trans (card_nsmul_le_sum _ (fun σ => ∑ t', phi σ t') _ ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun σ _ _ => sum_nonneg fun t' _ => h0 σ t')
      intro σ hσ
      exact h3 σ (mem_filter.mp hσ).2
    have hcard : (n : ℝ) ^ s * (1 - (s : ℝ) ^ 2 / n)
        ≤ ((univ.filter fun σ : Fin s → Fin n => Function.Injective σ).card : ℝ) := by
      have h := card_injective_ge (n := n) (s := s)
      have h' : ((n ^ s : ℕ) : ℝ) ≤ (((univ.filter fun σ : Fin s → Fin n =>
          Function.Injective σ).card + s * s * n ^ (s - 1) : ℕ) : ℝ) := by
        exact_mod_cast h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
      push_cast at h'
      have hpow : (n : ℝ) ^ s = (n : ℝ) ^ (s - 1) * n := by
        rw [← pow_succ]; congr 1; omega
      have : (n : ℝ) ^ s * (1 - (s : ℝ) ^ 2 / n) = (n : ℝ) ^ s - s * s * (n : ℝ) ^ (s - 1) := by
        rw [hpow]; field_simp
      linarith
    have hs1 : (0 : ℝ) < s - 1 := by linarith
    rw [← sum_div, le_div_iff₀ hNpos]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hcard
      (by have : (0 : ℝ) ≤ s - 3 := by linarith
          positivity)).trans hinj)
    have hpow : (n : ℝ) ^ s = (n : ℝ) ^ (s - 2) * (n : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hN, hpow]
    field_simp

end TT3Asymptotic
