module

public import Joined.Join.Rows

@[expose] public section

/-! The moments of the cutoff of a row and its distance from its linear part, averaged over the
outcomes of a design: the sixteenth moment is one of the properties of the tree, and the square
distance is that of the chains of §30 (30.1(b)) for uniform designs. -/

open Finset Window WindowTree WindowRanks WindowShort WindowLong WindowMean WindowLocal Window.Pairs
open scoped BigOperators Pointwise

namespace WindowJoin

variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants}

theorem weights_pos {n r g e : ℕ} {S β : ℝ} {w c : Fin n → ℝ} (h : NodeWeights r g e S β w c)
    (hβ : 0 < β) (x) : 0 < w x := by
  rcases h with h | ⟨-, u, hu, -, rfl⟩
  · exact hβ.trans_le (h.1 x)
  · have := hu x
    dsimp only
    positivity

/-- The tests of a row are nested along every chain. -/
theorem leaf_rank {t : Tree D X B p k} (ht : t.Good) {C : ℝ} (hX : ScoreFacts b B p C)
    {i : RowVertex} (hi : i ∈ t.leaves) {j : ℕ} (hj : j ∈ i.1) (x : D.Outcome) (Y V) :
    TrialRankTest (-((10*k.Q*lowClip b : ℕ):ℤ)) (lowClip b : ℕ) Y V
      (nodeTrial (t.σ x.1) (t.τ x.2) (t.slots {j} x) (10*k.Q*lowClip b) t.rows) := by
  obtain ⟨hz, hpool, hsplit⟩ := ht.pools i hi
  obtain ⟨hin, hout, hdis, -⟩ := hpool x
  have hsub : t.slots {j} x ⊆ t.slots i.1 x := by
    have := (hsplit i.1 Subset.rfl {j} (i.1 \ {j}) disjoint_sdiff_self_right
      (union_sdiff_of_subset (singleton_subset_iff.mpr hj)) x).1
    rw [this]; exact subset_union_left
  exact node_trial_test _ _ _ _ hin (hout.mono_left (union_subset_union_right hsub))
    ((hdis.mono_right hsub).mono_left subset_union_right) _ _ _ _ _ _ _ _ _ hX.score hX.shifted Y V

/-- The sizes used for one row. -/
theorem leaf_room {t : Tree D X B p k} (ht : t.Good) {i : RowVertex} (hi : i ∈ t.leaves) {j : ℕ}
    (hj : j ∈ i.1) (hQ : 0 < k.Q) : let z := (t.recipients {j}).card
    let M := 10*k.Q*lowClip b
    M ≤ b.K ∧ b.K + lowClip b ≤ D.Aᶜ.card ∧ lowClip b ≤ b.g - z ∧
      b.g - z + M ≤ (univ.map D.label)ᶜ.card ∧ z ≤ b.g := by
  intro z M
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := ht.scales
  have hzj : 4 * z ≤ b.g := ((ht.pools i hi).1 j hj).1
  have q1 : 16 * b.K ≤ D.Aᶜ.card := (Nat.mul_le_mul_right _ s1).trans s5
  have q2 : 16 * b.g ≤ a.r * b.g := Nat.mul_le_mul_right _ s1
  have s3' : 8 * M ≤ b.K := s3
  have s4' : 8 * M ≤ b.g := s4
  have q3 : lowClip b ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **The sixteenth moment of one row**, averaged over the outcomes. -/
theorem row_moment {t : Tree D X B p k} (ht : t.Good) {C : ℝ} (hX : ScoreFacts b B p C)
    {i : RowVertex} (hi : i ∈ t.leaves) {j : ℕ} (hj : j ∈ i.1) (hQ : 0 < k.Q) :
    let z := (t.recipients {j}).card
    ∑ x, D.mass x * 𝔼 o : ChainOrders (leafSplit D z),
      ((leafTests t x z j).cutoff o (0 : Fin 1) : ℝ)^16 ≤ (2*k.H₁+1) * p.scale^16 := by
  intro z
  obtain ⟨h1, h2, h3, h4, h5⟩ := leaf_room ht hi hj hQ
  obtain ⟨Y, -, hY⟩ := exists_subset_card_eq (s := (univ : Row (D.Aᶜ.card))) (n := b.K)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨V, -, hV⟩ := exists_subset_card_eq (s := (univ : Row ((univ.map D.label)ᶜ.card)))
    (n := b.g - z) (by rw [card_univ, Fintype.card_fin]; omega)
  refine le_trans (le_of_eq ?_) (ht.moments i hi j hj Y V hY (by rw [hV]; exact Nat.sub_add_cancel h5))
  refine sum_congr rfl fun x _ => congrArg _ ?_
  have hfit : ∀ i ∈ Icc (-((10*k.Q*lowClip b : ℕ):ℤ)) (lowClip b : ℕ), TrialFits Y V i := by
    intro i hi
    rw [mem_Icc] at hi
    unfold TrialFits
    constructor <;> split_ifs <;> try omega
    all_goals
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
  have h := row_average (r := a.r) (t.σ x.1) (t.τ x.2) (t.slots {j} x) t.rows Y V hY hV h1 h2 h3 h4
    (leaf_rank ht hX hi hj x Y V) fun i _ _ => (i.natAbs : ℝ)^16
  rw [trial_conditional_average _ _ Y V _ hfit] at h
  refine Eq.trans (expect_congr rfl fun o _ => ?_) h
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact ((by decide : Even 16).pow_abs _).symm

theorem even_average (hu : ∀ x y : D.Outcome, D.mass x = D.mass y) (h1 : ∑ x, D.mass x = 1)
    (f : D.Outcome → ℝ) : ∑ x, D.mass x * f x = 𝔼 x, f x := by
  have h2 (x : D.Outcome) : D.mass x = (Fintype.card D.Outcome : ℝ)⁻¹ := by
    have : ∑ y, D.mass y = Fintype.card D.Outcome * D.mass x := by
      rw [sum_congr rfl fun y _ => hu y x, sum_const, card_univ, nsmul_eq_mul]
    rw [h1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  simp_rw [h2, ← mul_sum]
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul]

/-- **The distance of one row from its linear part**, averaged over the outcomes. The constant part
depends on the outcome only. -/
theorem row_linear {t : Tree D X B p k} (ht : t.Good) {C : ℝ} (hX : ScoreFacts b B p C)
    {i : RowVertex} (hi : i ∈ t.leaves) {j : ℕ} (hj : j ∈ i.1) (hQ : 0 < k.Q) (hm : b.m ≤ a.n)
    {β : ℝ} {z₀ : ℕ} (hβ : 0 < β) (hD : D.Fits z₀ p.scale β p.coeff X.φ X.ψ)
    (hu : ∀ x y : D.Outcome, D.mass x = D.mass y) (hP : 0 < b.P) {C' : ℝ}
    (hrow : UniformRow b p B k.Q k.δ C') :
    let z := (t.recipients {j}).card
    ∃ base : D.Outcome → ℝ, ∑ x, D.mass x * 𝔼 o : ChainOrders (leafSplit D z),
      (((leafTests t x z j).cutoff o (0 : Fin 1) : ℝ) - base x -
        score (leafCoeff t x) ((chainOfOrders o).row 0))^2 ≤ b.P^2 * b.P^(-(2/5) : ℝ) := by
  intro z
  obtain ⟨h1, h2, h3, h4, h5⟩ := leaf_room ht hi hj hQ
  obtain ⟨Y, -, hY⟩ := exists_subset_card_eq (s := (univ : Row (D.Aᶜ.card))) (n := b.K)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨V, -, hV⟩ := exists_subset_card_eq (s := (univ : Row ((univ.map D.label)ᶜ.card)))
    (n := b.g - z) (by rw [card_univ, Fintype.card_fin]; omega)
  have hsub : t.recipients {j} ⊆ univ.map D.label := by
    obtain ⟨-, -, h6⟩ := ht.pools i hi
    unfold WindowMean.Tree.recipients nodeRecipients
    split_ifs
    all_goals
      unfold nodeSlots
      exact map_subset_map.mpr (subset_univ _)
  have hV' : V.card + (t.recipients {j}).card = b.g := by
    rw [hV]; exact Nat.sub_add_cancel h5
  obtain ⟨r, hrA, hrB⟩ := exists_place D hsub Y V hY hV' (M := clipM b k.Q) (L := clipL b) h1 h2
    (by rw [hV]; exact h3) (by rw [hV]; exact h4)
  let base : D.Outcome → ℝ := fun x => rowDelta D X p.coeff _ r.slots (D.marks x.1 x.2)
  refine ⟨base, ?_⟩
  have hw := weights_pos hD.inside hβ
  have hv := weights_pos hD.outside hβ
  have hfree := free_row r X hm p B k.δ hX.inside hX.outside hw hv hD.holes_sub hD.repeats_sub
    ht.map_σ ht.map_τ (fun π ρ => leaf_rank ht hX hi hj (π, ρ) r.A r.B)
    fun i s m => ((i : ℝ) - rowDelta D X p.coeff _ r.slots m - b.P * s)^2
  have hP' := hP.ne'
  have hpt (π ρ) : ((recoveryCutoff b p B k.Q k.δ (r.chain π ρ) : ℝ) -
      rowDelta D X p.coeff _ r.slots (D.marks π ρ) - b.P * ((centralScore p (r.chain π ρ) -
        rowDelta D X p.coeff _ r.slots (D.marks π ρ)) / b.P))^2 =
      b.P^2 * (cutoffError b p B k.Q k.δ (r.chain π ρ))^2 := by
    unfold cutoffError
    field_simp
    ring
  simp only [hpt] at hfree
  rw [← D.sum_mass hw hv] at hfree
  have hex : (∑ x : D.Outcome, D.mass x * (b.P^2 * (cutoffError b p B k.Q k.δ (r.chain x.1 x.2))^2)) =
      b.P^2 * expectation univ fun o => (cutoffError b p B k.Q k.δ o)^2 := by
    rw [even_average hu ht.mass_one, ← r.uniform, ← mul_expect, ← univ_product_univ, expect_product]
  rw [hex] at hfree
  refine le_trans (le_of_eq ?_) (hfree.le.trans (mul_le_mul_of_nonneg_left hrow.square (sq_nonneg _)))
  refine sum_congr rfl fun x _ => congrArg _ ?_
  have h := row_average (r := a.r) (t.σ x.1) (t.τ x.2) (t.slots {j} x) t.rows r.A r.B (hrA ▸ hY)
    (hrB ▸ hV) h1 h2 h3 h4 (leaf_rank ht hX hi hj x r.A r.B)
    fun i Y V => ((i : ℝ) - base x - b.P * trialPartScore (nodeCentered (t.σ x.1) p.coeff)
      (nodeCentered (t.τ x.2) p.coeff) b.P Y V)^2
  refine Eq.trans (expect_congr rfl fun o _ => ?_) h
  rw [← free_row_score _ _ hP']
  rfl

end WindowJoin
