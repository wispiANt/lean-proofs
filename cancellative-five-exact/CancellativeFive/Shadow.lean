module

public import CancellativeFive.Maclaurin
public import CancellativeFive.Support

@[expose] public section

/-! The four-shadow step of the support reduction: at a minimal-support maximiser of
a cancellative 5-graph with support size `t`, `5tλ ≤ e₄ ≤ C(t,4)/t⁴`, so
`λ ≥ 1/3125` forces `t ≤ 18`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Elementary symmetric sum of `x` over `k`-subsets of `S`. -/
def esym (S : Finset V) (k : ℕ) (x : V → ℝ) : ℝ := ∑ T ∈ S.powersetCard k, ∏ i ∈ T, x i

theorem maclaurin_on (S : Finset V) (k : ℕ) {x : V → ℝ} (h0 : ∀ i ∈ S, 0 ≤ x i)
    (h1 : ∑ i ∈ S, x i = 1) : esym S k x ≤ S.card.choose k / (S.card : ℝ) ^ k := by
  have hy : (fun v : S => x v) ∈ Simplex S :=
    ⟨fun v => h0 v v.2, by rw [sum_coe_sort S x]; exact h1⟩
  have m := maclaurin k hy
  rw [Fintype.card_coe] at m
  convert m using 1
  unfold esym poly K
  symm
  refine sum_nbij' (fun T => T.map (Function.Embedding.subtype _))
    (fun T => T.subtype (· ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_powersetCard] at *
    refine ⟨fun a ha => ?_, by rw [card_map]; exact hT.2⟩
    obtain ⟨b, _, rfl⟩ := mem_map.mp ha
    exact b.2
  · intro T hT
    rw [mem_powersetCard] at *
    refine ⟨subset_univ _, ?_⟩
    rw [card_subtype, filter_true_of_mem (fun a ha => hT.1 ha)]
    exact hT.2
  · intro T _
    ext a
    simp [mem_subtype]
  · intro T hT
    exact subtype_map_of_mem (fun a ha => (mem_powersetCard.mp hT).1 ha)
  · intro T _
    rw [prod_map]
    rfl

/-- The four-shadow carries weight at least `5tλ`. -/
theorem shadow_in {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x) :
    5 * (supp x).card * poly H x
      ≤ ∑ D ∈ ((supp x).powersetCard 4).filter (fun D => ∃ G ∈ H, D ⊆ G), ∏ k ∈ D, x k := by
  set S := supp x
  have st := (stationary hc.1 hx.1).1
  have x0 := hx.1.1.1
  have e1 : 5 * S.card * poly H x = ∑ i ∈ S, dpoly H x i := by
    rw [sum_congr rfl st, sum_const, nsmul_eq_mul]
    ring
  rw [e1]
  unfold dpoly
  set P := (S ×ˢ H).filter (fun p : V × Finset V => p.1 ∈ p.2)
  have e2 : ∑ i ∈ S, ∑ E ∈ H.filter (i ∈ ·), ∏ k ∈ E.erase i, x k
      = ∑ p ∈ P, ∏ k ∈ p.2.erase p.1, x k := by
    rw [sum_filter, sum_product' (f := fun (i : V) (E : Finset V) => if i ∈ E then ∏ k ∈ E.erase i, x k else 0)]
    simp_rw [sum_filter]
  rw [e2]
  have hP : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ H ∧ p.1 ∈ p.2 := by
    intro p hp
    simp only [P, mem_filter, mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have drop : ∑ p ∈ P.filter (fun p => p.2 ⊆ S), ∏ k ∈ p.2.erase p.1, x k
      = ∑ p ∈ P, ∏ k ∈ p.2.erase p.1, x k := by
    apply sum_filter_of_ne
    intro p hp hne k hk
    by_contra hkS
    apply hne
    apply prod_eq_zero (i := k)
    · refine mem_erase.mpr ⟨fun h => hkS (h ▸ (hP p hp).1), hk⟩
    · simpa [S, supp] using hkS
  rw [← drop]
  set g : V × Finset V → Finset V := fun p => p.2.erase p.1
  have cov : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ G ∈ H, i ∈ G ∧ j ∈ G :=
    fun i hi j hj hij => IsCovMax.pair hx hij hi hj
  have inj : Set.InjOn g (P.filter (fun p => p.2 ⊆ S)) := by
    intro p hp q hq hpq
    simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
    obtain ⟨hpS, hpH, hpi⟩ := hP p hp.1
    obtain ⟨hqS, hqH, hqi⟩ := hP q hq.1
    have c5 := hc.1 _ hpH
    have sub : g p ⊆ p.2 ∩ q.2 := by
      intro a ha
      refine mem_inter.mpr ⟨mem_of_mem_erase ha, ?_⟩
      rw [hpq] at ha
      exact mem_of_mem_erase ha
    have c4 : (g p).card = 4 := by simp only [g]; rw [card_erase_of_mem hpi, c5]
    have EF : p.2 = q.2 := four_unique hc cov hpH hqH hp.2 hq.2 (c4 ▸ card_le_card sub)
    have ij : p.1 = q.1 := by
      by_contra hne
      have : p.1 ∈ g q := mem_erase.mpr ⟨hne, EF ▸ hpi⟩
      rw [← hpq] at this
      exact (notMem_erase _ _) this
    exact Prod.ext ij EF
  rw [← sum_image (g := g) (f := fun T => ∏ k ∈ T, x k) inj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro T hT
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
    rw [mem_filter] at hp
    obtain ⟨_, hpH, hpi⟩ := hP p hp.1
    rw [mem_filter, mem_powersetCard]
    exact ⟨⟨(erase_subset _ _).trans hp.2, by rw [card_erase_of_mem hpi, hc.1 _ hpH]⟩,
      p.2, hpH, erase_subset _ _⟩
  · intro T _ _
    exact prod_nonneg fun k _ => x0 k

/-- **Four-shadow bound.** `5tλ ≤ e₄(x)` on the support. -/
theorem shadow {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x) :
    5 * (supp x).card * poly H x ≤ esym (supp x) 4 x :=
  (shadow_in hc hx).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => prod_nonneg fun k _ => hx.1.1.1 k)

theorem choose4 (n : ℕ) : 24 * (n.choose 4 : ℝ) = n * (n - 1) * (n - 2) * (n - 3) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    all_goals norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := Nat.descFactorial_eq_factorial_mul_choose (m + 4) 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at this
    have e : ((m + 4).choose 4 : ℝ) * 24 = (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
      have : (m + 4).choose 4 * 24 = (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
        rw [show (24 : ℕ) = Nat.factorial 4 by rfl, mul_comm, ← this]
        simp only [show m + 4 - 0 = m + 4 by omega, show m + 4 - 1 = m + 3 by omega,
          show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        ring
      exact_mod_cast this
    push_cast
    linarith

/-- **Reduction t ≤ 18.** -/
theorem supp_le_18 {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) : (supp x).card ≤ 18 := by
  by_contra hlt
  have t19 : (19 : ℝ) ≤ (supp x).card := by exact_mod_cast (show 19 ≤ (supp x).card by omega)
  have sum1 : ∑ i ∈ supp x, x i = 1 := by
    unfold supp
    rw [sum_filter_ne_zero]
    exact hx.1.1.2
  have m := maclaurin_on (supp x) 4 (fun i _ => hx.1.1.1 i) sum1
  have sh := shadow hc hx
  have c4 := choose4 (supp x).card
  set t : ℝ := ((supp x).card : ℝ)
  have tp : 0 < t := by linarith
  have key : 5 * t * poly H x * t ^ 4 * 24 ≤ t * (t - 1) * (t - 2) * (t - 3) := by
    have := (le_div_iff₀ (by positivity)).mp (sh.trans m)
    nlinarith
  have s19 := CancellativeFive.Replay.shadow19 t19
  have : 5 * t * t ^ 4 * 24 ≤ 3125 * (t * (t - 1) * (t - 2) * (t - 3)) := by
    have h5 : 0 ≤ 5 * t * t ^ 4 * 24 := by positivity
    nlinarith
  nlinarith [pow_pos tp 4]

end CancellativeFive.Weighted
