module

public import CancellativeFive.Barrier
public import CancellativeFive.LocalMoments

@[expose] public section

namespace CancellativeFive.Weighted
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {x : V → ℝ}

theorem local_edge_mass (hc : Canc H) (hu : U4 H) (ht : 6 ≤ Fintype.card V)
    (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hm : IsLocalMaxOn (poly H) (Simplex V) x) (hl : 379/400 ≤ 3125*poly H x)
    (E : Finset V) (hE : E ∈ H) : ∑ i ∈ E, x i < 87/100 := by
  by_contra! h
  have hp : 0 < poly H x := by linarith
  have cap := local_cap hc hx pos hp hm
  let O := univ \ E
  have hz : (∑ i ∈ O, x i) ≤ 13/100 := by
    have he : (∑ i ∈ O, x i) + ∑ i ∈ E, x i = 1 := (sum_sdiff (subset_univ E)).trans hx.2
    linarith
  obtain ⟨i,hi⟩ : ∃ i, i ∉ E := by
    by_contra! hall
    have he := hc.1 E hE
    rw [eq_univ_of_forall hall,card_univ] at he
    omega
  let A := H.filter (i ∈ ·)
  let Q := fun F : Finset V => F.erase i \ E
  have qi : Set.InjOn Q A := by
    intro F hf G hg eq
    obtain ⟨hf',hiF⟩ := mem_filter.mp hf
    obtain ⟨hg',hiG⟩ := mem_filter.mp hg
    apply outside_inj hc hE hf' hg'
    ext j
    by_cases e : j = i
    · simp [e,hiF,hiG]
    simpa [Q,e] using Finset.ext_iff.mp eq j
  have c4 (F) (hf : F ∈ A) : (F.erase i).card = 4 := by
    obtain ⟨hf',hiF⟩ := mem_filter.mp hf
    rw [card_erase_of_mem hiF, hc.1 F hf']
  let L := fun k : ℕ => ∑ F ∈ A with (Q F).card = k, ∏ j ∈ F.erase i, x j
  have decomp : dpoly H x i = ∑ k ∈ range 5, L k := by
    symm
    refine sum_fiberwise_of_maps_to (g := fun F => (Q F).card) ?_ _
    intro F hf
    rw [mem_range]
    exact lt_of_le_of_lt (card_le_card sdiff_subset) (by rw [c4 F hf]; decide)
  have l0 : L 0 = 0 := by
    apply sum_eq_zero
    intro F hf
    obtain ⟨ha,hq⟩ := mem_filter.mp hf
    obtain ⟨hf',hiF⟩ := mem_filter.mp ha
    have sub : F.erase i ⊆ E := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hq)
    have eq := hu F hf' E hE (by
      rw [← c4 F ha]
      exact card_le_card (subset_inter (erase_subset _ _) sub))
    exact (hi (eq ▸ hiF)).elim
  have layer (k : ℕ) : L k ≤ (1/5)^(4-k) * ((13/100)^k / (k.factorial : ℝ)) := by
    let B := A.filter fun F => (Q F).card = k
    have sub : B.image Q ⊆ O.powersetCard k := by
      intro T ht
      obtain ⟨F,hf,rfl⟩ := mem_image.mp ht
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),
        (mem_filter.mp hf).2⟩
    calc
      L k ≤ ∑ F ∈ B, (1/5)^(4-k) * ∏ j ∈ Q F, x j := by
        refine sum_le_sum fun F hf => ?_
        obtain ⟨ha,hk⟩ := mem_filter.mp hf
        have eq : (F.erase i ∩ E).card = 4-k := by
          have := card_sdiff_add_card_inter (F.erase i) E
          change (F.erase i \ E).card = k at hk
          rw [c4 F ha,hk] at this
          omega
        have e : (∏ j ∈ F.erase i, x j) =
            (∏ j ∈ F.erase i ∩ E, x j) * ∏ j ∈ Q F, x j := by
          unfold Q
          rw [mul_comm,← prod_union,sdiff_union_inter]
          exact disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => hx.1 j)
        rw [← eq,← prod_const]
        exact prod_le_prod₀ (fun j _ => hx.1 j) (fun j _ => cap j)
      _ = (1/5)^(4-k) * ∑ T ∈ B.image Q, ∏ j ∈ T, x j := by
        rw [sum_image, mul_sum]
        exact qi.mono (show (B : Set (Finset V)) ⊆ A from fun _ hf => (mem_filter.mp hf).1)
      _ ≤ (1/5)^(4-k) * esym O k x := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => prod_nonneg fun j _ => hx.1 j)
        (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((outside_esym_bound O k hx).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun j _ => hx.1 j) hz k)
          (by positivity))) (by positivity)
  rw [local_stationary hc hx pos hm] at decomp
  simp only [sum_range_succ,sum_range_zero,zero_add,l0] at decomp
  have a := layer 1
  have b := layer 2
  have c := layer 3
  have d := layer 4
  norm_num [Nat.factorial] at a b c d
  linarith only [a,b,c,d,decomp,hl]

end CancellativeFive.Weighted
