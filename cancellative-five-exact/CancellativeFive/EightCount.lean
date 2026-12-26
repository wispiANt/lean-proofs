module

public import CancellativeFive.Eight
public import CancellativeFive.Newton

@[expose] public section

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

def deg (H : Finset (Finset V)) (x : V → ℝ) (S : Finset V) : ℝ :=
  ∑ F ∈ H.filter (S ⊆ ·), ∏ i ∈ F \ S, x i

def Adeg (H : Finset (Finset V)) (x : V → ℝ) (j : ℕ) (E : Finset V) : ℝ :=
  ∑ S ∈ E.powersetCard j, deg H x S

/-- Contribution of the edge F to the total degree of j-subsets of E. -/
def degPart (x : V → ℝ) (j : ℕ) (E F : Finset V) : ℝ :=
  ∑ S ∈ (E ∩ F).powersetCard j, ∏ i ∈ F \ S, x i

theorem Adeg_eq_sum (H : Finset (Finset V)) (x : V → ℝ) (j : ℕ) (E : Finset V) :
    Adeg H x j E = ∑ F ∈ H, degPart x j E F := by
  unfold Adeg deg degPart
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext S
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨subset_inter h.1.1 h.2, h.1.2⟩, fun h =>
    ⟨⟨h.1.trans inter_subset_left, h.2⟩, h.1.trans inter_subset_right⟩⟩

theorem degPart_symm (x : V → ℝ) (j : ℕ) (E F : Finset V) :
    (∏ i ∈ E, x i) * degPart x j E F = (∏ i ∈ F, x i) * degPart x j F E := by
  unfold degPart
  rw [inter_comm F E, mul_sum, mul_sum]
  refine sum_congr rfl fun S hs => ?_
  have sub := (mem_powersetCard.mp hs).1
  rw [← prod_sdiff (sub.trans inter_subset_left), ← prod_sdiff (sub.trans inter_subset_right)]
  ring

theorem degPart_eq (x : V → ℝ) {j k : ℕ} {E F : Finset V}
    (h : (E ∩ F).card = j + k) :
    degPart x j E F = (∏ i ∈ F \ E, x i) * esym (E ∩ F) k x := by
  unfold degPart esym
  rw [mul_sum]
  refine sum_nbij' (fun S => (E ∩ F) \ S) (fun T => (E ∩ F) \ T) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    rw [mem_powersetCard] at *
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hs.1, hs.2, h]; omega⟩
  · intro T ht
    rw [mem_powersetCard] at *
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset ht.1, ht.2, h]; omega⟩
  · intro S hs
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hs).1
  · intro T ht
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1
  · intro S hs
    have sub := (mem_powersetCard.mp hs).1
    have dj : Disjoint (F \ E) ((E ∩ F) \ S) :=
      disjoint_left.mpr fun _ hi hj =>
        (mem_sdiff.mp hi).2 (mem_inter.mp (mem_sdiff.mp hj).1).1
    rw [← prod_union dj, ← sdiff_inter_self_right F E,
      sdiff_union_sdiff_cancel inter_subset_right sub]

private theorem supersets_weight (x : V → ℝ) {O Q : Finset V} (hq : Q ⊆ O)
    {k : ℕ} (hc : Q.card + k = 3) :
    (∑ R ∈ (O.powersetCard 3).filter (Q ⊆ ·), ∏ i ∈ R, x i) =
      (∏ i ∈ Q, x i) * esym (O \ Q) k x := by
  unfold esym
  rw [mul_sum]
  have dj : ∀ T ∈ (O \ Q).powersetCard k, Disjoint Q T := by
    intro T ht
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp ((mem_powersetCard.mp ht).1 hj)).2 hi
  refine sum_nbij' (fun R => R \ Q) (fun T => Q ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro R hr
    rw [mem_filter, mem_powersetCard] at hr
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hr.1.1 (Subset.refl _),
      by rw [card_sdiff_of_subset hr.2, hr.1.2]; omega⟩
  · intro T ht
    have ht' := mem_powersetCard.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hq (ht'.1.trans sdiff_subset),
      by rw [card_union_of_disjoint (dj T ht), ht'.2, hc]⟩, subset_union_left⟩
  · intro R hr
    rw [union_comm, sdiff_union_of_subset (mem_filter.mp hr).2]
  · intro T ht
    exact union_sdiff_cancel_left (dj T ht)
  · intro R hr
    rw [mul_comm, prod_sdiff (mem_filter.mp hr).2]

variable [Fintype V] {x : V → ℝ}

omit [DecidableEq V] [Fintype V] in
private theorem esym_one_sum (x : V → ℝ) (S : Finset V) :
    esym S 1 x = ∑ i ∈ S, x i := by
  simp [esym, powersetCard_one]

private theorem count_other (hx : x ∈ Simplex V) {E F : Finset V}
    (hf : F.card = 5) (hi : (E ∩ F).card ≤ 3) :
    degPart x 2 E F + (1 - (∑ i ∈ E, x i) - (∑ i ∈ F, x i)) * degPart x 3 E F ≤
      ∑ R ∈ ((univ \ E).powersetCard 3).filter (F \ E ⊆ ·), ∏ i ∈ R, x i := by
  have hq := sdiff_subset_sdiff (subset_univ F) (Subset.refl E)
  have cc := card_sdiff_add_card_inter F E
  rw [inter_comm F E] at cc
  by_cases h3 : (E ∩ F).card = 3
  · have hi2 : (E ∩ F).card = 2 + 1 := h3
    have hi3 : (E ∩ F).card = 3 + 0 := h3
    rw [degPart_eq x hi2, degPart_eq x hi3, supersets_weight x hq (k := 1) (by omega),
      esym_zero, esym_one_sum, esym_one_sum, mul_one]
    have h1 := sum_sdiff (subset_univ E) (f := x)
    have h2 := sum_sdiff hq (f := x)
    have hF := sum_sdiff (show E ∩ F ⊆ F from inter_subset_right) (f := x)
    rw [sdiff_inter_self_right] at hF
    have eq : (∑ i ∈ E ∩ F, x i) + (1 - (∑ i ∈ E, x i) - (∑ i ∈ F, x i)) =
        ∑ i ∈ (univ \ E) \ (F \ E), x i := by linarith [hx.2]
    rw [← eq]
    exact le_of_eq (by ring)
  have z3 : degPart x 3 E F = 0 := by
    rw [degPart, powersetCard_eq_empty.mpr (by omega), sum_empty]
  rw [z3, mul_zero, add_zero]
  by_cases h2 : (E ∩ F).card = 2
  · rw [degPart_eq x (show (E ∩ F).card = 2 + 0 from h2),
      supersets_weight x hq (k := 0) (by omega), esym_zero, esym_zero]
  rw [degPart, powersetCard_eq_empty.mpr (by omega), sum_empty]
  exact sum_nonneg fun R _ => prod_nonneg fun i _ => hx.1 i

private theorem count_triples (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (hx : x ∈ Simplex V) {E : Finset V} (he : E ∈ H) :
    (∑ F ∈ H.erase E, ∑ R ∈ ((univ \ E).powersetCard 3).filter (F \ E ⊆ ·),
      ∏ i ∈ R, x i) ≤ 3 * esym (univ \ E) 3 x := by
  simp_rw [sum_filter]
  rw [sum_comm, esym, mul_sum]
  refine sum_le_sum fun R hr => ?_
  obtain ⟨hrs, hrc⟩ := mem_powersetCard.mp hr
  have dj : Disjoint E R := disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hrs hj)).2 hi
  have hh := eight hc hu (E ∪ R) (by rw [card_union_of_disjoint dj, hc.1 E he, hrc])
  have sub : ((H.erase E).filter (fun F => F \ E ⊆ R)) ⊆
      (H.filter fun F => F ⊆ E ∪ R).erase E := by
    intro F hf
    obtain ⟨hfe, hs⟩ := mem_filter.mp hf
    obtain ⟨hne, hfH⟩ := mem_erase.mp hfe
    refine mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hfH, ?_⟩⟩
    intro i hi
    by_cases hiE : i ∈ E
    · exact mem_union.mpr (.inl hiE)
    exact mem_union.mpr (.inr (hs (mem_sdiff.mpr ⟨hi, hiE⟩)))
  have bound := card_le_card sub
  rw [card_erase_of_mem (mem_filter.mpr ⟨he, subset_union_left⟩)] at bound
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show
    ((H.erase E).filter (fun F => F \ E ⊆ R)).card ≤ 3 by omega))
    (prod_nonneg fun i _ => hx.1 i)

/-- Fixed-edge inequality. The last sum on the left accounts for the
difference between the two edge masses, and vanishes after averaging. -/
theorem eight_fixed (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (hx : x ∈ Simplex V) {E : Finset V} (he : E ∈ H) :
    Adeg H x 2 E + (1 - 2 * (∑ i ∈ E, x i)) * Adeg H x 3 E +
      (∑ F ∈ H, ((∑ i ∈ E, x i) - (∑ i ∈ F, x i)) * degPart x 3 E F) ≤
    3 * esym (univ \ E) 3 x + esym E 3 x + (1 - 2 * (∑ i ∈ E, x i)) * esym E 2 x := by
  let f := fun F => degPart x 2 E F +
    (1 - (∑ i ∈ E, x i) - (∑ i ∈ F, x i)) * degPart x 3 E F
  have off : (∑ F ∈ H.erase E, f F) ≤ 3 * esym (univ \ E) 3 x := by
    refine le_trans (sum_le_sum fun F hf => ?_) (count_triples hc hu hx he)
    obtain ⟨hne, hfH⟩ := mem_erase.mp hf
    apply count_other hx (hc.1 F hfH)
    exact Nat.le_of_lt_succ (lt_of_not_ge fun h => hne (hu E he F hfH h).symm)
  have diag : f E = esym E 3 x + (1 - 2 * (∑ i ∈ E, x i)) * esym E 2 x := by
    have h5 : (E ∩ E).card = 5 := by rw [inter_self, hc.1 E he]
    unfold f
    rw [degPart_eq x (show (E ∩ E).card = 2 + 3 from h5),
      degPart_eq x (show (E ∩ E).card = 3 + 2 from h5), inter_self, (show E \ E = ∅ by simp),
      prod_empty]
    ring
  rw [Adeg_eq_sum, Adeg_eq_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine le_trans (le_of_eq (show _ = ∑ F ∈ H, f F from ?_)) ?_
  · refine sum_congr rfl fun F _ => ?_
    unfold f
    ring
  rw [← sum_erase_add H f he, diag, add_assoc (3 * esym (univ \ E) 3 x)]
  exact add_le_add_left off _

/-- The weighted eight-point inequality before division by the polynomial. -/
theorem eight_summed (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (hx : x ∈ Simplex V) :
    (∑ E ∈ H, (∏ i ∈ E, x i) * (Adeg H x 2 E + (1 - 2 * (∑ i ∈ E, x i)) * Adeg H x 3 E)) ≤
    ∑ E ∈ H, (∏ i ∈ E, x i) * (3 * esym (univ \ E) 3 x + esym E 3 x +
      (1 - 2 * (∑ i ∈ E, x i)) * esym E 2 x) := by
  let c := fun E F : Finset V => ((∑ i ∈ E, x i) - (∑ i ∈ F, x i)) * degPart x 3 E F
  have cancel : (∑ E ∈ H, (∏ i ∈ E, x i) * ∑ F ∈ H, c E F) = 0 := by
    simp_rw [mul_sum]
    suffices h : (∑ E ∈ H, ∑ F ∈ H, (∏ i ∈ E, x i) * c E F) =
        -(∑ E ∈ H, ∑ F ∈ H, (∏ i ∈ E, x i) * c E F) by linarith
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun F _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun E _ => ?_
    unfold c
    rw [mul_left_comm, degPart_symm]
    ring
  rw [← add_zero (∑ E ∈ H, (∏ i ∈ E, x i) *
    (Adeg H x 2 E + (1 - 2 * (∑ i ∈ E, x i)) * Adeg H x 3 E)), ← cancel, ← sum_add_distrib]
  refine sum_le_sum fun E he => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (eight_fixed hc hu hx he) (prod_nonneg fun i _ => hx.1 i)

end CancellativeFive.Weighted
