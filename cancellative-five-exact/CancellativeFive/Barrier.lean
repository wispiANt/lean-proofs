module

public import CancellativeFive.Shadow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace CancellativeFive.Weighted
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Finset (Finset V)} {E : Finset V} {x : V → ℝ}

/-- Homogenize the normalized Maclaurin inequality; zero total mass is allowed. -/
private theorem sym_bound (S : Finset V) (k : ℕ) (hx : x ∈ Simplex V) :
    esym S k x ≤ ((S.card.choose k : ℝ) / (S.card : ℝ)^k) * (∑ i ∈ S, x i)^k := by
  let s := ∑ i ∈ S, x i
  have s0 : 0 ≤ s := sum_nonneg fun i _ => hx.1 i
  rcases s0.eq_or_lt with hs|hs
  · rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp [esym]
    have hz := (sum_eq_zero_iff_of_nonneg (s := S) (f := x) (fun i _ => hx.1 i)).mp hs.symm
    have he : esym S k x = 0 := by
      apply sum_eq_zero
      intro T hT
      obtain ⟨hTS,hc⟩ := mem_powersetCard.mp hT
      obtain ⟨i,hi⟩ := card_pos.mp (hc ▸ hk : 0 < T.card)
      exact prod_eq_zero hi (hz i (hTS hi))
    rw [he]
    exact mul_nonneg (by positivity) (pow_nonneg s0 _)
  · have m := maclaurin_on S k (x := fun i => x i / s)
      (fun i _ => div_nonneg (hx.1 i) s0)
      (by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ hs.ne')
    have he : esym S k (fun i => x i / s) = esym S k x / s^k := by
      unfold esym
      rw [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro T hT
      rw [prod_div_distrib, prod_const, (mem_powersetCard.mp hT).2, div_eq_mul_inv]
    rw [he, div_le_iff₀ (pow_pos hs k)] at m
    exact m

theorem outside_esym_bound (S : Finset V) (k : ℕ) (hx : x ∈ Simplex V) :
    esym S k x ≤ (∑ i ∈ S, x i)^k / (k.factorial : ℝ) := by
  refine (sym_bound S k hx).trans ?_
  have h : (S.card.choose k : ℝ) / (S.card : ℝ)^k ≤ 1 / (k.factorial : ℝ) := by
    rcases eq_or_lt_of_le (show 0 ≤ (S.card : ℝ)^k by positivity) with he|hp
    · rw [← he, div_zero]
      positivity
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_div_iff₀ hp hfac, one_mul, mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose S.card k).symm.le.trans
      (Nat.descFactorial_le_pow S.card k)
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg (sum_nonneg fun i _ => hx.1 i) _)).trans_eq
    (by ring)

private theorem inside_amgm (S : Finset V) (hx : x ∈ Simplex V) :
    ∏ i ∈ S, x i ≤ ((∑ i ∈ S, x i) / (S.card : ℝ))^S.card := by
  have h := sym_bound S S.card hx
  rw [esym, powersetCard_self, sum_singleton, Nat.choose_self, Nat.cast_one] at h
  rw [div_pow]
  exact h.trans_eq (by ring)

omit [Fintype V] in
/-- Cancellation makes the map sending an edge to its outside part injective. -/
theorem outside_inj (hc : Canc H) (hE : E ∈ H) :
    Set.InjOn (fun F => F \ E) (H : Set (Finset V)) := by
  intro F hF G hG he
  apply hc.2 E hE F hF G hG
  rw [union_comm E F, union_comm E G, ← sdiff_union_self_eq_union (s := F),
    ← sdiff_union_self_eq_union (s := G), show F \ E = G \ E from he]

/-- Bound one layer by the product of an inside AM–GM estimate and
the elementary symmetric sum on the outside. -/
theorem outside_layer (hc : Canc H) (hE : E ∈ H) (hx : x ∈ Simplex V) (k : ℕ) :
    (∑ F ∈ H with (F \ E).card = k, ∏ i ∈ F, x i) ≤
    (((∑ i ∈ E, x i) / ((5 - k : ℕ) : ℝ))^(5-k)) *
    ((∑ i ∈ univ \ E, x i)^k / (k.factorial : ℝ)) := by
  let A := H.filter fun F => (F \ E).card = k
  let c := ((∑ i ∈ E, x i) / ((5 - k : ℕ) : ℝ))^(5-k)
  have c0 : 0 ≤ c := pow_nonneg
    (div_nonneg (sum_nonneg fun i _ => hx.1 i) (Nat.cast_nonneg _)) _
  have sub : A.image (fun F => F \ E) ⊆ (univ \ E).powersetCard k := by
    intro T hT
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hT
    exact mem_powersetCard.mpr ⟨fun i hi =>
      mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩, (mem_filter.mp hF).2⟩
  calc
    _ ≤ ∑ F ∈ A, c * ∏ i ∈ F \ E, x i := by
      apply sum_le_sum
      intro F hF
      obtain ⟨hf,hk⟩ := mem_filter.mp hF
      have he : (F ∩ E).card = 5-k := by
        have ht := card_sdiff_add_card_inter F E
        rw [hk, hc.1 F hf] at ht
        omega
      have hi : (∏ i ∈ F ∩ E, x i) ≤ c := by
        have h := inside_amgm (F ∩ E) hx
        rw [he] at h
        refine h.trans (pow_le_pow_left₀
          (div_nonneg (sum_nonneg fun i _ => hx.1 i) (Nat.cast_nonneg _)) ?_ _)
        exact div_le_div_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => hx.1 i))
          (Nat.cast_nonneg _)
      have eq : (∏ i ∈ F, x i) = (∏ i ∈ F ∩ E, x i) * ∏ i ∈ F \ E, x i := by
        rw [mul_comm, ← prod_union, sdiff_union_inter]
        exact disjoint_left.mpr fun i h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
      rw [eq]
      exact mul_le_mul_of_nonneg_right hi (prod_nonneg fun i _ => hx.1 i)
    _ = c * ∑ T ∈ A.image (fun F => F \ E), ∏ i ∈ T, x i := by
      rw [sum_image, mul_sum]
      exact (outside_inj hc hE).mono (show (A : Set (Finset V)) ⊆ H from
        fun _ h => (mem_filter.mp h).1)
    _ ≤ c * esym (univ \ E) k x := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => prod_nonneg fun i _ => hx.1 i) c0
    _ ≤ _ := mul_le_mul_of_nonneg_left (outside_esym_bound _ _ hx) c0

/-- Sum the layers, excluding layer one by four-set uniqueness. -/
theorem outside_bound (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (hE : E ∈ H) (hx : x ∈ Simplex V) :
    let z := ∑ i ∈ univ \ E, x i
    3125 * poly H x ≤ (1-z)^5 + 3125 *
      ((1-z)^3*z^2/54 + (1-z)^2*z^3/24 + (1-z)*z^4/24 + z^5/120) := by
  intro z
  let L := fun k : ℕ => ∑ F ∈ H with (F \ E).card = k, ∏ i ∈ F, x i
  have decomp : poly H x = ∑ k ∈ range 6, L k := by
    symm
    refine sum_fiberwise_of_maps_to (g := fun F => (F \ E).card) ?_ _
    intro F hF
    rw [mem_range]
    have h := card_sdiff_add_card_inter F E
    rw [hc.1 F hF] at h
    omega
  have l1 : L 1 = 0 := by
    refine sum_eq_zero fun F hF => ?_
    obtain ⟨hf,hk⟩ := mem_filter.mp hF
    have h := card_sdiff_add_card_inter F E
    rw [hk, hc.1 F hf] at h
    have e := hu F hf E hE (by omega)
    simp [e] at hk
  have inside : ∑ i ∈ E, x i = 1-z := by
    have h : z + ∑ i ∈ E, x i = 1 := (sum_sdiff (subset_univ E)).trans hx.2
    linarith only [h]
  have layer (k : ℕ) : L k ≤ (((1-z) / ((5 - k : ℕ) : ℝ))^(5-k)) *
      (z^k / (k.factorial : ℝ)) := by
    rw [← inside]
    exact outside_layer hc hE hx k
  rw [decomp]
  simp only [sum_range_succ, sum_range_zero, zero_add, l1, add_zero]
  have h0 := layer 0
  have h2 := layer 2
  have h3 := layer 3
  have h4 := layer 4
  have h5 := layer 5
  norm_num [Nat.factorial] at h0 h2 h3 h4 h5
  linarith only [h0,h2,h3,h4,h5]

private theorem barrier_arithmetic {z : ℝ} (hz : 0 ≤ z) (hb : z ≤ 3/50) :
    (1-z)^5 + 3125 *
      ((1-z)^3*z^2/54 + (1-z)^2*z^3/24 + (1-z)*z^4/24 + z^5/120)
      ≤ 1 - z - z/10 := by
  have a : 0 ≤ 39/10 - 3665/54*z + 50*z^2 := by
    linarith only [hb, sq_nonneg (z - 3/50)]
  have b : 0 ≤ 245/72 - 3485/72*z := by linarith only [hb]
  linarith only [mul_nonneg hz a, mul_nonneg (pow_nonneg hz 3) b, pow_nonneg hz 5]

/-- Near a single edge the deficit is at least 1.1 times the outside mass. -/
theorem barrier_strong (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (hE : E ∈ H) (hx : x ∈ Simplex V) (hb : (∑ i ∈ univ \ E, x i) ≤ 3/50) :
    let z := ∑ i ∈ univ \ E, x i
    3125 * poly H x ≤ 1 - z - z/10 :=
  (outside_bound hc hu hE hx).trans (barrier_arithmetic (sum_nonneg fun i _ => hx.1 i) hb)

/-- The barrier also applies when all the mass lies in the selected edge. -/
theorem barrier (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (hE : E ∈ H) (hx : x ∈ Simplex V) (hb : (∑ i ∈ univ \ E, x i) ≤ 3/50) :
    3125 * poly H x ≤ 1 - (∑ i ∈ univ \ E, x i) :=
  (barrier_strong hc hu hE hx hb).trans
    (sub_le_self _ (div_nonneg (sum_nonneg fun i _ => hx.1 i) (by norm_num)))

end CancellativeFive.Weighted
