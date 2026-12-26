module

public import CancellativeFive.Signs
public import CancellativeFive.LocalMoments

@[expose] public section

/-! Bounds for the third moment on small supports. -/

namespace CancellativeFive.Weighted

open Finset Signs

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {x : V → ℝ}

/-- Omitting a point of a triple enumerates all its pairs. -/
private theorem omit_one (x : V → ℝ) (S : Finset V) (hs : S.card = 3) :
    esym S 2 x = ∑ k ∈ S, ∏ j ∈ S.erase k, x j := by
  have him : S.image S.erase = S.powersetCard 2 := by
    apply eq_of_subset_of_card_le
    · intro T ht
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
      exact mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hk, hs]⟩
    · rw [card_image_of_injOn (erase_injOn S), card_powersetCard, hs]
      decide
  rw [esym, ← him, sum_image (erase_injOn S)]

/-- Pair the pattern doubling j and omitting k with the opposite pattern. -/
private theorem link_amgm (hx : ∀ i, 0 ≤ x i) (S : Finset V) (hs : S.card = 4) :
    12 * (∏ i ∈ S, x i) ≤ ∑ j ∈ S, x j ^ 2 * esym (S.erase j) 2 x := by
  let f (j k : V) := x j ^ 2 * ∏ i ∈ (S.erase j).erase k, x i
  let P := ∏ i ∈ S, x i
  have hp (j : V) (hj : j ∈ S) (k : V) (hk : k ∈ S.erase j) :
      2 * P ≤ f j k + f k j := by
    unfold P f
    rw [← mul_prod_erase S x hj, ← mul_prod_erase (S.erase j) x hk,
      erase_right_comm (a := j) (b := k)]
    nlinarith only [mul_nonneg (sq_nonneg (x j - x k))
      (prod_nonneg (s := (S.erase k).erase j) fun i _ => hx i)]
  have hm (j : V) (hj : j ∈ S) :
      6 * P ≤ (∑ k ∈ S.erase j, f j k) + ∑ k ∈ S.erase j, f k j := by
    have h := sum_le_sum (hp j hj)
    rw [sum_const, card_erase_of_mem hj, hs, nsmul_eq_mul, sum_add_distrib] at h
    norm_num at h
    linarith only [h]
  have sym : (∑ j ∈ S, ∑ k ∈ S.erase j, f k j) = ∑ j ∈ S, ∑ k ∈ S.erase j, f j k := by
    have h (g : V → V → ℝ) :
        (∑ j ∈ S, ∑ k ∈ S.erase j, g j k) =
        (∑ j ∈ S, ∑ k ∈ S, g j k) - ∑ j ∈ S, g j j := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j hj => sum_erase_eq_sub hj
    rw [h (fun j k => f k j), h f, sum_comm]
  have eq : (∑ j ∈ S, x j ^ 2 * esym (S.erase j) 2 x) = ∑ j ∈ S, ∑ k ∈ S.erase j, f j k := by
    refine sum_congr rfl fun j hj => ?_
    rw [omit_one x _ (by rw [card_erase_of_mem hj, hs]), mul_sum]
  have h := sum_le_sum hm
  rw [sum_const, hs, nsmul_eq_mul, sum_add_distrib, sym] at h
  rw [eq]
  change 12 * P ≤ _
  norm_num at h
  linarith only [h]

variable [Fintype V]

/-- With the distinguished point and doubled point fixed, the other two
points of the pattern cannot recur in a second edge. -/
private theorem pack_pairs (hu : U4 H) (hx : ∀ i, 0 ≤ x i)
    (i j : V) :
    (∑ E ∈ (H.filter (i ∈ ·)).filter (fun E => j ∈ E.erase i),
        esym ((E.erase i).erase j) 2 x) ≤ esym ((univ.erase i).erase j) 2 x := by
  let A := (H.filter (i ∈ ·)).filter fun E => j ∈ E.erase i
  let F := fun E : Finset V => ((E.erase i).erase j).powersetCard 2
  have sub (E T : Finset V) (he : E ∈ A) (ht : T ∈ F E) :
      insert i (insert j T) ⊆ E ∧ (insert i (insert j T)).card = 4 := by
    obtain ⟨hE, hj⟩ := mem_filter.mp he
    obtain ⟨hT, hcT⟩ := mem_powersetCard.mp ht
    have h1 : insert j T ⊆ E.erase i :=
      insert_subset hj (Subset.trans hT (erase_subset _ _))
    constructor
    · exact insert_subset (mem_filter.mp hE).2 (Subset.trans h1 (erase_subset _ _))
    · have hi : i ∉ insert j T := fun h => notMem_erase i E (h1 h)
      have hj' : j ∉ T := fun h => notMem_erase j _ (hT h)
      rw [card_insert_of_notMem hi, card_insert_of_notMem hj', hcT]
  have hd : (A : Set (Finset V)).PairwiseDisjoint F := by
    intro E hE G hG hne
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨he, h4⟩ := sub E T hE ht
    apply hne (hu E (mem_filter.mp (mem_filter.mp hE).1).1 G
      (mem_filter.mp (mem_filter.mp hG).1).1 _)
    rw [← h4]
    exact card_le_card (subset_inter he (sub G T hG ht').1)
  have hsub : A.biUnion F ⊆ ((univ.erase i).erase j).powersetCard 2 := by
    intro T ht
    obtain ⟨E, _, he⟩ := mem_biUnion.mp ht
    obtain ⟨hT, h2⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨Subset.trans hT
      (erase_subset_erase j (erase_subset_erase i (subset_univ E))), h2⟩
  unfold esym
  rw [← sum_biUnion hd]
  exact sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => prod_nonneg fun i _ => hx i

private theorem link_double_bound (hc : Canc H) (hu : U4 H) (hx : ∀ i, 0 ≤ x i) (i : V) :
    12 * dpoly H x i ≤
      ∑ j ∈ univ.erase i, x j ^ 2 * esym ((univ.erase i).erase j) 2 x := by
  let A := H.filter (i ∈ ·)
  let g (E : Finset V) (j : V) := x j ^ 2 * esym ((E.erase i).erase j) 2 x
  have hb (E : Finset V) (he : E ∈ A) :
      12 * (∏ j ∈ E.erase i, x j) ≤ ∑ j ∈ univ.erase i, if j ∈ E.erase i then g E j else 0 := by
    rw [← sum_filter, show (univ.erase i).filter (fun j => j ∈ E.erase i) = E.erase i by
      ext j; simp]
    obtain ⟨he, hi⟩ := mem_filter.mp he
    exact link_amgm hx _ (by rw [card_erase_of_mem hi, hc.1 E he])
  unfold dpoly
  rw [mul_sum]
  refine le_trans (sum_le_sum hb) ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter]
  unfold g
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (pack_pairs hu hx i j) (sq_nonneg _)

private noncomputable def boundQ (s r b : ℝ) :=
  (s - b ^ 2) * (e2 s - b + b ^ 2) - (1 - 2 * b) * (r - b ^ 3)

private theorem link_moment (hc : Canc H) (hu : U4 H) (hx : x ∈ Simplex V)
    (i : V) (hi : ∀ j, x j ≤ x i) :
    12 * dpoly H x i ≤ boundQ (∑ j, x j ^ 2) (∑ j, x j ^ 3) (x i) := by
  let S : Finset V := univ.erase i
  let A := e2 (∑ j, x j ^ 2) - x i + x i ^ 2
  have hS : ∑ j ∈ S, x j = 1 - x i := by
    rw [sum_erase_eq_sub (mem_univ i), hx.2]
  have he : esym S 2 x = A := by
    have h := (newton S x).2.1
    rw [hS, sum_erase_eq_sub (mem_univ i)] at h
    unfold A e2
    linarith only [h]
  have hj (j : V) (hj : j ∈ S) :
      x j ^ 2 * esym (S.erase j) 2 x ≤ x j ^ 2 * A - (1 - 2 * x i) * x j ^ 3 := by
    have h := esym_insert (notMem_erase j S) 1 x
    rw [insert_erase hj, he, (newton _ _).1, sum_erase_eq_sub hj, hS] at h
    have hj' := mul_nonneg (pow_nonneg (hx.1 j) 3) (sub_nonneg.mpr (hi j))
    linarith only [hj', congrArg (fun z => x j ^ 2 * z) h]
  refine le_trans (link_double_bound hc hu hx.1 i) ((sum_le_sum hj).trans ?_)
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_erase_eq_sub (mem_univ i),
    sum_erase_eq_sub (mem_univ i)]
  exact le_rfl

/-- Secant comparison in the maximum coordinate. Here m and d are the
midpoint and half-length. Only thresholds at least 1/9 are needed. -/
private theorem boundQ_anti (s r b B : ℝ) (hs : 0 ≤ s) (hr : r ≤ s / 5)
    (hb : 1 / 9 ≤ b) (hB : B ≤ 1 / 5) (hle : b ≤ B) :
    boundQ s r B ≤ boundQ s r b := by
  let m := (B + b) / 2
  let d := (B - b) / 2
  have hm : 1 / 9 ≤ m := by unfold m; linarith
  have hm' : m ≤ 1 / 5 := by unfold m; linarith
  have hd : 0 ≤ d := by unfold d; linarith
  have hd' : d ≤ 1 / 20 := by unfold d; linarith
  have hn : 0 ≤ m := by linarith
  have hk : 0 ≤ s - 2*r - 3*m*s + m*(1-6*m+12*m^2) - (2-12*m)*d^2 := by
    nlinarith only [hr, hm, mul_nonneg hs (sub_nonneg.mpr hm'),
      mul_nonneg hn (sq_nonneg (m - 1 / 4)), mul_nonneg hn (sq_nonneg d),
      mul_self_le_mul_self hd hd']
  have h := mul_nonneg (sub_nonneg.mpr hle) hk
  unfold m d at h
  unfold boundQ e2
  linarith only [h]

private theorem third_q (hc : Canc H) (hu : U4 H) (hx : x ∈ Simplex V)
    (pos : ∀ i, 0 < x i) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    (hL : L ≤ poly H x) (b : ℝ) (hb : 1 / 9 ≤ b) (hb' : ∃ i, b ≤ x i) :
    (∑ j, x j ^ 3) ≤ q b (∑ j, x j ^ 2) := by
  obtain ⟨k,hk⟩ := hb'
  obtain ⟨i,_,hi⟩ := exists_max_image univ x ⟨k,mem_univ _⟩
  have hi' (j : V) : x j ≤ x i := hi j (mem_univ _)
  have hle := hk.trans (hi' k)
  have hcap := local_cap hc hx pos (lt_of_lt_of_le (by unfold L; norm_num) hL) hm i
  have h3 : (∑ j, x j ^ 3) ≤ (∑ j, x j ^ 2) / 5 := by
    rw [div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left ((hi' j).trans hcap) (sq_nonneg (x j))]
  have hs : 0 ≤ ∑ j, x j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have h := (link_moment hc hu hx i hi').trans (boundQ_anti _ _ _ _ hs h3 hb hcap hle)
  rw [local_stationary hc hx pos hm i] at h
  unfold boundQ at h
  unfold q
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith only [hle,hcap] : 0 < 1 - 2*b)]
  linarith only [h, hL]

omit [DecidableEq V] in
private theorem third_p (hx : x ∈ Simplex V) (ht : Fintype.card V ≤ 17)
    (b : ℝ) (hb : 1 / 17 < b) (hc : ∀ i, x i ≤ b) :
    (∑ i, x i ^ 3) ≤ p b (∑ i, x i ^ 2) := by
  let s := ∑ i, x i ^ 2
  let u := (b - s) / (17 * b - 1)
  have hd : 0 < 17 * b - 1 := by linarith
  have hu : u * (17 * b - 1) = b - s := div_mul_cancel₀ _ hd.ne'
  have hn (i : V) (_ : i ∈ (univ : Finset V)) :
      x i ^ 3 ≤ (b + 2*u) * x i ^ 2 - (2*b*u + u^2) * x i + b * u^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr (hc i)) (sq_nonneg (x i - u))]
  have h := sum_le_sum hn
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hx.2, sum_const,
    card_univ, nsmul_eq_mul] at h
  have hc' : (Fintype.card V : ℝ) ≤ 17 := by exact_mod_cast ht
  have hb' : 0 ≤ b := by linarith
  have hpad := mul_le_mul_of_nonneg_right hc' (mul_nonneg hb' (sq_nonneg u))
  have hdiv : (b - s)^2 / (17*b - 1) = (b - s) * u := by
    rw [div_eq_iff hd.ne', mul_assoc, hu, pow_two]
  change _ ≤ b * s - (b - s)^2 / (17*b - 1)
  rw [hdiv]
  unfold s at *
  linarith only [h, hpad, congrArg (fun z => z * u) hu]

theorem third_moment17 (hc : Canc H) (hu : U4 H) (hx : x ∈ Simplex V)
    (pos : ∀ i, 0 < x i) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    (hL : L ≤ poly H x) (ht : Fintype.card V ≤ 17) :
    (∑ i, x i ^ 3) ≤ p (1 / 5) (∑ i, x i ^ 2) ∧
      ((∑ i, x i ^ 3) ≤ p (47 / 400) (∑ i, x i ^ 2) ∨
       (∑ i, x i ^ 3) ≤ q (47 / 400) (∑ i, x i ^ 2)) := by
  refine ⟨third_p hx ht _ (by norm_num)
    (local_cap hc hx pos (lt_of_lt_of_le (by unfold L; norm_num) hL) hm), ?_⟩
  by_cases h : ∀ i, x i ≤ 47 / 400
  · exact Or.inl (third_p hx ht _ (by norm_num) h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact Or.inr (third_q hc hu hx pos hm hL _ (by norm_num) ⟨i,hi.le⟩)

private theorem q_ninth (s : ℝ) (hs : s < 68 / 1000) : q (1 / 9) s < s ^ 2 := by
  let z := 68 / 1000 - s
  have hz : 0 < z := sub_pos.mpr hs
  apply sub_pos.mp
  rw [show s ^ 2 - q (1 / 9) s =
    (349312500*z^2 + 63868500*z + 77459) / 212625000 by unfold z q e2 L; ring]
  positivity

theorem coord_lt_ninth (hc : Canc H) (hu : U4 H) (hx : x ∈ Simplex V)
    (pos : ∀ i, 0 < x i) (hm : IsLocalMaxOn (poly H) (Simplex V) x)
    (hL : L ≤ poly H x) (hs : (∑ i, x i ^ 2) < 68 / 1000)
    (hr : (∑ i, x i ^ 2)^2 ≤ ∑ i, x i ^ 3) : ∀ i, x i < 1 / 9 := by
  intro i
  by_contra! hi
  exact (q_ninth _ hs).not_ge (hr.trans (third_q hc hu hx pos hm hL _ le_rfl ⟨i,hi⟩))

end CancellativeFive.Weighted
