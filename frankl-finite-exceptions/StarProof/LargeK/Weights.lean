module

public import StarProof.LargeK.Shift
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace StarProofLargeK
variable {n : ℕ}

/-- `∑ x^|Y ∩ J|` over the `d`-subsets `Y` of `[n]`; this is `C(n,d) G_{|J|}(x)`. -/
noncomputable def wt (d : ℕ) (x : ℝ) (J : PointSet n) : ℝ :=
  ∑ Y ∈ powersetCard d (univ : PointSet n), x^(Y ∩ J).card

theorem wt_nonneg {d : ℕ} {x : ℝ} (hx : 0 ≤ x) (J : PointSet n) : 0 ≤ wt d x J :=
  sum_nonneg fun _ _ => by positivity

/-- weight of the sets through `c` -/
noncomputable def thru (d : ℕ) (x : ℝ) (J : PointSet n) (c : Fin n) : ℝ :=
  ∑ Y ∈ powersetCard d (univ : PointSet n) with c ∈ Y, x^(Y ∩ J).card

theorem thru_le {d : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) {J : PointSet n} {a : Fin n}
    (ha : a ∉ J) (c : Fin n) : thru d x J c ≤ thru d x J a := by
  let e := Equiv.swap c a
  let f : PointSet n → PointSet n := fun Y => Y.map e.toEmbedding
  have hf (Y : PointSet n) (z : Fin n) : z ∈ f Y ↔ e z ∈ Y := by
    simp only [f, mem_map_equiv]; rw [show e.symm = e from Equiv.symm_swap c a]
  have hinj : Function.Injective f := fun A B h => map_injective _ h
  have h1 : thru d x J c ≤ ∑ Y ∈ powersetCard d (univ : PointSet n) with c ∈ Y, x^(f Y ∩ J).card := by
    refine sum_le_sum fun Y hY => pow_le_pow_of_le_one hx hx1 (card_le_card fun z hz => ?_)
    obtain ⟨h1, h2⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨?_, h2⟩
    have hza : z ≠ a := by rintro rfl; exact ha h2
    by_cases hzc : z = c
    · rw [hzc]; exact (mem_filter.mp hY).2
    · rw [hf] at h1
      rwa [show e z = z from Equiv.swap_apply_of_ne_of_ne hzc hza] at h1
  refine h1.trans ?_
  rw [← sum_image (f := fun Y => x^(Y ∩ J).card) (hinj.injOn)]
  refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => by positivity
  obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hY
  obtain ⟨h2, h3⟩ := mem_filter.mp hZ
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
  · rw [card_map]; exact (mem_powersetCard.mp h2).2
  · rw [hf]; simpa [e] using h3

theorem sum_thru (d : ℕ) (x : ℝ) (J : PointSet n) : ∑ c, thru d x J c = d * wt d x J := by
  unfold thru wt
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun Y hY => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  rw [← (mem_powersetCard.mp hY).2]; congr 1; ext; simp

theorem wt_insert (d : ℕ) (x : ℝ) {J : PointSet n} {a : Fin n} (ha : a ∉ J) :
    wt d x (insert a J) = wt d x J - (1-x) * thru d x J a := by
  unfold wt thru
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun Y _ => ?_
  by_cases h : a ∈ Y
  · rw [inter_insert_of_mem h, card_insert_of_notMem fun h' => ha (mem_inter.mp h').2,
      ite_eq_left h, pow_succ]; ring
  · rw [inter_insert_of_notMem h, ite_eq_right h]; ring

/-- Lemma 4 (i) -/
theorem wt_step {d : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) {J : PointSet n} {a : Fin n}
    (ha : a ∉ J) : wt d x (insert a J) ≤ (1 - (1-x)*(d/n)) * wt d x J := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
  have h : (d:ℝ) * wt d x J ≤ n * thru d x J a := by
    rw [← sum_thru]
    calc _ ≤ ∑ _c : Fin n, thru d x J a := sum_le_sum fun c _ => thru_le hx hx1 ha c
      _ = _ := by simp
  have h2 : (d:ℝ)/n * wt d x J ≤ thru d x J a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]; linarith
  rw [wt_insert d x ha]
  have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hx1)
  linarith

theorem wt_steps {d : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hg : 0 ≤ 1 - (1-x)*((d:ℝ)/n))
    {I J : PointSet n} (hIJ : I ⊆ J) :
    wt d x J ≤ (1 - (1-x)*(d/n))^(J.card - I.card) * wt d x I := by
  obtain ⟨m, hm⟩ : ∃ m, J.card - I.card = m := ⟨_, rfl⟩
  induction m generalizing J with
  | zero =>
    have : I = J := eq_of_subset_of_card_le hIJ (by omega)
    rw [this]; simp
  | succ m ih =>
    obtain ⟨a, haJ, haI⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hIJ, by rintro rfl; omega⟩)
    have hc := card_erase_add_one haJ
    have h1 := ih (J := J.erase a) (subset_erase.mpr ⟨hIJ, haI⟩) (by omega)
    have h2 := wt_step (d := d) hx hx1 (notMem_erase a J)
    rw [insert_erase haJ] at h2
    rw [hm, pow_succ, mul_comm _ (1 - _), mul_assoc]
    rw [show (J.erase a).card - I.card = m by omega] at h1
    exact h2.trans (mul_le_mul_of_nonneg_left h1 hg)

/-- one factor of Lemma 4 (ii), iterated -/
theorem choose_ratio (m d k : ℕ) (w : ℝ) (hw : (d:ℝ) = w * (k+1)) (hm : m = d + k) (b : ℕ)
    (hb : b ≤ d) : ((m.choose (d-b) : ℕ) : ℝ) ≤ w^b * m.choose d := by
  have hw0 : 0 ≤ w := by
    by_contra h
    have : w * ((k:ℝ)+1) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    have : (0:ℝ) ≤ d := by positivity
    linarith
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := ih (by omega)
    obtain ⟨e, he⟩ : ∃ e, d - b = e+1 := ⟨d-b-1, by omega⟩
    have h2 := Nat.choose_succ_right_eq m e
    rw [he] at h1
    rw [show d-(b+1) = e by omega]
    have h3 : (m.choose (e+1) : ℝ) * (e+1) = m.choose e * ((m-e : ℕ):ℝ) := by exact_mod_cast h2
    have h4 : ((k:ℝ)+1) ≤ ((m-e:ℕ):ℝ) := by exact_mod_cast (by omega : k+1 ≤ m-e)
    have h5 : ((e:ℝ)+1) ≤ d := by exact_mod_cast (by omega : e+1 ≤ d)
    have h6 : (m.choose e : ℝ) * (k+1) ≤ (w * m.choose (e+1)) * (k+1) := by
      calc (m.choose e : ℝ) * (k+1) ≤ m.choose e * ((m-e:ℕ):ℝ) := by gcongr
        _ = m.choose (e+1) * (e+1) := h3.symm
        _ ≤ m.choose (e+1) * d := by gcongr
        _ = _ := by rw [hw]; ring
    have h7 := le_of_mul_le_mul_right h6 (by positivity)
    calc _ ≤ _ := h7
      _ ≤ w * (w^b * m.choose d) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- Lemma 4 (ii) -/
theorem wt_start {d k t : ℕ} {x w : ℝ} (hx : 0 ≤ x) (hn : n = t + (d + k))
    (hw : (d:ℝ) = w * (k+1)) (hw0 : 0 ≤ w) {T : PointSet n} (hT : T.card = t) :
    wt d x T ≤ (1+x*w)^t * (d+k).choose d := by
  have hTc : Tᶜ.card = d+k := by rw [card_compl, Fintype.card_fin]; omega
  unfold wt
  rw [← sum_fiberwise_of_maps_to (t := T.powerset) (g := fun Y => Y ∩ T)
    (fun Y _ => mem_powerset.mpr inter_subset_right)]
  have h1 : ∀ B ∈ T.powerset, (∑ Y ∈ powersetCard d (univ : PointSet n) with Y ∩ T = B,
      x^(Y ∩ T).card) ≤ (x*w)^B.card * 1^(T.card - B.card) * (d+k).choose d := by
    intro B hB
    have hfib : ((powersetCard d (univ : PointSet n)).filter fun Y => Y ∩ T = B).card ≤
        w^B.card * (d+k).choose d := by
      by_cases hBd : B.card ≤ d
      · refine le_trans ?_ (choose_ratio (d+k) d k w hw rfl B.card hBd)
        rw [← hTc, ← card_powersetCard]
        norm_cast
        refine card_le_card_of_injOn (fun Y => Y \ T) (fun Y hY => ?_) ?_
        · obtain ⟨h2, h3⟩ := mem_filter.mp (mem_coe.mp hY)
          have := card_inter_add_card_sdiff Y T
          rw [h3, (mem_powersetCard.mp h2).2] at this
          exact mem_coe.mpr (mem_powersetCard.mpr ⟨fun z hz => mem_compl.mpr (mem_sdiff.mp hz).2,
            show (Y \ T).card = _ by omega⟩)
        · intro Y hY Z hZ he
          have h2 := (mem_filter.mp (mem_coe.mp hY)).2
          have h3 := (mem_filter.mp (mem_coe.mp hZ)).2
          simp only at he
          rw [← sdiff_union_inter Y T, ← sdiff_union_inter Z T, he, h2, h3]
      · rw [filter_eq_empty_iff.mpr, card_empty]
        · push_cast; positivity
        · intro Y hY he
          have := card_le_card (inter_subset_left : Y ∩ T ⊆ Y)
          rw [he, (mem_powersetCard.mp hY).2] at this
          exact hBd this
    calc _ = ∑ Y ∈ powersetCard d (univ : PointSet n) with Y ∩ T = B, x^B.card :=
          sum_congr rfl fun Y hY => by rw [(mem_filter.mp hY).2]
      _ = (((powersetCard d (univ : PointSet n)).filter fun Y => Y ∩ T = B).card : ℝ) *
            x^B.card := by rw [sum_const, nsmul_eq_mul]
      _ ≤ w^B.card * (d+k).choose d * x^B.card := by gcongr
      _ = _ := by rw [mul_pow, one_pow]; ring
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [← sum_mul, Finset.sum_pow_mul_eq_add_pow, hT, add_comm]

end StarProofLargeK
