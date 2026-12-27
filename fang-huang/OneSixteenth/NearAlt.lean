module
public import OneSixteenth.NearAlt.Bounds
public import OneSixteenth.NearAlt.Ent
public import OneSixteenth.NearAlt.Small

@[expose] public section


/-! # The near alternative at density one sixteenth

For `F` with `2ⁿ = 16|F|` holding at least `15/16` of a codimension-four subcube
`C = {x | ∀ i ∈ Q, x i = c i}`, the outside fractions `η_k = nearEta F Q c k` and the levels
`V_j = nearV F Q c j` of `H = 16·1_{F∖C} - 16·1_{C∖F}` satisfy every field of
`Near n (lev F) η1 η2 η3 η4 V` (CertNear.lean) except `v12` (`near_fields`). With `v12` as a
hypothesis this gives `LevelAlt n (lev F)` (`levelAlt_near`). `v12_near` proves `v12`, and
`levelAlt_near'` removes the hypothesis. Down-closure is not used. -/
namespace FangHuang
open Finset NA
variable {n : ℕ}

/-- Every field of `Near` except `v12`. -/
structure NearPart (n : ℕ) (w : ℕ → ℝ) (η1 η2 η3 η4 : ℝ) (V : ℕ → ℝ) : Prop where
  h1 : 0 ≤ η1
  h2 : 0 ≤ η2
  h3 : 0 ≤ η3
  h4 : 0 ≤ η4
  small : 16*(η1+η2+η3+η4) ≤ 1
  pos : ∀ j, 0 ≤ V j
  v0 : V 0 = 0
  total : ∑ j ∈ range (n+1), V j = 32*(η1+η2+η3+η4)
  w1 : w 1 = 4 - 2*(2*η1+4*η2+6*η3+8*η4) + V 1
  w2 : w 2 = 6 - 2*(6*η1+8*η2+6*η3) + V 2
  w3 : w 3 = 4 - 2*(6*η1+4*η2+2*η3+8*η4) + V 3
  w4 : w 4 = 1 - 2*(2*η1+2*η3) + V 4
  high : ∀ j, 5 ≤ j → w j = V j
  v1 : V 1 ≤ 3*(η1+η2+η3+η4)
  vn : V n ≤ 4*(η1+η2+η3+η4)^2
  v1n : V 1 ≤ 4*n*(η1+η2+η3+η4)^2
  v2n : V 2 ≤ 2*n*(n-1)*(η1+η2+η3+η4)^2

theorem NearPart.near {w : ℕ → ℝ} {η1 η2 η3 η4 : ℝ} {V : ℕ → ℝ}
    (h : NearPart n w η1 η2 η3 η4 V)
    (v12 : 2*V 1 + V 2 + V n ≤ 16*(η1+η2+η3+η4) + 16*(η2+η3+η4)) :
    Near n w η1 η2 η3 η4 V :=
  ⟨h.h1, h.h2, h.h3, h.h4, h.small, h.pos, h.v0, h.total, h.w1, h.w2, h.w3, h.w4, h.high, h.v1,
    v12, h.vn, h.v1n, h.v2n⟩

namespace NA

theorem card_level (j : ℕ) :
    ((univ.filter fun S : Finset (Fin n) => S.card = j).card : ℝ) = (n.choose j : ℝ) := by
  have : (univ.filter fun S : Finset (Fin n) => S.card = j) = (univ : Finset (Fin n)).powersetCard j := by
    ext S; simp [mem_powersetCard]
  rw [this, card_powersetCard, card_univ, Fintype.card_fin]

theorem levF_le (φ : Vertex n → ℝ) (B : ℝ) (hB : ∀ S, |ft φ S| ≤ B) (j : ℕ) :
    LC.levF φ j ≤ (n.choose j : ℝ) * B^2 := by
  rw [LC.levF, ← card_level j, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun S _ => ?_
  have := hB S
  have h0 := abs_nonneg (ft φ S)
  rw [← sq_abs]; nlinarith

theorem sum_levF (φ : Vertex n → ℝ) :
    ∑ j ∈ range (n+1), LC.levF φ j = ex fun x => φ x * φ x := by
  rw [← parseval_two]
  unfold LC.levF
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n+1)) (g := card)]
  · refine sum_congr rfl fun j _ => sum_congr ?_ fun S _ => sq _
    rfl
  · intro S _; rw [mem_range]; have := card_le_univ S; simp at this; omega

end NA

/-- Every field of `Near` except `v12`, for the outside fractions and perturbation
levels of a family near a codimension-four subcube. -/
theorem near_fields (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (Q : Finset (Fin n)) (c : Fin n → Bool) (hQ : Q.card = 4)
    (hC : 15 * 2^(n-4) ≤ 16 * (F.filter fun x => ∀ i ∈ Q, x i = c i).card) :
    NearPart n (lev F) (nearEta F Q c 1) (nearEta F Q c 2) (nearEta F Q c 3) (nearEta F Q c 4)
      (nearV F Q c) := by
  obtain ⟨eM, c1, c2, c3, c4⟩ := cross_vals F Q c hQ hF
  have eP := ex_P F Q c hQ
  set η1 := nearEta F Q c 1
  set η2 := nearEta F Q c 2
  set η3 := nearEta F Q c 3
  set η4 := nearEta F Q c 4
  set η := η1+η2+η3+η4 with hη
  have nn (k : ℕ) : 0 ≤ nearEta F Q c k := by unfold nearEta; positivity
  have η0 : 0 ≤ η := by have := nn 1; have := nn 2; have := nn 3; have := nn 4; linarith
  have hN := two_pow_pos' (n := n)
  -- the size of the subcube and `16η ≤ 1`
  have hn4 : 4 ≤ n := by have := card_le_univ Q; simp at this; omega
  have hcube : 16 * ((cube Q c).card : ℝ) = 2^n := by
    have := ex_cube Q hQ c
    rw [ex_ind] at this
    field_simp at this; linarith
  have small : 16 * η ≤ 1 := by
    have hfc : (F.filter fun x => ∀ i ∈ Q, x i = c i) = cube Q c ∩ F := by
      ext x; simp [cube, and_comm]
    rw [hfc] at hC
    have hsd := card_sdiff_add_card_inter (cube Q c) F
    have hC' : (15:ℝ) * 2^(n-4) ≤ 16 * ((cube Q c ∩ F).card : ℝ) := by exact_mod_cast hC
    have hsd' : ((cube Q c \ F).card : ℝ) + (cube Q c ∩ F).card = (cube Q c).card := by
      exact_mod_cast hsd
    have h2 : (2:ℝ)^n = 16 * 2^(n-4) := by
      rw [show n = (n-4) + 4 by omega, pow_add]; norm_num; ring
    rw [← eM, etaM]
    rw [mul_div_assoc', div_le_one hN]
    nlinarith
  -- coefficient bound
  have hB (S : Finset (Fin n)) : |ft (nearH F Q c) S| ≤ 2 * η := by
    have := abs_ft_H F Q c S
    rw [eP, eM] at this; linarith
  refine ⟨nn 1, nn 2, nn 3, nn 4, small, fun j => by unfold nearV LC.levF; exact sum_nonneg fun _ _ => sq_nonneg _, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- v0
    rw [nearV, LC.levF_zero, ft_empty, ex_H F Q c hQ hF]; norm_num
  · -- total, by Parseval
    unfold nearV
    rw [sum_levF]
    simp_rw [← sq, sq_H]
    rw [ex_mul, ex_add, eP, ex_ind, ← etaM, eM]; ring
  · rw [lev_eq F Q c hQ hF, c1]; norm_num [Nat.choose_succ_succ]; ring
  · rw [lev_eq F Q c hQ hF, c2]; norm_num [Nat.choose_succ_succ]; ring
  · rw [lev_eq F Q c hQ hF, c3]; norm_num [Nat.choose_succ_succ]; ring
  · rw [lev_eq F Q c hQ hF, c4]; norm_num [Nat.choose_succ_succ]; ring
  · intro j hj
    rw [lev_eq F Q c hQ hF, cross_high F Q c hQ j hj, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · -- v1, by Jensen
    set T := (F \ cube Q c) ∪ (cube Q c \ F) with hT
    by_cases hTn : T.Nonempty
    · have hTc : (T.card : ℝ) = (F \ cube Q c).card + (cube Q c \ F).card := by
        rw [hT, card_union_of_disjoint (disjoint_sdiff_sdiff)]; push_cast; ring
      have hb : 2 * η = 16 * T.card / 2^n := by
        have : 2 * η = ex (ind 16 (F \ cube Q c)) + etaM F Q c := by rw [eP, eM]; ring
        rw [hTc, this, ex_ind, etaM]; ring
      have hJ := jensen_one (nearH F Q c) T 16 (2*η) (by norm_num) hTn
        (fun x hx => by
          unfold nearH ind
          rw [hT, mem_union, not_or] at hx
          rw [if_neg hx.1, if_neg hx.2]; norm_num)
        (fun x => by
          rw [abs_H]; unfold ind
          by_cases h1 : x ∈ F <;> by_cases h2 : x ∈ cube Q c <;> simp [h1, h2])
        hb
      have hpos : 0 < η := by
        have : (0:ℝ) < T.card := by exact_mod_cast hTn.card_pos
        have : 0 < 16 * (T.card : ℝ) / 2^n := by positivity
        linarith
      rw [show 2 * 16 / (2 * η) = 16 / η by field_simp] at hJ
      have hl := log_bound η hpos small
      rw [nearV, LC.levF_one]
      nlinarith
    · have h0 : ∀ S, ft (nearH F Q c) S = 0 := by
        intro S
        have : nearH F Q c = fun _ => 0 := by
          funext x
          rw [not_nonempty_iff_eq_empty] at hTn
          have hx : x ∉ T := by rw [hTn]; simp
          unfold nearH ind
          rw [hT, mem_union, not_or] at hx
          rw [if_neg hx.1, if_neg hx.2]; norm_num
        rw [this, ft]; simp [ex]
      rw [nearV, LC.levF_one]; simp [h0]; linarith
  · have := levF_le (nearH F Q c) (2*η) hB n
    rw [Nat.choose_self] at this; unfold nearV; push_cast at this; nlinarith
  · have := levF_le (nearH F Q c) (2*η) hB 1
    rw [Nat.choose_one_right] at this; unfold nearV; nlinarith
  · have := levF_le (nearH F Q c) (2*η) hB 2
    rw [Nat.cast_choose_two] at this; unfold nearV; nlinarith

/-- With `v12` for these `η` and `V` as a hypothesis, the near alternative. -/
theorem levelAlt_near (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (Q : Finset (Fin n)) (c : Fin n → Bool) (hQ : Q.card = 4)
    (hC : 15 * 2^(n-4) ≤ 16 * (F.filter fun x => ∀ i ∈ Q, x i = c i).card)
    (v12 : 2 * nearV F Q c 1 + nearV F Q c 2 + nearV F Q c n ≤
      16 * (nearEta F Q c 1 + nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4) +
      16 * (nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4)) :
    LevelAlt n (lev F) :=
  .near _ _ _ _ _ ((near_fields F hF Q c hQ hC).near v12)

namespace NA

theorem ent_ge (φ : Vertex n → ℝ) (hn : 2 ≤ n) :
    LC.levF φ 1 / 3 + LC.levF φ 2 / 9 ≤ ent φ := by
  have e : ent φ = ∑ j ∈ range (n+1), (1/3:ℝ)^j * LC.levF φ j := by
    unfold ent LC.levF
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n+1)) (g := card)]
    · refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
    · intro S _; rw [mem_range]; have := card_le_univ S; simp at this; omega
  rw [e]
  have hsub : ({1, 2} : Finset ℕ) ⊆ range (n+1) := by
    intro j hj; simp at hj; rw [mem_range]; omega
  have := sum_le_sum_of_subset_of_nonneg (f := fun j => (1/3:ℝ)^j * LC.levF φ j) hsub
    (fun j _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_pair (by norm_num)] at this
  linarith

end NA

/-- `v12` when `η₂+η₃+η₄ ≥ η/50`, by Bonami–Beckner hypercontractivity. The complementary case,
which uses the four-sign kernel and the Cauchy–Schwarz/Hölder step for `P₁`, is proved in `v12_near`. -/
theorem v12_of_large_d (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (Q : Finset (Fin n)) (c : Fin n → Bool) (hQ : Q.card = 4)
    (hC : 15 * 2^(n-4) ≤ 16 * (F.filter fun x => ∀ i ∈ Q, x i = c i).card)
    (hd : nearEta F Q c 1 + nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4 ≤
      50 * (nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4)) :
    2 * nearV F Q c 1 + nearV F Q c 2 + nearV F Q c n ≤
      16 * (nearEta F Q c 1 + nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4) +
      16 * (nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4) := by
  have NP := near_fields F hF Q c hQ hC
  obtain ⟨eM, c1, -, -, -⟩ := cross_vals F Q c hQ hF
  have eP := ex_P F Q c hQ
  set η1 := nearEta F Q c 1
  set η2 := nearEta F Q c 2
  set η3 := nearEta F Q c 3
  set η4 := nearEta F Q c 4
  set η := η1+η2+η3+η4 with hη
  have hn4 : 4 ≤ n := by have := card_le_univ Q; simp at this; omega
  have η0 : 0 ≤ η := by have := NP.h1; have := NP.h2; have := NP.h3; have := NP.h4; linarith
  have small := NP.small
  -- `V₁ ≥ η²` from the four coefficients on `Q`
  have hV1 : η^2 ≤ nearV F Q c 1 := by
    have hc : cross F Q c 1 = ∑ i ∈ Q, chi {i} c * ft (nearH F Q c) {i} := by
      rw [cross, powersetCard_one, sum_map]; rfl
    have cs := sq_sum_le_card_mul_sum_sq (s := Q) (f := fun i => chi {i} c * ft (nearH F Q c) {i})
    rw [← hc, hQ] at cs
    have e2 : ∑ i ∈ Q, (chi {i} c * ft (nearH F Q c) {i})^2 = ∑ i ∈ Q, ft (nearH F Q c) {i} ^ 2 :=
      sum_congr rfl fun i _ => by rw [mul_pow, chi_sq, one_mul]
    rw [e2] at cs
    have hsub : ∑ i ∈ Q, ft (nearH F Q c) {i} ^ 2 ≤ ∑ i, ft (nearH F Q c) {i} ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun _ _ _ => sq_nonneg _
    rw [nearV, LC.levF_one]
    have h1 := NP.h1; have h2 := NP.h2; have h3 := NP.h3; have h4 := NP.h4
    have : (2*η)^2 ≤ cross F Q c 1 ^ 2 := by
      rw [c1]; nlinarith
    push_cast at cs
    nlinarith
  -- energies
  have hH : nearH F Q c = fun x => ind 16 (F \ cube Q c) x - ind 16 (cube Q c \ F) x := rfl
  have hE := ent_sub_le (ind 16 (F \ cube Q c)) (ind 16 (cube Q c \ F))
    (fun x => by unfold ind; split <;> norm_num) (fun x => by unfold ind; split <;> norm_num)
  rw [← hH] at hE
  have hP := ent_ind (F \ cube Q c)
  rw [← ex_ind, eP] at hP
  have hM := ent_M_le F Q c hQ
  rw [← etaM, eM] at hM
  have hP0 := ent_nonneg (ind 16 (F \ cube Q c))
  have hM0 := ent_nonneg (ind 16 (cube Q c \ F))
  have hP' : ent (ind 16 (F \ cube Q c)) ≤ η := by
    have : ent (ind 16 (F \ cube Q c)) ^ 2 ≤ η ^ 2 := by
      refine hP.trans ?_; nlinarith [sq_nonneg η]
    exact abs_le_of_sq_le_sq' this η0 |>.2
  have hM' : ent (ind 16 (cube Q c \ F)) ≤ 64/81 * η := by
    have : ent (ind 16 (cube Q c \ F)) ^ 2 ≤ (64/81 * η) ^ 2 := by
      refine hM.trans ?_; nlinarith [sq_nonneg η]
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  have hge := ent_ge (nearH F Q c) (by omega)
  have hVn := NP.vn
  unfold nearV at hV1 hVn ⊢
  nlinarith


/-- **The bound `v12`**, with no hypothesis beyond the setting. For `d ≥ 1/50` this is
`v12_of_large_d`; for `d < 1/50` the split `P = P₁ + P₂` of NearAlt/Small.lean. -/
theorem v12_near (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (Q : Finset (Fin n)) (c : Fin n → Bool) (hQ : Q.card = 4)
    (hC : 15 * 2^(n-4) ≤ 16 * (F.filter fun x => ∀ i ∈ Q, x i = c i).card) :
    2 * nearV F Q c 1 + nearV F Q c 2 + nearV F Q c n ≤
      16 * (nearEta F Q c 1 + nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4) +
      16 * (nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4) := by
  by_cases hd : nearEta F Q c 1 + nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4 ≤
      50 * (nearEta F Q c 2 + nearEta F Q c 3 + nearEta F Q c 4)
  · exact v12_of_large_d F hF Q c hQ hC hd
  push Not at hd
  have NP := near_fields F hF Q c hQ hC
  obtain ⟨eM, c1, -, -, -⟩ := cross_vals F Q c hQ hF
  have eP := ex_P F Q c hQ
  have eD2 := ex_D2 F Q c hQ
  set η1 := nearEta F Q c 1
  set η2 := nearEta F Q c 2
  set η3 := nearEta F Q c 3
  set η4 := nearEta F Q c 4
  set η := η1+η2+η3+η4 with hη
  have hn4 : 4 ≤ n := by have := card_le_univ Q; simp at this; omega
  have h1 := NP.h1; have h2 := NP.h2; have h3 := NP.h3; have h4 := NP.h4
  have η0 : 0 ≤ η := by linarith
  have ηpos : 0 < η := by linarith
  have small := NP.small
  -- `V₁ ≥ η²` from the four coefficients on `Q`
  have hV1 : η^2 ≤ nearV F Q c 1 := by
    have hc : cross F Q c 1 = ∑ i ∈ Q, chi {i} c * ft (nearH F Q c) {i} := by
      rw [cross, powersetCard_one, sum_map]; rfl
    have cs := sq_sum_le_card_mul_sum_sq (s := Q) (f := fun i => chi {i} c * ft (nearH F Q c) {i})
    rw [← hc, hQ] at cs
    have e2 : ∑ i ∈ Q, (chi {i} c * ft (nearH F Q c) {i})^2 = ∑ i ∈ Q, ft (nearH F Q c) {i} ^ 2 :=
      sum_congr rfl fun i _ => by rw [mul_pow, chi_sq, one_mul]
    rw [e2] at cs
    have hsub : ∑ i ∈ Q, ft (nearH F Q c) {i} ^ 2 ≤ ∑ i, ft (nearH F Q c) {i} ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun _ _ _ => sq_nonneg _
    rw [nearV, LC.levF_one]
    have h1 := NP.h1; have h2 := NP.h2; have h3 := NP.h3; have h4 := NP.h4
    have : (2*η)^2 ≤ cross F Q c 1 ^ 2 := by
      rw [c1]; nlinarith
    push_cast at cs
    nlinarith
  -- energies
  have hH : nearH F Q c = fun x => ind 16 (F \ cube Q c) x - ind 16 (cube Q c \ F) x := rfl
  have hE := ent_sub_le (ind 16 (F \ cube Q c)) (ind 16 (cube Q c \ F))
    (fun x => by unfold ind; split <;> norm_num) (fun x => by unfold ind; split <;> norm_num)
  rw [← hH] at hE
  set z := Real.sqrt η with hzdef
  have hz0 : 0 < z := Real.sqrt_pos.mpr ηpos
  have hz2 : z^2 = η := Real.sq_sqrt η0
  have hz4 : z ≤ 1/4 := by nlinarith
  have hz3 : z^3 ≤ η/4 := by
    have : z^3 = z * η := by rw [← hz2]; ring
    rw [this]; nlinarith
  -- `𝓔(M) ≤ (4/3)⁴ z³`
  have hM := ent_M_le F Q c hQ
  rw [← etaM, eM] at hM
  have hM0 := ent_nonneg (ind 16 (cube Q c \ F))
  have hM' : ent (ind 16 (cube Q c \ F)) ≤ (4/3)^4 * z^3 := by
    have : ent (ind 16 (cube Q c \ F)) ^ 2 ≤ ((4/3)^4 * z^3) ^ 2 := by
      refine hM.trans (le_of_eq ?_); rw [← hz2]; ring
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  -- `𝓔(P) = 𝓔(P₁) + 2 bil + 𝓔(P₂)`
  have ePs : ind 16 (F \ cube Q c) = fun x => ind 16 (D1 F Q c) x + ind 16 (D2 F Q c) x :=
    funext (point_P F Q c)
  have hPsum := ent_add (ind 16 (D1 F Q c)) (ind 16 (D2 F Q c))
  rw [← ePs] at hPsum
  set e1 := ent (ind 16 (D1 F Q c))
  set e2 := ent (ind 16 (D2 F Q c))
  set b := bil (ind 16 (D1 F Q c)) (ind 16 (D2 F Q c))
  have e10 : 0 ≤ e1 := ent_nonneg _
  have e20 : 0 ≤ e2 := ent_nonneg _
  have he1 : e1 ≤ (4/3)^4 * (131/125) * z^3 := by
    have := ent_P1 F Q c hQ z hz0.le (by rw [hz2]; linarith)
    have : z * e1 ≤ z * ((4/3)^4 * (131/125) * z^3) := by
      refine this.trans (le_of_eq ?_); ring
    exact le_of_mul_le_mul_left this hz0
  have he2 : e2 ≤ 3/250 * z^3 := by
    have h := ent_ind (D2 F Q c)
    rw [← ex_ind, eD2] at h
    have ha : η2 + η3 + η4 ≤ z^2 / 50 := by rw [hz2]; linarith
    have ha0 : 0 ≤ η2 + η3 + η4 := by linarith
    have : e2 ^ 2 ≤ (3/250 * z^3) ^ 2 := by
      refine h.trans ?_
      have := pow_le_pow_left₀ ha0 ha 3
      rw [show (3/250*z^3)^2 = 18/125000*z^6 by ring]
      have e : (z^2/50)^3 = 1/125000 * z^6 := by ring
      rw [e] at this
      linarith [pow_pos hz0 6]
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  have hb : b ≤ 1/5 * z^3 := by
    have cs := bil_sq_le (ind 16 (D1 F Q c)) (ind 16 (D2 F Q c))
    have : b ^ 2 ≤ (1/5 * z^3) ^ 2 := by
      refine cs.trans ?_
      have := mul_le_mul he1 he2 e20 (by positivity)
      refine this.trans ?_
      rw [show (4/3:ℝ)^4 * (131/125) * z^3 * (3/250 * z^3) = 100608/2531250 * z^6 by ring,
        show (1/5 * z^3)^2 = 1/25 * z^6 by ring]
      linarith [pow_pos hz0 6]
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  have hge := ent_ge (nearH F Q c) (by omega)
  have hVn := NP.vn
  have hz3' : 0 ≤ z^3 := by positivity
  have hsq : η^2 ≤ η/16 := by
    have := mul_le_mul_of_nonneg_left small η0
    nlinarith only [this]
  unfold nearV at hV1 hVn ⊢
  linarith only [hge, hE, hPsum, he1, he2, hb, hM', hV1, hVn, hz3, hsq, h1, h2, h3, h4]

/-- **The near alternative without hypotheses.** -/
theorem levelAlt_near' (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (Q : Finset (Fin n)) (c : Fin n → Bool) (hQ : Q.card = 4)
    (hC : 15 * 2^(n-4) ≤ 16 * (F.filter fun x => ∀ i ∈ Q, x i = c i).card) :
    LevelAlt n (lev F) :=
  levelAlt_near F hF Q c hQ hC (v12_near F hF Q c hQ hC)

end FangHuang
