module

public import Fusible.R2w

@[expose] public section

/-! The stronger bound from the weak-R2 proof, reusing the window arithmetic,
chain, and small-height facts from `R2w`. The value `1` is the exceptional
base and remains covered by the weak bound in that module. -/

namespace FusibleNumber.R2

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.Cell FusibleNumber.SE1

private theorem tree_value_bound {z : ℚ} {n : ℕ} (t : FusH z n) : z ≤ (n : ℚ)/2 := by
  induction t with
  | zero => norm_num
  | fuse a b i j _ _ _ ha hb =>
    have ii : (i : ℚ) ≤ (max i j : ℕ) := by exact_mod_cast le_max_left i j
    have jj : (j : ℚ) ≤ (max i j : ℕ) := by exact_mod_cast le_max_right i j
    push_cast at ii jj ⊢
    linarith

private theorem height_three_small {y : ℚ} (hyh : hmax y = 3) (hy : IsFusible y)
    (hy_gt : 5/4 < y) : False := by
  have t := fusH_hmax hy
  rw [hyh] at t
  have hi := tree_value_bound t
  obtain ⟨j, hj⟩ := t.dyadic_self
  norm_num at hi hj
  have jl : (10 : ℤ) < j := by
    exact_mod_cast (show (10 : ℚ) < j by linarith)
  have ju : j ≤ (12 : ℤ) := by
    exact_mod_cast (show (j : ℚ) ≤ 12 by linarith)
  have h7 : FusH (7/8 : ℚ) 3 := by
    convert fusH_window FusH.zero 3 using 1; norm_num
  have h9 : IsFusible (9/8 : ℚ) := by
    have f := (succ_eq one_fus).1
    change IsFusible (1+gapOf (1:ℚ)) at f
    rwa [gapOf_one,show (1:ℚ)+1/8=9/8 by norm_num] at f
  rcases (show j = 11 ∨ j = 12 by omega) with h | h
  · rw [h] at hj
    have tr := FusH.fuse _ _ _ _ h7 h7 (by norm_num)
    have eq : ((7/8 : ℚ)+7/8+1)/2=y := by linarith
    rw [eq] at tr
    have bound := le_hmax tr
    rw [hyh] at bound
    omega
  · rw [h] at hj
    have tr := FusH.fuse _ _ _ _ h7 (fusH_hmax h9) (by norm_num)
    have eq : ((7/8 : ℚ)+9/8+1)/2=y := by linarith
    rw [eq] at tr
    have bound := le_hmax tr
    rw [hyh] at bound
    omega

/-- Endings for Cases I and II (partner `o`, `ρ = p`). -/
private theorem strong_ends {y : ℚ} (hy : IsFusible y) {m : ℕ}
    (hm : hmax y = m + 1) (hm2 : 2 ≤ m)
    (IH : ∀ P, IsFusible P → 0 < P → ¬ IsSucc P → 1 < P → P < y → hmax (P + 4 * gapOf P) ≤ hmax P + 1)
    {p o : ℚ} (hp : IsFusible p) (ho : IsFusible o)
    (hY : (p + o + 1) / 2 = y + 4 * gapOf y) (hK : m + 1 < hmax p) (hE : Ends p m) (hpo : |p - o| < 1)
    (hV8 : ∀ v, 0 < p - v → p - v ≤ 2 * (1 / 2 ^ m) → |v - o| < 1) : False := by
  have hg : gapOf y = 1 / 2 ^ (m + 2) := by rw [gapOf_eq, hm]
  have h4 : 4 * gapOf y = 1 / 2 ^ m := by rw [hg, pow_add]; field_simp; norm_num
  have pm := pw_pos m
  have e2 := pw_two m
  obtain ⟨w, hw, ⟨hpw, hwh⟩ | ⟨β, hβ, hpw, hwh⟩⟩ := hE
  · -- (L)
    have hval := hV8 w (by rw [hpw]; positivity) hpw.le
    have hwo : (w + o + 1) / 2 = y := by linarith
    have hb := fuse_bound (fusH_hmax hw) ho hval
    rw [hwo, hm] at hb
    have hw0 : 0 < w := by
      rcases hw.nonneg.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, hmax_zero] at hwh; omega
    rcases (show hmax w = m - 1 ∨ hmax w = m by omega) with h1 | h1
    · have e : p = w + 2 * gapOf w := by
        rw [two_gapOf, h1, pw_pred (show 1 ≤ m by omega)]; linarith
      have := (kz hw hw0).2.2.2.1
      rw [← e, h1] at this
      omega
    · have e1 : 2 * gapOf w = 1 / 2 ^ m := by rw [two_gapOf, h1]
      by_cases hs : IsSucc w
      · obtain ⟨hx0, hx00, -⟩ := runlim_ns hw
        have hk := kz_succ hw hw0 hs (by omega)
        rw [h1] at hk
        have ep : p = (w + 2 * gapOf w) + 1 / 2 ^ m := by rw [e1]; linarith
        rcases eq_or_lt_of_le hk with hk | hk
        · have e3 : 2 * gapOf (w + 2 * gapOf w) = 1 / 2 ^ m := by rw [two_gapOf, hk]
          have := (kz hx0 hx00).2.2.2.1
          have ep' : w + 2 * gapOf w + 2 * gapOf (w + 2 * gapOf w) = p := by rw [e3]; linarith
          rw [ep', hk] at this
          omega
        · have := above_run hx0 hp (by rw [ep]; linarith) (by
            rw [ep]; have := pw_le (show hmax (w + 2 * gapOf w) + 1 ≤ m by omega); linarith)
          omega
      · have hwy : w < y := by rw [← hwo]; exact fuse_gt_left hval
        have e : w + 4 * gapOf w = p := by linarith
        rcases (limit_ge_one hw hw0 hs).lt_or_eq with hgt | heq
        · have bound := IH w hw hw0 hs hgt hwy
          rw [e, h1] at bound
          omega
        · have hw1 : w = 1 := heq.symm
          have hm_eq : m = 2 := by rw [hw1, hmax_one_eq] at h1; omega
          have hp32 : p = 3/2 := by
            rw [hw1, gapOf_one] at e
            linarith
          have hy_gt : 5/4 < y := by
            rw [hw1] at hwo
            have legt := (abs_lt.mp hpo).2
            linarith
          exact height_three_small (by omega) hy hy_gt
  · -- (E)
    have hval := hV8 w (by rw [hpw]; positivity) (by
      rw [hpw]; have := pw_lt (show m < β by omega); linarith)
    have hwo : (w + o + 1) / 2 = y + 1 / 2 ^ (m + 1) - 1 / 2 ^ (β + 1) := by
      have := pw_two (m + 1); have := pw_two β; linarith
    obtain ⟨hpF, hph⟩ := rp hy hm (show m + 1 ≤ β by omega)
    have hts : IsSucc ((w + o + 1) / 2) := by
      refine ⟨_, hpF, ?_⟩
      rw [gapOf_eq, hph, hwo]; have := pw_two β; linarith
    have hw0 : 0 < w := by
      rcases hw.nonneg.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, hmax_zero] at hwh; omega
    have hs : IsSucc w := by
      by_contra hs
      exact limit_fuse_ns hw hw0 hs ho hval hts
    obtain ⟨hx0, -, -⟩ := runlim_ns hw
    have hk := kz_succ hw hw0 hs (by omega)
    rw [hwh] at hk
    have e1 : 2 * gapOf w = 1 / 2 ^ m := by rw [two_gapOf, hwh]
    have ep : p = (w + 2 * gapOf w) + 1 / 2 ^ β := by rw [e1]; linarith
    have := above_run hx0 hp (by rw [ep]; have := pw_pos β; linarith) (by
      rw [ep]; have := pw_le (show hmax (w + 2 * gapOf w) + 1 ≤ β by omega); linarith)
    omega

/-- The main claim: every child of `Y = y + 4m(y)` has height at most `h(y)`. -/
private theorem strong_main {y : ℚ} (hy : IsFusible y) (hpos : 0 < y) (hns : ¬ IsSucc y) (hy1 : 1 < y)
    (IH : ∀ P, IsFusible P → 0 < P → ¬ IsSucc P → 1 < P → P < y → hmax (P + 4 * gapOf P) ≤ hmax P + 1)
    {p o : ℚ} (hp : IsFusible p) (ho : IsFusible o) (hpo : |p - o| < 1)
    (hY : (p + o + 1) / 2 = y + 4 * gapOf y) : hmax p ≤ hmax y := by
  have h3 := three_le_hmax hy hpos hns hy1
  obtain ⟨m, hm⟩ : ∃ m, hmax y = m + 1 := ⟨hmax y - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  rw [hm]
  by_contra hK
  push Not at hK
  have hg : gapOf y = 1 / 2 ^ (m + 2) := by rw [gapOf_eq, hm]
  have h4 : 4 * gapOf y = 1 / 2 ^ m := by rw [hg, pow_add]; field_simp; norm_num
  have pm := pw_pos m
  have e2 := pw_two m
  have e3 := pw_two (m + 1)
  have hm8 : 2 * (1 / 2 ^ m : ℚ) ≤ 1 / 2 := by
    have := pw_le (show 1 ≤ m - 1 by omega)
    have := pw_pred (show 1 ≤ m by omega)
    norm_num at *; linarith
  have hpo' := abs_lt.mp hpo
  have hYdef : 2 * (y + 4 * gapOf y) - 1 - o = p := by linarith
  rcases lt_or_ge p o with hlt | hI
  · by_cases hoy : o < y
    · -- Case II
      have hV : ∀ v, 0 < (2 * (y + 4 * gapOf y) - 1 - o) - v →
          (2 * (y + 4 * gapOf y) - 1 - o) - v < 2 * (1 / 2 ^ m) → |v - o| < 1 := by
        intro v h1 h2; rw [hYdef] at h1 h2; rw [abs_lt]; constructor <;> linarith
      have hW := win_of hy hpos hns hm ho hV
      rw [hYdef] at hW
      have hE := start hm2 hW hp (by omega)
      exact strong_ends hy hm hm2 IH hp ho hY hK hE hpo (fun v h1 h2 => by
        rw [abs_lt]; constructor <;> linarith)
    · -- Case III
      push Not at hoy
      set ρ := 2 * (y + 4 * gapOf y) - 1 - y with hρ
      have hρ' : ρ = y - 1 + 2 * (1 / 2 ^ m) := by rw [hρ]; linarith
      have hV : ∀ v, 0 < ρ - v → ρ - v < 2 * (1 / 2 ^ m) → |v - y| < 1 := by
        intro v h1 h2; rw [abs_lt]; constructor <;> linarith
      have hW := win_of hy hpos hns hm hy hV
      have hoY : o < y + 4 * gapOf y := by rw [← hY]; exact fuse_gt_right hpo
      have hc : ρ - p = o - y := by linarith
      have hE : Ends ρ m := by
        rcases hoy.lt_or_eq with hoy' | hoy'
        · obtain ⟨α, β, hmα, hαβ, hcab, hpb⟩ := hW p hp (by linarith) (by linarith)
          obtain ⟨i, j, hij, -⟩ := chain_mem hy hpos hns ho hoy hoY
          have hcij : o - y = 1 / 2 ^ m * (1 - 1 / 2 ^ i) +
              1 / 2 ^ (m + 1) * (1 / 2 ^ i) * (1 - 1 / 2 ^ j) := by
            rw [hij, hg, pow_add, pow_add]; field_simp; ring
          have hc4 : 1 / 2 ^ (m + 2) ≤ o - y := by
            have q1 := pw_pos i
            have q2 := pw_pos j
            have l2 := pw_two (m + 1)
            have l1 := pw_two m
            have pm1 := pw_pos (m + 1)
            have c2 : (1 : ℚ) / 2 ^ 1 = 1 / 2 := by norm_num
            have lj : (1 : ℚ) / 2 ^ j ≤ 1 := by
              have := pw_le (Nat.zero_le j); rwa [pow_zero, div_one] at this
            rcases Nat.eq_zero_or_pos i with hi | hi
            · have eA : (1 : ℚ) / 2 ^ i = 1 := by rw [hi]; norm_num
              rw [eA, mul_one, sub_self, mul_zero, zero_add] at hcij
              rcases Nat.eq_zero_or_pos j with hj | hj
              · have eB : (1 : ℚ) / 2 ^ j = 1 := by rw [hj]; norm_num
                rw [eB] at hcij; linarith
              · have hB := pw_le (show 1 ≤ j by omega)
                have := mul_le_mul_of_nonneg_left hB pm1.le
                have e5 : (1 : ℚ) / 2 ^ (m + 1) * (1 - 1 / 2 ^ j) =
                    1 / 2 ^ (m + 1) - 1 / 2 ^ (m + 1) * (1 / 2 ^ j) := by ring
                linarith
            · have hA := pw_le (show 1 ≤ i by omega)
              have := mul_le_mul_of_nonneg_left hA pm.le
              have q3 : (0 : ℚ) ≤ 1 - 1 / 2 ^ j := by linarith
              have : (0 : ℚ) ≤ 1 / 2 ^ (m + 1) * (1 / 2 ^ i) * (1 - 1 / 2 ^ j) := by positivity
              have e5 : (1 : ℚ) / 2 ^ m * (1 - 1 / 2 ^ i) = 1 / 2 ^ m - 1 / 2 ^ m * (1 / 2 ^ i) := by ring
              linarith
          have hα3 : α ≤ m + 3 := by
            by_contra hc3
            have := pw_le (show m + 4 ≤ α by omega)
            have := pw_le hαβ
            have := pw_two (m + 2)
            have := pw_two (m + 3)
            linarith
          refine chain hm2 hW _ p α β rfl hp hmα hαβ hcab (by omega) ?_ (by linarith)
          intro hab
          by_contra! bad
          have ha := pw_le (show m + 3 ≤ α by omega)
          have hb := pw_lt (show m + 3 < β by omega)
          have two := pw_two (m + 2)
          linarith
        · have hρp : ρ = p := by linarith
          have hW' : Win p m := by rw [← hρp]; exact hW
          rw [hρp]
          exact start hm2 hW' hp (by omega)
      obtain ⟨w, hw, ⟨hpw, hwh⟩ | ⟨β, hβ, hpw, hwh⟩⟩ := hE
      · have hw1 : w = y - 1 := by linarith
        have hy0 : 0 < y - 1 := by linarith
        have := hmax_add_one (hw1 ▸ hw) hy0
        rw [show y - 1 + 1 = y by ring, hm, ← hw1] at this
        omega
      · obtain ⟨P', hP'⟩ := (fusH_hmax hw).dyadic_self
        obtain ⟨P, hP⟩ := EnxLimit.enxLimitDyadic y hy hpos hns
        rw [hm, show m + 1 - 1 = m by omega] at hP
        rw [hwh] at hP'
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hβ
        have e1 : (1 : ℚ) / 2 ^ (m + 1 + t) = y - 1 + 1 / 2 ^ m - w := by linarith
        rw [hP, hP'] at e1
        have e2 : (1 : ℚ) = ((P - 2 ^ m + 1 - P' : ℤ) : ℚ) * 2 ^ (t + 1) := by
          push_cast
          have h2m : (0 : ℚ) < 2 ^ m := by positivity
          have : (2 : ℚ) ^ (m + 1 + t) = 2 ^ m * 2 ^ (t + 1) := by ring
          rw [this] at e1
          field_simp at e1
          linarith
        have e3 : (1 : ℤ) = 2 * ((P - 2 ^ m + 1 - P') * 2 ^ t) := by
          have h5 : (1 : ℤ) = (P - 2 ^ m + 1 - P') * 2 ^ (t + 1) := by exact_mod_cast e2
          calc (1 : ℤ) = (P - 2 ^ m + 1 - P') * 2 ^ (t + 1) := h5
            _ = 2 * ((P - 2 ^ m + 1 - P') * 2 ^ t) := by ring
        generalize (P - 2 ^ m + 1 - P') * 2 ^ t = W at e3
        omega
  · -- Case I
    have hV : ∀ v, 0 < (2 * (y + 4 * gapOf y) - 1 - o) - v →
        (2 * (y + 4 * gapOf y) - 1 - o) - v < 2 * (1 / 2 ^ m) → |v - o| < 1 := by
      intro v h1 h2; rw [hYdef] at h1 h2; rw [abs_lt]; constructor <;> linarith
    have hW := win_of hy hpos hns hm ho hV
    rw [hYdef] at hW
    have hE := start hm2 hW hp (by omega)
    exact strong_ends hy hm hm2 IH hp ho hY hK hE hpo (fun v h1 h2 => by
      rw [abs_lt]; constructor <;> linarith)

/-- Above one the height of the top of a rank-two chain increases by at most one. -/
theorem rank_two_height {y : ℚ} (hy : IsFusible y) (hgt : 1 < y) (hns : ¬ IsSucc y) :
    hmax (y + 4 * gapOf y) ≤ hmax y + 1 := by
  let motive (t : {z : ℚ // IsFusible z}) : Prop :=
    1 < t.1 → ¬ IsSucc t.1 → hmax (t.1 + 4 * gapOf t.1) ≤ hmax t.1 + 1
  suffices all : ∀ t, motive t from all ⟨y, hy⟩ hgt hns
  intro t
  refine WellFounded.induction (C := motive) wellFounded_lt t ?_
  rintro ⟨x, fx⟩ ih gt ns
  change 1 < x at gt
  change ¬ IsSucc x at ns
  change hmax (x + 4 * gapOf x) ≤ hmax x + 1
  have pos : 0 < x := by linarith
  have small (w : ℚ) (fw : IsFusible w) (_ : 0 < w) (nw : ¬ IsSucc w)
      (wg : 1 < w) (wx : w < x) : hmax (w + 4 * gapOf w) ≤ hmax w + 1 :=
    ih ⟨w, fw⟩ wx wg nw
  apply hmax_le (chain_top_fus fx pos ns)
  intro k hk
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · omega
  · obtain ⟨a, b, i, j, ha, hb, hab, he, rfl⟩ := hk.inv h0
    have h2 := strong_main fx pos ns gt small ha.isFusible hb.isFusible hab he.symm
    have h3 := strong_main fx pos ns gt small hb.isFusible ha.isFusible (by rwa [abs_sub_comm])
      (by rw [he]; ring)
    exact Nat.succ_le_succ (max_le ((le_hmax ha).trans h2) ((le_hmax hb).trans h3))

end FusibleNumber.R2

#print axioms FusibleNumber.R2.rank_two_height
