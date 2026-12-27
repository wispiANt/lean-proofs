module
public import OneSixteenth.General
public import OneSixteenth.FiniteDiam
public import OneSixteenth.FiniteSect
public import OneSixteenth.CertData1
public import OneSixteenth.CertData2
public import OneSixteenth.CertData3
public import OneSixteenth.CertData4
public import OneSixteenth.CertData5
public import OneEighth.Main

@[expose] public section


/-! Dimensions `7 ≤ n < 60` at density one sixteenth, given the alternatives of `LevelAlt`. -/
namespace FangHuang
open Finset
variable {n : ℕ}

section
variable (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F)
include hF hd

theorem base_of_downClosed : Base n (lev F) := by
  have h0 : 0 < F.card := by exact_mod_cast card_pos16 F hF
  exact ⟨lev_nonneg F, lev_zero F h0, levels_total16 F hF, distance_row F h0, mono_row F hd⟩

theorem alt_low (h : lev F 1 ≤ 3) : LevelAlt n (lev F) := by
  have hb := base_of_downClosed F hF hd
  have h1 := level_index_row F hF hd 1 fun i => coe_le_one F {i}
  rw [one_mul] at h1
  refine .low h h1 ?_
  have ht := tau_le_one16 F hF hd
  have tot := hb.total
  unfold tau at ht
  -- even levels carry `8 + τ/2`
  have e : ∑ j ∈ range (n+1), (1 + (-1:ℝ)^j) * lev F j =
      16 + ∑ j ∈ range (n+1), (-1)^j * lev F j := by
    rw [← tot, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hn : ∀ j ∈ range (n+1), 0 ≤ (1 + (-1:ℝ)^j) * lev F j := by
    intro j _
    refine mul_nonneg ?_ (lev_nonneg F j)
    rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num
  have h2 : 2 + 2 * lev F 2 ≤ ∑ j ∈ range (n+1), (1 + (-1:ℝ)^j) * lev F j := by
    by_cases h2n : 2 ≤ n
    · have := sum_le_sum_of_subset_of_nonneg (s := {0, 2}) (t := range (n+1))
        (f := fun j => (1 + (-1:ℝ)^j) * lev F j) (by
          intro j hj; simp only [mem_insert, mem_singleton] at hj; exact mem_range.mpr (by omega))
        fun j hj _ => hn j hj
      rw [sum_pair (by norm_num), hb.zero] at this
      norm_num at this ⊢; linarith
    · have : lev F 2 = 0 := by
        refine sum_eq_zero fun s hs => ?_
        have h1 := (mem_filter.mp hs).2
        have h2 := card_le_univ s
        rw [Fintype.card_fin] at h2; omega
      rw [this]
      have := single_le_sum hn (mem_range.mpr (Nat.succ_pos n))
      rw [hb.zero] at this
      norm_num at this ⊢; linarith
  linarith

theorem alt_small (h0 : ∀ i, coe F {i} ≤ 3/8) (h1 : lev F 1 ≤ 398/100)
    (h3 : lev F 1 + lev F 2 ≤ 10 - 9/250 + tau F/4) : FarAlt n (lev F) := by
  have := level_index_row F hF hd _ h0
  exact .small h1 (by linarith) h3

/-- The largest bias is at least `37/100`. -/
theorem alt_split (i : Fin n) (h0 : ∀ j, coe F {j} ≤ coe F {i}) (b0 : 37/100 ≤ coe F {i})
    (h1 : lev F 1 ≤ 398/100) (h1' : n ≤ 12 → 3/4 ≤ coe F {i} → lev F 1 ≤ 397/100)
    (h3 : coe F {i} ≤ 3/4 → lev F 1 + lev F 2 ≤
      10 - min (4*coe F {i} - 1 - 13/4*coe F {i}^2) (3/4 + 7*coe F {i} - 83/8*coe F {i}^2) + tau F/4)
    (h4 : ∀ e ∈ g4tab, (e.1 : ℝ)/1000 ≤ coe F {i} → coe F {i} ≤ (e.2.1 : ℝ)/1000 →
      lev F 1 + lev F 2 ≤ 10 - (e.2.2 : ℝ)/1000 + tau F/4) : FarAlt n (lev F) := by
  obtain ⟨X, Y, Z, hs⟩ := sect_of_downClosed F hF hd i
  exact .split _ X Y Z hs b0 (coe_le_one F _) h1 h1' (level_index_row F hF hd _ h0) h3 h4

/-- All dimensions `7 ≤ n < 60`, by checked integer certificates. -/
theorem finite_good (h7 : 7 ≤ n) (h60 : n < 60) (t : ℕ) (h1 : 3 ≤ t) (h2 : t + 4 ≤ n)
    (ha : LevelAlt n (lev F)) : Good n t (lev F) := by
  have hb := base_of_downClosed F hF hd
  generalize lev F = w at *
  interval_cases n
  · exact row_sound 7 (by norm_num) _ row7 t h1 h2 w hb ha
  · exact row_sound 8 (by norm_num) _ row8 t h1 h2 w hb ha
  · exact row_sound 9 (by norm_num) _ row9 t h1 h2 w hb ha
  · exact row_sound 10 (by norm_num) _ row10 t h1 h2 w hb ha
  · exact row_sound 11 (by norm_num) _ row11 t h1 h2 w hb ha
  · exact row_sound 12 (by norm_num) _ row12 t h1 h2 w hb ha
  · exact row_sound 13 (by norm_num) _ row13 t h1 h2 w hb ha
  · exact row_sound 14 (by norm_num) _ row14 t h1 h2 w hb ha
  · exact row_sound 15 (by norm_num) _ row15 t h1 h2 w hb ha
  · exact row_sound 16 (by norm_num) _ row16 t h1 h2 w hb ha
  · exact row_sound 17 (by norm_num) _ row17 t h1 h2 w hb ha
  · exact row_sound 18 (by norm_num) _ row18 t h1 h2 w hb ha
  · exact row_sound 19 (by norm_num) _ row19 t h1 h2 w hb ha
  · exact row_sound 20 (by norm_num) _ row20 t h1 h2 w hb ha
  · exact row_sound 21 (by norm_num) _ row21 t h1 h2 w hb ha
  · exact row_sound 22 (by norm_num) _ row22 t h1 h2 w hb ha
  · exact row_sound 23 (by norm_num) _ row23 t h1 h2 w hb ha
  · exact row_sound 24 (by norm_num) _ row24 t h1 h2 w hb ha
  · exact row_sound 25 (by norm_num) _ row25 t h1 h2 w hb ha
  · exact row_sound 26 (by norm_num) _ row26 t h1 h2 w hb ha
  · exact row_sound 27 (by norm_num) _ row27 t h1 h2 w hb ha
  · exact row_sound 28 (by norm_num) _ row28 t h1 h2 w hb ha
  · exact row_sound 29 (by norm_num) _ row29 t h1 h2 w hb ha
  · exact row_sound 30 (by norm_num) _ row30 t h1 h2 w hb ha
  · exact row_sound 31 (by norm_num) _ row31 t h1 h2 w hb ha
  · exact row_sound 32 (by norm_num) _ row32 t h1 h2 w hb ha
  · exact row_sound 33 (by norm_num) _ row33 t h1 h2 w hb ha
  · exact row_sound 34 (by norm_num) _ row34 t h1 h2 w hb ha
  · exact row_sound 35 (by norm_num) _ row35 t h1 h2 w hb ha
  · exact row_sound 36 (by norm_num) _ row36 t h1 h2 w hb ha
  · exact row_sound 37 (by norm_num) _ row37 t h1 h2 w hb ha
  · exact row_sound 38 (by norm_num) _ row38 t h1 h2 w hb ha
  · exact row_sound 39 (by norm_num) _ row39 t h1 h2 w hb ha
  · exact row_sound 40 (by norm_num) _ row40 t h1 h2 w hb ha
  · exact row_sound 41 (by norm_num) _ row41 t h1 h2 w hb ha
  · exact row_sound 42 (by norm_num) _ row42 t h1 h2 w hb ha
  · exact row_sound 43 (by norm_num) _ row43 t h1 h2 w hb ha
  · exact row_sound 44 (by norm_num) _ row44 t h1 h2 w hb ha
  · exact row_sound 45 (by norm_num) _ row45 t h1 h2 w hb ha
  · exact row_sound 46 (by norm_num) _ row46 t h1 h2 w hb ha
  · exact row_sound 47 (by norm_num) _ row47 t h1 h2 w hb ha
  · exact row_sound 48 (by norm_num) _ row48 t h1 h2 w hb ha
  · exact row_sound 49 (by norm_num) _ row49 t h1 h2 w hb ha
  · exact row_sound 50 (by norm_num) _ row50 t h1 h2 w hb ha
  · exact row_sound 51 (by norm_num) _ row51 t h1 h2 w hb ha
  · exact row_sound 52 (by norm_num) _ row52 t h1 h2 w hb ha
  · exact row_sound 53 (by norm_num) _ row53 t h1 h2 w hb ha
  · exact row_sound 54 (by norm_num) _ row54 t h1 h2 w hb ha
  · exact row_sound 55 (by norm_num) _ row55 t h1 h2 w hb ha
  · exact row_sound 56 (by norm_num) _ row56 t h1 h2 w hb ha
  · exact row_sound 57 (by norm_num) _ row57 t h1 h2 w hb ha
  · exact row_sound 58 (by norm_num) _ row58 t h1 h2 w hb ha
  · exact row_sound 59 (by norm_num) _ row59 t h1 h2 w hb ha
end

/-- The level score of a codimension-four subcube. -/
theorem cube_score4 (C : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) (hC : 0 < C.card) (hQ : Q.card = 4)
    (f : ℕ → ℝ) :
    ∑ j ∈ range (n+1), f j * lev C j = f 0 + 4 * f 1 + 6 * f 2 + 4 * f 3 + f 4 := by
  rw [← sum_levels]
  simp_rw [coe_cube C Q b hc hC, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have : (univ.filter fun s : Finset (Fin n) => s ⊆ Q) = Q.powerset := by ext s; simp
  rw [this, sum_powerset_apply_card (fun j => f j), hQ]
  simp [sum_range_succ, Nat.choose]

/-- A level comparison for down-closed families gives the comparison of truncated costs. -/
theorem trunc_of_good (t : ℕ) (F C : Finset (Vertex n)) (hf : F.card = 2^(n-4)) (hn : 4 ≤ n)
    (Q : Finset (Fin n)) (b : Q → Bool) (hQ : Q.card = 4)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i)
    (good : ∀ G : Finset (Vertex n), (2:ℝ)^n = 16 * G.card → DownClosed G → Good n t (lev G)) :
    cost (truncCost t) C ≤ cost (truncCost t) F := by
  have hm : ∀ i j, i ≤ j → j ≤ n → truncCost t i ≤ truncCost t j := by
    intro i j hij _
    unfold truncCost
    exact_mod_cast (show min i t ≤ min j t by omega)
  obtain ⟨G, hG, hle, hd⟩ := exists_downClosed (truncCost t) hm F
  refine le_trans ?_ hle
  have hCc : C.card = 2 ^ (n-4) := by rw [cube_card C Q b hc, hQ]
  have hGc : G.card = 2 ^ (n-4) := hG.trans hf
  have hC0 : 0 < C.card := by rw [hCc]; positivity
  have hG0 : 0 < G.card := by rw [hGc]; positivity
  have hp : (2 : ℝ)^n = 16 * G.card := by
    rw [hGc]; push_cast
    conv_lhs => rw [show n = 4 + (n-4) by omega, pow_add]
    norm_num
  have cmp := good G hp hd
  unfold Good at cmp
  have e1 := cost_levels t G hG0
  have e2 := cost_levels t C hC0
  rw [cube_score4 C Q b hc hC0 hQ (fun j => (lam n t j : ℝ))] at e2
  have cc : (C.card : ℝ) = G.card := by rw [hCc, hGc]
  rw [cc] at e2
  have p2 : (0 : ℝ) < 2^n := by positivity
  have := mul_le_mul_of_nonneg_left cmp (sq_nonneg (G.card : ℝ))
  rw [← e1, ← e2] at this
  change -(2:ℝ)^n * cost (truncCost t) G ≤ -(2:ℝ)^n * cost (truncCost t) C at this
  refine le_of_mul_le_mul_left ?_ p2
  linarith

/-- The comparison in dimensions `7 ≤ n < 60` for every `t ≥ 3`, from the alternatives alone. -/
theorem finite_comparison (h7 : 7 ≤ n) (h60 : n < 60)
    (alt : ∀ G : Finset (Vertex n), (2:ℝ)^n = 16 * G.card → DownClosed G → LevelAlt n (lev G))
    (t : ℕ) (ht : 3 ≤ t) (F C : Finset (Vertex n)) (hf : F.card = 2^(n-4))
    (Q : Finset (Fin n)) (b : Q → Bool) (hQ : Q.card = 4)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) :
    cost (truncCost t) C ≤ cost (truncCost t) F := by
  have main (s : ℕ) (h3 : 3 ≤ s) (h4 : s + 4 ≤ n) :
      cost (truncCost s) C ≤ cost (truncCost s) F :=
    trunc_of_good s F C hf (by omega) Q b hQ hc fun G hG hd =>
      finite_good G hG hd h7 h60 s h3 h4 (alt G hG hd)
  by_cases h : t + 4 ≤ n
  · exact main t ht h
  · refine trunc_past_diameter t F C Q b hc (by omega) ?_
    rw [hQ]
    exact main (n-4) (by omega) (by omega)

end FangHuang
