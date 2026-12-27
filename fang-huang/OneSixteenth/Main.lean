module
public import OneSixteenth.NearGood
public import OneSixteenth.Finite
public import OneSixteenth.NearAlt
public import OneSixteenth.Integrals
public import OneSixteenth.SplitAlt
public import OneSixteenth.Uniform.Family
public import OneSixteenth.Uniform.Pad

@[expose] public section


/-! # Fang–Huang Question 3.2 at density one sixteenth, and all four densities

Assembly, mirroring `atCodimension_three` (`OneEighth/Main.lean`). Dimensions
`n ≤ 6` by `smallFaces`, `t = 1` by counting, `t = 2` by `cap_two` (OneEighth). For `t ≥ 3`:
`7 ≤ n < 60` by `finite_comparison` (Finite.lean), `n ≥ 60` by `trunc_of_good` with
`uniform_family` (Uniform/, from Koegler's sign theorem via `pad_sign`) off the local
region and `near_good` (NearGood.lean) on it. See the accompanying proof outline. -/
namespace FangHuang
open Finset
variable {n : ℕ}

/-- The far alternative off the local region, from the largest bias. -/
theorem farAlt_offLocal (hn : 1 ≤ n) (G : Finset (Vertex n)) (hG : (2:ℝ)^n = 16 * G.card)
    (hd : DownClosed G) (hoff : OffLocal G) : FarAlt n (lev G) := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j : Fin n => coe G {j}) hne
  have hmax : ∀ j, coe G {j} ≤ coe G {i} := fun j => hi j (mem_univ _)
  by_cases hb : 37/100 ≤ coe G {i}
  · exact farAlt_split G hG hd hoff i hmax hb
  · push Not at hb
    exact farAlt_small_final G hG hd hoff fun j => (hmax j).trans hb.le

/-- Every alternative of `LevelAlt`, for every down-closed family. -/
theorem levelAlt_all (hn : 1 ≤ n) (G : Finset (Vertex n)) (hG : (2:ℝ)^n = 16 * G.card)
    (hd : DownClosed G) : LevelAlt n (lev G) := by
  by_cases hoff : OffLocal G
  · exact .far (farAlt_offLocal hn G hG hd hoff)
  · unfold OffLocal at hoff
    push Not at hoff
    obtain ⟨Q, c, hQ, hC⟩ := hoff
    exact levelAlt_near' G hG Q c hQ hC

/-- The level comparison for `n ≥ 60`. -/
theorem good_large (hn : 60 ≤ n) (t : ℕ) (ht : 3 ≤ t) (htn : t + 4 ≤ n)
    (G : Finset (Vertex n)) (hG : (2:ℝ)^n = 16 * G.card) (hd : DownClosed G) : Good n t (lev G) := by
  by_cases hoff : OffLocal G
  · exact uniform_family G hG hd hn t ht htn (farAlt_offLocal (by omega) G hG hd hoff)
      (pad_sign G hG hd)
  · unfold OffLocal at hoff
    push Not at hoff
    obtain ⟨Q, c, hQ, hC⟩ := hoff
    exact near_good n t hn ht htn (lev G) (base_of_downClosed G hG hd) _ _ _ _ _
      ((near_fields G hG Q c hQ hC).near (v12_near G hG Q c hQ hC))

/-- Truncated costs, `t ≥ 3`, `n ≥ 7`. -/
theorem trunc_comparison4 (hn : 7 ≤ n) (t : ℕ) (ht : 3 ≤ t) (F C : Finset (Vertex n))
    (hf : F.card = 2^(n-4)) (Q : Finset (Fin n)) (b : Q → Bool) (hQ : Q.card = 4)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i) :
    cost (truncCost t) C ≤ cost (truncCost t) F := by
  by_cases h60 : n < 60
  · exact finite_comparison hn h60 (fun G hG hd => levelAlt_all (by omega) G hG hd)
      t ht F C hf Q b hQ hc
  have main (s : ℕ) (h3 : 3 ≤ s) (h4 : s + 4 ≤ n) :
      cost (truncCost s) C ≤ cost (truncCost s) F :=
    trunc_of_good s F C hf (by omega) Q b hQ hc fun G hG hd =>
      good_large (by omega) s h3 h4 G hG hd
  by_cases h : t + 4 ≤ n
  · exact main t ht h
  · refine trunc_past_diameter t F C Q b hc (by omega) ?_
    rw [hQ]
    exact main (n-4) (by omega) (by omega)

/-- **Fang–Huang Question 3.2 at density one sixteenth**, in every dimension. -/
theorem atCodimension_four : AtCodimension 4 := by
  intro n hn a _ hm hc F C hf Q b hq he
  by_cases hs : n ≤ 6
  · exact smallFaces 4 (by omega) hn (by omega) a hm F C hf Q b hq he
  have eq : F.card = C.card := by rw [cube_card C Q b he, hq, hf]
  apply cost_le_of_trunc a hm hc F C eq
  intro t ht hu
  by_cases h3 : 3 ≤ t
  · exact trunc_comparison4 (by omega) t h3 F C hf Q b hq he
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · have cap (F : Finset (Vertex n)) : cost (truncCost 1) F = F.card * ((F.card : ℝ) - 1) := by
      have h (x y : Vertex n) : truncCost 1 (hammingDist x y) =
          1 - (if x = y then (1 : ℝ) else 0) := by
        by_cases hi : x = y
        · simp [hi, truncCost]
        have hn : 1 ≤ hammingDist x y := Nat.one_le_iff_ne_zero.mpr (mt hammingDist_eq_zero.mp hi)
        simp [hi, truncCost, min_eq_right hn]
      unfold cost
      conv_rhs => rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      simp [h, sum_sub_distrib, hx]
    rw [cap, cap, eq]
  · exact cap_two F C Q b he (by rw [hq, hf])
end FangHuang
