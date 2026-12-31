module

public import AlonThree.Cube
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Density of binary Hamming balls

The central layer occupies a vanishing proportion of the cube. We use
a squared integer estimate, so no asymptotic approximation is needed.
-/

namespace AlonThree

open Finset

theorem cube_central_bound (n : ℕ) :
    (n + 1) * n.centralBinom ^ 2 ≤ (2 ^ (2*n)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have coeff : (n+2) * (2 * (2*n+1))^2 ≤ 16 * (n+1)^2 * (n+1) := by
      rw [show 16 * (n+1)^2 * (n+1) = (n+2) * (2 * (2*n+1))^2 + (12*n+8) by ring]
      omega
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (n+1)^2)
    calc
      _ = (n+2) * ((n+1) * (n+1).centralBinom)^2 := by ring
      _ = (n+2) * (2 * (2*n+1))^2 * n.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ, mul_pow, mul_assoc]
      _ ≤ 16 * (n+1)^2 * (n+1) * n.centralBinom^2 := Nat.mul_le_mul_right _ coeff
      _ ≤ 16 * (n+1)^2 * (2 ^ (2*n)) ^ 2 := by
        rw [mul_assoc (16 * (n+1)^2)]
        exact Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.mul_succ, pow_add]; ring

/-- A word on the kth layer is determined by a k-subset of the coordinates. -/
theorem cube_layer_bound (n k : ℕ) :
    (univ.filter fun y : CubeWord (2*n) => cubeDist (fun _ => false) y = k).card ≤
      n.centralBinom := by
  let support (y : CubeWord (2*n)) := univ.filter fun i => false ≠ y i
  have inj : Function.Injective support := by
    intro x y h
    funext i
    have he : i ∈ support x ↔ i ∈ support y := by rw [h]
    simp only [support, mem_filter, mem_univ, true_and] at he
    cases hx : x i <;> cases hy : y i <;> simp_all
  refine le_trans ?_ (Nat.choose_le_centralBinom k n)
  have eq : ((univ : Finset (Fin (2*n))).powersetCard k).card = (2*n).choose k := by simp
  rw [← eq]
  refine card_le_card_of_injOn support ?_ inj.injOn
  intro y hy
  exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hy).2⟩

/-- Two opposite balls cover the cube apart from at most 2t middle layers. -/
theorem cube_volume_bound (r t : ℕ) :
    2 ^ (2*(r+t)) ≤ 2 * cubeVolume (2*(r+t)) r + (2*t) * (r+t).centralBinom := by
  let m := 2*(r+t)
  let z : CubeWord m := fun _ => false
  let o : CubeWord m := fun _ => true
  let layer := fun i : ℕ => univ.filter fun x : CubeWord m => cubeDist z x = r+i
  have total (x : CubeWord m) : cubeDist z x + cubeDist o x = m := by
    have eq : (univ.filter fun i => o i ≠ x i) = (univ.filter fun i => ¬ z i ≠ x i) := by
      ext i
      cases h : x i <;> simp [z, o, h]
    unfold cubeDist
    rw [eq, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have cover : (univ : Finset (CubeWord m)) ⊆
      (cubeBall r z ∪ cubeBall r o) ∪ (range (2*t)).biUnion layer := by
    intro x _
    by_cases hz : cubeDist z x ≤ r
    · exact mem_union_left _ (mem_union_left _ (mem_cubeBall.mpr hz))
    by_cases ho : cubeDist o x ≤ r
    · exact mem_union_left _ (mem_union_right _ (mem_cubeBall.mpr ho))
    have hx := total x
    unfold m at hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨cubeDist z x - r,
      mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _, by omega⟩⟩)
  have layers := card_biUnion_le_card_mul (range (2*t)) layer (r+t).centralBinom
    (fun i _ => cube_layer_bound (r+t) (r+i))
  rw [card_range] at layers
  have bound := ((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) layers)
  rw [cubeBall_card, cubeBall_card, ← two_mul] at bound
  simpa [CubeWord, m] using bound

/-- A radius with any prescribed constant gap below the midpoint and any
fixed target density strictly below one half. -/
theorem exists_cube_volume_gap (c : ℝ) (hc : c < 1 / 2) (t : ℕ) :
    ∃ r : ℕ, c < (cubeVolume (2*(r+t)) r : ℝ) / 2^(2*(r+t)) := by
  have hd : 0 < 1 - 2*c := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * (t : ℝ)) / (1 - 2*c))
  have hs := (div_lt_iff₀ hd).mp hk
  have hk' : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  let n := k^2 + t
  have central : k * n.centralBinom ≤ 2^(2*n) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (show k^2 ≤ n+1 by unfold n; omega)).trans
      (cube_central_bound n)
  have bound : k * 2^(2*n) ≤ k * (2 * cubeVolume (2*n) (k^2)) + 2*t * 2^(2*n) := by
    refine (Nat.mul_le_mul_left k (cube_volume_bound (k^2) t)).trans ?_
    rw [mul_add, mul_left_comm k (2*t)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ central) _
  have cast : (k : ℝ) * 2^(2*n) ≤ k * (2 * (cubeVolume (2*n) (k^2) : ℝ)) +
      2*(t : ℝ) * 2^(2*n) := by exact_mod_cast bound
  refine ⟨k^2, ?_⟩
  change c < (cubeVolume (2*n) (k^2) : ℝ) / 2^(2*n)
  apply (lt_div_iff₀ (by positivity)).mpr
  apply lt_of_mul_lt_mul_left _ hk'.le
  have h := mul_lt_mul_of_pos_right hs (show 0 < (2 : ℝ)^(2*n) by positivity)
  linarith only [h, cast]

/-- Simultaneously ensure the strict density needed for fiber rigidity,
the requested density, and the column-balancing gap for 35 deletions. -/
theorem exists_cube_volume (c : ℝ) (hc : c < 1 / 2) :
    ∃ m r : ℕ, 2*r + 2^35 < m ∧ 2^m < cubeVolume m r * 3 ∧
      c < (cubeVolume m r : ℝ) / 2^m := by
  have hmax : max c (1 / 3) < 1 / 2 := max_lt hc (by norm_num)
  obtain ⟨r, hr⟩ := exists_cube_volume_gap _ hmax (2^36)
  let m := 2*(r + 2^36)
  refine ⟨m, r, by unfold m; omega, ?_, (le_max_left _ _).trans_lt hr⟩
  have h : (1 : ℝ) / 3 < (cubeVolume m r : ℝ) / 2^m := (le_max_right _ _).trans_lt hr
  have h' : (2 : ℝ)^m < (cubeVolume m r : ℝ) * 3 := by
    simpa only [one_mul] using (div_lt_div_iff₀ (by norm_num) (by positivity)).mp h
  exact_mod_cast h'

end AlonThree
