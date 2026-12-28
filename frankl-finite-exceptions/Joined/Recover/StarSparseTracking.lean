module

public import Mathlib.Data.Fin.Tuple.Basic
public import Joined.Recover.StarSparseLink

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- A link through a movable point is bounded by the link through the reserved
point, with a factor two for excluding the old point. -/
theorem star_reserved_link {U : Finset ℕ} {k x y : ℕ}
    (hx : x ∈ U) (_hy : y ∉ U) (_hk : k ≤ U.card)
    (hs : 2 * (k-1) ≤ U.card) (G : Finset ℕ → Prop)
    (hshift : ∀ A ⊆ U.erase x, G (insert x A) → G (insert y A)) :
    avg (U.erase x) (k-1) (fun A => passRow G (insert x A)) ≤
      2 * avg U (k-1) (fun A => passRow G (insert y A)) := by
  classical
  have hsub := erase_subset x U
  have hk' : k-1 ≤ (U.erase x).card := by rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x,hx⟩; omega
  have hu : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have hprob : (((U.card - (U.erase x).card : ℕ) : ℝ) * (k-1 : ℕ) / U.card) ≤ 1/2 := by
    have hs' : (2 : ℝ) * (k-1 : ℕ) ≤ U.card := by exact_mod_cast hs
    have he : U.card - (U.erase x).card = 1 := by rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x,hx⟩; omega
    rw [he, Nat.cast_one, one_mul, div_le_iff₀ hu]
    linarith
  refine (avg_mono (g := fun A => passRow G (insert y A)) (fun A hA _ => ?_)).trans
    (star_conditioning hsub hk' hprob (fun A => by
      by_cases hh : G (insert y A) <;> simp [passRow, hh]))
  by_cases hh : G (insert x A)
  · simp [passRow, hh, hshift A hA hh]
  · by_cases hj : G (insert y A) <;> simp [passRow, hh, hj]

/-- Sparse branch of (8.3). The candidate density has a one-sided budget
from §2.6; the other statistics have two-sided budgets. -/
theorem star_sparse_tracking {V U : Finset ℕ} {k d r N m : ℕ}
    (_hU : U ⊆ V) (hr : 100 ≤ r) (hk : 0 < k) (hkd : k ≤ d)
    (hlarge : r*d + N*k ≤ U.card)
    (hgap : 2 * (V.card - U.card) * k ≤ r*d)
    (G : Finset ℕ → Prop)
    (W : Fin m → Finset ℕ) (hUW : ∀ j, U ⊆ W j) (hWV : ∀ j, W j ⊆ V)
    (a : Fin m → ℕ) (ha : ∀ j, a j ≤ d)
    (F : Fin m → Finset ℕ → ℝ)
    (hF0 : ∀ j A, 0 ≤ F j A) (hF1 : ∀ j A, F j A ≤ 1)
    (γ η Δ e : ℝ) (hγ : 0 < γ) (hη : 0 < η) (hΔ : Δ ≤ 1)
    (hmean : 2*γ ≤ avg U k (passRow G))
    (hsteps : (N : ℝ)*e ≤ γ)
    (he : 256 * Real.sqrt (Real.sqrt Δ) / r + 256 / (r : ℝ)^2 ≤ e)
    (hcost : (m : ℝ) * (2 / ((r : ℝ) - 1)^2 / η^2) < γ / 2)
    (hlinks : ∀ R ⊆ U, r*d ≤ (U \ R).card → (∀ j, |avg (W j \ R) (a j) (F j) - avg (W j) (a j) (F j)| ≤ N * η) →
      ∀ x ∈ U \ R, avg ((U \ R).erase x) (k-1) (fun A => passRow G (insert x A)) ≤ Δ) :
    ∃ A : Fin N → Finset ℕ,
      (∀ i, A i ⊆ U ∧ (A i).card = k ∧ G (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ j, |avg (W j \ univ.biUnion A) (a j) (F j) - avg (W j) (a j) (F j)| ≤ N * η := by
  classical
  let T : Fin (m+1) → Finset ℕ → ℝ :=
    Fin.cons (fun R => avg (U \ R) k (passRow G)) (fun j R => avg (W j \ R) (a j) (F j))
  let δ : Fin (m+1) → ℝ → ℝ → ℝ := Fin.cons (fun x y => y-x) (fun _ x y => |x-y|)
  let E : Fin (m+1) → ℝ := Fin.cons e (fun _ => η)
  have hd := hk.trans_le hkd
  have hr0 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (100 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have he0 : 0 ≤ e := (by positivity : 0 ≤ 256 * Real.sqrt (Real.sqrt Δ) / (r : ℝ) +
    256 / (r : ℝ)^2).trans he
  have hzero : ∀ j x, δ j x x = 0 := by
    intro j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp [δ]
  have htri : ∀ j x y z, δ j x z ≤ δ j x y + δ j y z := by
    intro j
    refine Fin.cases ?_ (fun _ => ?_) j
    · intro x y z
      change z-x ≤ y-x + (z-y)
      linarith
    · exact abs_sub_le
  have hnext : ∀ i < N, ∀ R ⊆ U, R.card = i*k →
      (∀ j, δ j (T j R) (T j ∅) ≤ i * E j) →
      ∃ B ⊆ U \ R, B.card = k ∧ G B ∧ ∀ j, δ j (T j (B ∪ R)) (T j R) ≤ E j := by
    intro i hi R hRU hR htrack
    let U' := U \ R
    have hsize : r*d ≤ U'.card := by
      dsimp [U']
      rw [card_sdiff_of_subset hRU, hR]
      have := Nat.mul_le_mul_right k hi.le
      omega
    have hdU : d ≤ U'.card :=
      (Nat.le_mul_of_pos_left d (by omega : 0 < r)).trans hsize
    have hkU := hkd.trans hdU
    let γ' := avg U' k (passRow G)
    have hbase := htrack 0
    change avg (U \ ∅) k (passRow G) - γ' ≤ i * e at hbase
    rw [sdiff_empty] at hbase
    have hiγ : (i : ℝ)*e ≤ γ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi.le) he0).trans hsteps
    have hγ' : γ ≤ γ' := by linarith
    have hlink : ∀ x ∈ U', avg (U'.erase x) (k-1) (fun A => passRow G (insert x A)) ≤ Δ := by
      apply hlinks R hRU hsize
      intro j
      have hh := htrack j.succ
      change |avg (W j \ R) (a j) (F j) - avg (W j \ ∅) (a j) (F j)| ≤ i * η at hh
      rw [sdiff_empty] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi.le) hη.le)
    have hsize' : (r : ℝ)*k/4 ≤ U'.card := by
      have hh : r * k ≤ U'.card := (Nat.mul_le_mul_left r hkd).trans hsize
      have hh' : (r : ℝ)*k ≤ U'.card := by exact_mod_cast hh
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg k)]
    let Bad (B : Finset ℕ) : Prop := avg (U' \ B) k (passRow G) < γ' - e
    have hbad : avg U' k (passRow Bad) ≤ γ'/8 := by
      refine (avg_mono (g := passRow (fun B => avg (U' \ B) k (passRow G) <
        γ' - 256 * Real.sqrt (Real.sqrt Δ) / r - 256 / (r : ℝ)^2)) ?_).trans
        (star_low_link_drop hr hsize' hk hkU G hΔ hlink)
      intro B _ _
      by_cases hB : Bad B
      · have hB' : avg (U' \ B) k (passRow G) <
            γ' - 256 * Real.sqrt (Real.sqrt Δ) / r - 256 / (r : ℝ)^2 := by
          change _ < γ' - e at hB
          linarith
        simp [passRow, hB, hB']
      · rw [passRow, ite_eq_right hB]
        unfold passRow
        split_ifs <;> norm_num
    let Good (B : Finset ℕ) : Prop := G B ∧ ¬Bad B
    have hGood : avg U' k (ms (fun _ : Unit => Good) ()) ≤ 1 - γ' + γ'/8 := by
      have h := avg_mono (V := U') (a := k)
        (f := ms (fun _ : Unit => Good) ())
        (g := fun X => ms (fun _ : Unit => G) () X + passRow Bad X) (by
          intro X _ _
          by_cases hX : G X <;> by_cases hB : Bad X <;>
            simp [Good, hX, hB, ms, passRow])
      rw [avg_add] at h
      have heq := avg_passRow_compl hkU G
      change γ' = _ at heq
      linarith
    have hvar (j : Fin m) :
        avg U' k (fun B => (avg (W j \ (B ∪ R)) (a j) (F j) -
          avg (W j \ R) (a j) (F j))^2) ≤ 2 / ((r : ℝ)-1)^2 := by
      let W' := W j \ R
      have hsub : U' ⊆ W' := sdiff_subset_sdiff_left R (hUW j)
      have hWsize := hsize.trans (card_le_card hsub)
      have hWr : R ⊆ W j := hRU.trans (hUW j)
      have hg : (W'.card - U'.card) ≤ V.card - U.card := by
        dsimp [W', U']
        rw [card_sdiff_of_subset hWr, card_sdiff_of_subset hRU]
        have h₁ := card_le_card hWr
        have h₂ := card_le_card hRU
        have h₃ := card_le_card (hWV j)
        omega
      have hWpos : (0 : ℝ) < W'.card := by
        exact_mod_cast (hk.trans_le (hkU.trans (card_le_card hsub)))
      have hrate :
          (((W'.card - U'.card : ℕ) : ℝ) * k / W'.card) ≤ 1/2 := by
        rw [div_le_iff₀ hWpos]
        have hh : 2 * (W'.card - U'.card) * k ≤ W'.card :=
          (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hg)).trans (hgap.trans hWsize)
        have hh' : (2 : ℝ) * (W'.card - U'.card : ℕ) * k ≤ W'.card := by exact_mod_cast hh
        linarith
      have hremove (B : Finset ℕ) : W j \ (B ∪ R) = W' \ B := by
        ext x
        simp [W', and_assoc, and_comm, and_left_comm]
      simp_rw [hremove]
      refine (star_conditioning hsub hkU hrate (fun _ => sq_nonneg _)).trans ?_
      have hdev := star_removal_variance (V := W') (by omega : 2 ≤ r) hd hWsize
        (ha j) hkd (hF0 j) (hF1 j)
      have hav := avg_le (V := W') (a := a j)
        ((ha j).trans (hdU.trans (card_le_card hsub))) (fun A _ _ => hF1 j A)
      have hbnd := hdev.trans hav
      calc
        _ ≤ 2 * (1 / ((r : ℝ)-1)^2) := mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (pow_pos hr0 2)).mpr (by simpa only [mul_comm] using hbnd)) (by norm_num)
        _ = _ := by ring
    obtain ⟨B, hB, hBk, hBG, hstats⟩ := star_select_tracked hkU Good
      (fun j B => avg (W j \ (B ∪ R)) (a j) (F j) - avg (W j \ R) (a j) (F j))
      (fun _ => η) (fun _ => hη) (fun _ => 2 / ((r : ℝ)-1)^2) hvar (by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith)
    refine ⟨B,hB,hBk,hBG.1,fun j => ?_⟩
    refine Fin.cases ?_ (fun j => hstats j) j
    have hnb := not_lt.mp hBG.2
    change γ' - avg (U \ (B ∪ R)) k (passRow G) ≤ e
    have heq : U' \ B = U \ (B ∪ R) := by
      ext x
      simp [U', and_assoc, and_comm]
    rw [heq] at hnb
    linarith
  obtain ⟨A, hA, hpair, hstat⟩ := star_iterate_discrepancy G T δ hzero htri E hnext
  exact ⟨A, hA, hpair, fun j => by simpa [T, δ, E] using hstat j.succ⟩

end Window.Recover
