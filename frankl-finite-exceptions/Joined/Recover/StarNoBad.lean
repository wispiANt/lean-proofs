module

public import Joined.Recover.StarResidualSplit
public import Joined.Recover.StarSingleChoice

@[expose] public section

open Finset LastStretch

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- The finite contradiction in the zero-bad-label case of Theorem 8.1.
The variance budget uses the original two means and their separate thresholds. -/
theorem star_no_bad_contradiction (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (ht : 2 < a.t) (hr : 3 ≤ a.r) (hd : 2 ≤ a.d) (hn : a.n ≤ a.r*a.d)
    (P s : ℕ) (hP : P+a.t=a.n) (hs : 2 ≤ s) (hsize : s*a.d ≤ P-1)
    (e₀ e₁ : ℝ) (he₀ : 0 < e₀) (he₁ : 0 < e₁) :
    let y := P-1
    let V := (range P).erase y
    let G := fun X => starMirror a.n X ∈ D
    let γ := avg (range P) (a.d-1) (fun X => passRow G (insert P X))
    let μ₀ := avg V a.d (fun X => missingRow D (starMirror a.n X))
    let μ₁ := avg V (a.d-1) (fun X => missingRow D (starMirror a.n (insert y X)))
    let q := (a.d : ℝ)/(P-(a.d-1) : ℕ)
    μ₀/((s : ℝ)-1)^2/e₀^2 + μ₁/((s : ℝ)-1)^2/e₁^2 < γ →
    μ₀+e₀+q ≤ 0.05 → 6*(μ₀+e₀+q) ≤ 1-(μ₁+e₁) → False := by
  classical
  dsimp only
  intro hbudget hsmall hlink
  let y := P-1
  let V := (range P).erase y
  let G (X : Finset ℕ) := starMirror a.n X ∈ D
  let C (X : Finset ℕ) := G (insert P X)
  let γ := avg (range P) (a.d-1) (passRow C)
  have hPpos : 0 < P := by
    have := Nat.mul_le_mul_right a.d hs
    omega
  have hy : y ∈ range P := mem_range.mpr (by dsimp [y]; omega)
  have hv : V.card = P-1 := by rw [card_erase_of_mem hy,card_range]
  have hsize' : s*a.d ≤ V.card := by rwa [hv]
  have hsd : 2*a.d ≤ V.card := (Nat.mul_le_mul_right a.d hs).trans hsize'
  have hinc : Inc (range P) (ms (fun _ : Unit => C) ()) := by
    apply star_missing_inc
    intro A hA hC x hx v hv' hvx hvA
    have hxP := mem_range.mp (hA hx)
    have hvP := mem_range.mp hv'
    have hPn : P < a.n := by omega
    have hsub : insert P A ⊆ range a.n :=
      insert_subset (mem_range.mpr hPn) (hA.trans (range_mono hPn.le))
    have h := starMirror_left hShift hsub hC (mem_insert_of_mem hx) hvx
      (fun h => (mem_insert.mp h).elim (by omega) hvA)
    rw [erase_insert_of_ne hxP.ne.symm,insert_comm] at h
    exact h
  have hmax : ∀ x ∈ V, x < y := fun x hx => by
    have hxP := mem_range.mp (mem_of_mem_erase hx)
    have hxy := (mem_erase.mp hx).1
    dsimp [y] at *
    omega
  have hd₁ : a.d-2+1=a.d-1 := by omega
  have hced : a.d-1 ≤ V.card := by omega
  have hcut := (star_reserved_split hy hmax (show a.d-2+1 ≤ V.card by omega) hinc).1
  rw [hd₁] at hcut
  have hγ : γ ≤ avg V (a.d-1) (passRow C) := by
    unfold γ
    rw [avg_passRow_compl (hced.trans (card_le_card (erase_subset _ _))),avg_passRow_compl hced]
    linarith
  let k : Fin 2 → ℕ := ![a.d,a.d-1]
  let e : Fin 2 → ℝ := ![e₀,e₁]
  let F : Fin 2 → Finset ℕ → ℝ := ![
    (fun X => missingRow D (starMirror a.n X)),
    (fun X => missingRow D (starMirror a.n (insert y X)))]
  have hk (j : Fin 2) : k j ≤ a.d := by
    fin_cases j <;> simp [k]
  have h0 (j : Fin 2) (A : Finset ℕ) : 0 ≤ F j A := by
    fin_cases j <;> simp [F,missingRow] <;> split_ifs <;> norm_num
  have h1 (j : Fin 2) (A : Finset ℕ) : F j A ≤ 1 := by
    fin_cases j <;> simp [F,missingRow] <;> split_ifs <;> norm_num
  have he (j : Fin 2) : 0 < e j := by
    fin_cases j
    · exact he₀
    · exact he₁
  have hcost : ∑ j, avg V (k j) (F j) / ((s : ℝ)-1)^2 / (e j)^2 < γ := by
    rw [Fin.sum_univ_two]
    exact hbudget
  obtain ⟨B,hBV,hB,hC,htrack⟩ := star_single_choice hs (by omega) hsize'
    (Nat.sub_le a.d 1) C k hk F h0 h1 e he γ hγ hcost
  let X : Fin 1 → Finset ℕ := fun _ => insert P B
  let R : Fin 1 → Finset ℕ := fun _ => B
  have hR : univ.biUnion R = B := by ext x; simp [R]
  have hcard : (range P \ univ.biUnion R).card = P-(a.d-1) := by
    rw [hR,card_sdiff_of_subset (hBV.trans (erase_subset _ _)),card_range,hB]
  have hval (i : Fin 1) : i.val = 0 := by have := i.isLt; omega
  have htr₀ := (le_abs_self _).trans (htrack 0)
  have htr₁ := (le_abs_self _).trans (htrack 1)
  change avg (V \ B) a.d (F 0) - avg V a.d (F 0) ≤ e₀ at htr₀
  change avg (V \ B) (a.d-1) (F 1) - avg V (a.d-1) (F 1) ≤ e₁ at htr₁
  refine star_tracking_finishes a D hShift hAdm (by omega) hn P 0 0 (by omega) hPpos
    (by omega) (by omega) (by omega) (by omega) X R (fun _ => hC)
    (fun i => by rw [hval]; simp [X])
    (fun _ => ⟨hBV,subset_insert _ _,by simpa [R] using hB⟩)
    (fun i j h => False.elim (h (Fin.ext ((hval i).trans (hval j).symm))))
    (by rw [hcard]; omega)
    ((a.d : ℝ)/(P-(a.d-1) : ℕ)) (avg V a.d (F 0)+e₀) (avg V (a.d-1) (F 1)+e₁)
    (by rw [hcard]) ?_ ?_ hsmall hlink
  · rw [hR]
    change avg (V \ B) a.d (F 0) ≤ _
    linarith only [htr₀]
  · rw [hR]
    change avg (V \ B) (a.d-1) (F 1) ≤ _
    linarith only [htr₁]

end Window.Recover
