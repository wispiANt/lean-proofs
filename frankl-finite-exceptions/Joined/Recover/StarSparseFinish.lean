module

public import Joined.Recover.StarDenseFinish
public import Joined.Recover.StarSparseTracking

@[expose] public section

open Finset LastStretch

namespace Window.Recover

set_option maxHeartbeats 1200000 in
/-- The zero-mark case with positive bad-label count. The reserved-point
link is the third tracked statistic, and the shift controls every movable
point by that link throughout the deletion process. -/
theorem star_sparse_finish (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D) (ht : 1 ≤ a.t)
    (hn : a.n ≤ a.r*a.d) (hd : 2 ≤ a.d)
    (P b s : ℕ) (hP : P+a.t+b=a.n) (hPpos : 0 < P)
    (hb : b+3 ≤ a.r) (hbt : b+2 < a.t) (hs : 100 ≤ s)
    (U : Finset ℕ) (hU : U ⊆ (range P).erase (P-1))
    (y₂ : ℕ) (hy₂ : y₂ < P) (hy₂lt : ∀ x ∈ U, y₂ < x)
    (hlarge : s*a.d + (b+1)*(a.d-1) ≤ U.card)
    (hgap : 2 * (((range P).erase (P-1)).card - U.card) * (a.d-1) ≤ s*a.d)
    (γ η Δ e : ℝ) (hγ : 0 < γ) (hη : 0 < η) (hΔ : Δ ≤ 1)
    (hsteps : (b+1 : ℕ)*e ≤ γ)
    (he : 256 * Real.sqrt (Real.sqrt Δ)/s + 256/(s : ℝ)^2 ≤ e)
    (hcost : 3*(2/((s : ℝ)-1)^2/η^2) < γ/2)
    (hmean : 2*γ ≤ avg U (a.d-1) (passRow (fun A => starMirror a.n (insert (P+b) A) ∈ D)))
    (hlink : 2*(avg U (a.d-1-1) (fun A =>
      passRow (fun X => starMirror a.n (insert (P+b) X) ∈ D) (insert y₂ A)) + (b+1 : ℕ)*η) ≤ Δ)
    (μ₀ μ₁ : ℝ)
    (h₀ : avg ((range P).erase (P-1)) a.d
      (fun X => missingRow D (starMirror a.n X)) ≤ μ₀)
    (h₁ : avg ((range P).erase (P-1)) (a.d-1)
      (fun X => missingRow D (starMirror a.n (insert (P-1) X))) ≤ μ₁)
    (hm : μ₀+(b+1 : ℕ)*η+1/(s : ℝ) ≤ 0.05)
    (hL : 6*(μ₀+(b+1 : ℕ)*η+1/(s : ℝ)) ≤ 1-(μ₁+(b+1 : ℕ)*η)) : False := by
  classical
  let V := (range P).erase (P-1)
  let k := a.d-1
  let C := fun A => starMirror a.n (insert (P+b) A) ∈ D
  let sizes : Fin 3 → ℕ := ![a.d,k,k-1]
  let W : Fin 3 → Finset ℕ := ![V,V,U]
  let F : Fin 3 → Finset ℕ → ℝ := ![
    (fun X => missingRow D (starMirror a.n X)),
    (fun X => missingRow D (starMirror a.n (insert (P-1) X))),
    (fun X => passRow C (insert y₂ X))]
  have hsz (j : Fin 3) : sizes j ≤ a.d := by fin_cases j <;> simp [sizes,k]; omega
  have hWU (j : Fin 3) : U ⊆ W j := by
    fin_cases j
    · exact hU
    · exact hU
    · exact Subset.rfl
  have hWV (j : Fin 3) : W j ⊆ V := by
    fin_cases j
    · exact Subset.rfl
    · exact Subset.rfl
    · exact hU
  have hF0 (j : Fin 3) (X : Finset ℕ) : 0 ≤ F j X := by
    fin_cases j <;> simp [F,missingRow,passRow] <;> split_ifs <;> norm_num
  have hF1 (j : Fin 3) (X : Finset ℕ) : F j X ≤ 1 := by
    fin_cases j <;> simp [F,missingRow,passRow] <;> split_ifs <;> norm_num
  have hlinks : ∀ R ⊆ U, s*a.d ≤ (U \ R).card → (∀ j, |avg (W j \ R) (sizes j) (F j) - avg (W j) (sizes j) (F j)| ≤ (b+1 : ℕ)*η) →
      ∀ x ∈ U \ R, avg ((U \ R).erase x) (k-1) (fun A => passRow C (insert x A)) ≤ Δ := by
    intro R _ hsize htrack x hx
    let U' := U \ R
    have hyU : y₂ ∉ U' := fun h => (lt_irrefl y₂) (hy₂lt _ (sdiff_subset h))
    have hshift : ∀ A ⊆ U'.erase x, C (insert x A) → C (insert y₂ A) := by
      intro A hA hC
      have hAP : A ⊆ range P :=
        ((hA.trans (erase_subset _ _)).trans sdiff_subset).trans (hU.trans (erase_subset _ _))
      have hxP := mem_range.mp ((hU.trans (erase_subset _ _)) (sdiff_subset hx))
      have hxy := hy₂lt x (sdiff_subset hx)
      have hS : insert (P+b) (insert x A) ⊆ range a.n :=
        insert_subset (mem_range.mpr (by omega))
          (insert_subset (mem_range.mpr (by omega)) (hAP.trans (range_mono (by omega))))
      have hyA : y₂ ∉ A := fun h => hyU ((hA.trans (erase_subset _ _)) h)
      have hxA : x ∉ A := fun h => notMem_erase _ _ (hA h)
      have h := starMirror_left hShift hS hC (mem_insert_of_mem (mem_insert_self _ _)) hxy
        (by simp [hyA,show y₂ ≠ x by omega,show y₂ ≠ P+b by omega])
      rw [erase_insert_of_ne (show P+b ≠ x by omega),erase_insert hxA,insert_comm] at h
      exact h
    have hdU : 2*a.d ≤ U'.card :=
      (Nat.mul_le_mul_right a.d (by omega : 2 ≤ s)).trans hsize
    have hh := star_reserved_link hx hyU (by dsimp [k]; omega : k ≤ U'.card)
      (by dsimp [k]; omega : 2*(k-1) ≤ U'.card) C hshift
    have htrack₂ := (le_abs_self _).trans (htrack 2)
    change avg U' (k-1) (F 2) - avg U (k-1) (F 2) ≤ _ at htrack₂
    have h₂ : 2*avg U' (k-1) (F 2) ≤ Δ := by
      change 2*(avg U (k-1) (F 2)+(b+1 : ℕ)*η) ≤ Δ at hlink
      linarith only [htrack₂,hlink]
    exact hh.trans h₂
  obtain ⟨B,hB,hdis,hμ⟩ := star_sparse_tracking (k := k) (N := b+1) hU hs
    (by dsimp [k]; omega) (by dsimp [k]; omega) hlarge hgap C W hWU hWV sizes hsz F hF0 hF1
    γ η Δ e hγ hη hΔ hmean hsteps he (by norm_num; exact hcost) hlinks
  have hpop := star_leftover_size (hU.trans (erase_subset _ _)) hlarge
    (fun i => ⟨(hB i).1,(hB i).2.1⟩) hdis
  have hsR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hpopD : a.d ≤ (range P \ univ.biUnion B).card :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < s)).trans hpop
  have hq : (a.d : ℝ)/(range P \ univ.biUnion B).card ≤ 1/(s : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < (range P \ univ.biUnion B).card)) hsR]
    have h := Nat.cast_le (α := ℝ).mpr hpop
    push_cast at h
    simpa [mul_comm] using h
  have hμ₀ := (le_abs_self _).trans (hμ 0)
  have hμ₁ := (le_abs_self _).trans (hμ 1)
  change avg (V \ univ.biUnion B) a.d (F 0) - avg V a.d (F 0) ≤ _ at hμ₀
  change avg (V \ univ.biUnion B) k (F 1) - avg V k (F 1) ≤ _ at hμ₁
  refine star_lift_choices a D hShift hAdm ht hn P b 0 hP hPpos hb hbt (by omega) (by omega)
    B (fun i => ⟨(hB i).1.trans hU,by simpa [k] using (hB i).2.1⟩)
    (fun i => ⟨∅,empty_subset _,by simpa [C] using (hB i).2.2⟩) hdis hpopD
    (1/(s : ℝ)) (μ₀+(b+1 : ℕ)*η) (μ₁+(b+1 : ℕ)*η) hq ?_ ?_ hm hL
  · change avg (V \ univ.biUnion B) a.d (F 0) ≤ _
    change avg V a.d (F 0) ≤ μ₀ at h₀
    linarith only [hμ₀,h₀]
  · change avg (V \ univ.biUnion B) k (F 1) ≤ _
    change avg V k (F 1) ≤ μ₁ at h₁
    linarith only [hμ₁,h₁]

end Window.Recover
