module

public import Joined.Recover.StarDenseTracking
public import Joined.Recover.StarLiftChoice
public import Joined.Recover.StarSparseLink

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- A lower bound on the population after a disjoint removal, with the
corresponding upper bound on the probability of the reserved label. -/
theorem star_leftover_size {V U : Finset ℕ} {N k d s : ℕ} {A : Fin N → Finset ℕ}
    (hUV : U ⊆ V) (hU : s*d + N*k ≤ U.card)
    (hA : ∀ i, A i ⊆ U ∧ (A i).card = k)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) :
    s*d ≤ (V \ univ.biUnion A).card := by
  classical
  have hR : univ.biUnion A ⊆ U := biUnion_subset.mpr (fun i _ => (hA i).1)
  have hRc : (univ.biUnion A).card = N*k := by
    rw [card_biUnion (fun i _ j _ h => hdis h),sum_congr rfl (fun i _ => (hA i).2)]
    simp
  rw [card_sdiff_of_subset (hR.trans hUV),hRc]
  have := card_le_card hUV
  omega

set_option maxHeartbeats 1000000 in
/-- The one-mark case, given the projected density and the finite size and
error budgets. The argument tracks both missing fractions during selection. -/
theorem star_dense_finish (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D) (ht : 1 ≤ a.t)
    (hn : a.n ≤ a.r*a.d) (hd : 2 ≤ a.d)
    (P b s : ℕ) (hP : P+a.t+b=a.n) (hPpos : 0 < P)
    (hb : b+3 ≤ a.r) (hbt : b+2 < a.t) (hs : 2 ≤ s)
    (U H : Finset ℕ) (hU : U ⊆ (range P).erase (P-1)) (hH : H ⊆ range P)
    (hlarge : s*a.d + (b+1)*(a.d-1-1) ≤ U.card)
    (hgap : 2 * (((range P).erase (P-1)).card - U.card) * (a.d-1-1) ≤ s*a.d)
    (γ η : ℝ) (hη : 0 < η) (hsteps : (b+1 : ℕ)*η ≤ γ)
    (hcost : 3*(2/((s : ℝ)-1)^2/η^2) < γ)
    (hmean : 2*γ ≤ avg U (a.d-1-1) (passRow (fun A =>
      ∃ J ∈ H.powersetCard 1, starMirror a.n (insert (P+b) (A ∪ J)) ∈ D)))
    (μ₀ μ₁ : ℝ)
    (h₀ : avg ((range P).erase (P-1)) a.d
      (fun X => missingRow D (starMirror a.n X)) ≤ μ₀)
    (h₁ : avg ((range P).erase (P-1)) (a.d-1)
      (fun X => missingRow D (starMirror a.n (insert (P-1) X))) ≤ μ₁)
    (hm : μ₀+(b+1 : ℕ)*η+1/(s : ℝ) ≤ 0.05)
    (hL : 6*(μ₀+(b+1 : ℕ)*η+1/(s : ℝ)) ≤ 1-(μ₁+(b+1 : ℕ)*η)) : False := by
  classical
  let V := (range P).erase (P-1)
  let k := a.d-1-1
  let C := fun A => ∃ J ∈ H.powersetCard 1, starMirror a.n (insert (P+b) (A ∪ J)) ∈ D
  let sizes : Fin 2 → ℕ := ![a.d,a.d-1]
  let F : Fin 2 → Finset ℕ → ℝ := ![
    (fun X => missingRow D (starMirror a.n X)),
    (fun X => missingRow D (starMirror a.n (insert (P-1) X)))]
  have hsz (j : Fin 2) : sizes j ≤ a.d := by fin_cases j <;> simp [sizes]
  have hF0 (j : Fin 2) (X : Finset ℕ) : 0 ≤ F j X := by
    fin_cases j <;> simp [F,missingRow] <;> split_ifs <;> norm_num
  have hF1 (j : Fin 2) (X : Finset ℕ) : F j X ≤ 1 := by
    fin_cases j <;> simp [F,missingRow] <;> split_ifs <;> norm_num
  have hkU : a.d-1-1 ≤ U.card := by
    have := Nat.mul_le_mul_right (a.d-1-1) (show 1 ≤ b+1 by omega)
    omega
  rw [avg_passRow_compl hkU] at hmean
  obtain ⟨B,hB,hdis,hμ⟩ := star_dense_tracking (m := 2) (N := b+1) hU hs
    (by omega : 0 < a.d) (by omega : k ≤ a.d) hlarge hgap C sizes hsz F hF0 hF1
    γ η hη hmean hsteps (by norm_num; exact hcost)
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
  change avg (V \ univ.biUnion B) (a.d-1) (F 1) - avg V (a.d-1) (F 1) ≤ _ at hμ₁
  refine star_lift_choices a D hShift hAdm ht hn P b 1 hP hPpos hb hbt (by omega) hd
    B (fun i => ⟨(hB i).1.trans hU,(hB i).2.1⟩) ?_ hdis hpopD
    (1/(s : ℝ)) (μ₀+(b+1 : ℕ)*η) (μ₁+(b+1 : ℕ)*η) hq ?_ ?_ hm hL
  · intro i
    obtain ⟨J,hJ,hD⟩ := (hB i).2.2
    exact ⟨J, (mem_powersetCard.mp hJ).1.trans hH,hD⟩
  · change avg (V \ univ.biUnion B) a.d (F 0) ≤ _
    change avg V a.d (F 0) ≤ μ₀ at h₀
    linarith only [hμ₀,h₀]
  · change avg (V \ univ.biUnion B) (a.d-1) (F 1) ≤ _
    change avg V (a.d-1) (F 1) ≤ μ₁ at h₁
    linarith only [hμ₁,h₁]

end Window.Recover
