module

public import Joined.Tree.CompletedCenteredMerger

@[expose] public section

namespace WindowTree

/-- A single bound on the relative clip width supplies the three
finite merger budgets at every size. -/
theorem completed_merger_small_width (h : ℝ) (hhp : h < 256/127) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K R : ℝ, 0 < K → 0 ≤ R → R/K ≤ ε →
      completedMergerPowerError (2300000/K) R h ≤ 1/100 ∧
      completedMergerPowerError (2300000/K) R 2 ≤ 1/10 ∧
      completedMergerMeanError (2300000/K) h*R ≤ 1/100 := by
  let P (p : ℝ) := completedMergerPowerError 2300000 1 p
  let D := completedMergerMeanError 2300000 h
  have hp (p : ℝ) (hp' : p < 256/127) : 0 ≤ P p := by
    have hp₀ : 0 < 1-(p-1)*(127/129) := by linarith
    dsimp only [P,completedMergerPowerError]
    simp only [Nat.cast_ofNat]
    positivity
  have hp₂ : 0 ≤ P 2 := hp 2 (by norm_num)
  have hpₕ : 0 ≤ P h := hp h hhp
  have hd : 0 ≤ D := by dsimp only [D,completedMergerMeanError]; positivity
  let E := P h+P 2+D+1
  have hE : 0 < E := by dsimp only [E]; linarith only [hpₕ,hp₂,hd]
  let ε := 1/(100*E)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro K R hK hR hRel
  have hrel' : R/K*E ≤ 1/100 :=
    (mul_le_mul_of_nonneg_right hRel hE.le).trans_eq (by dsimp only [ε]; field_simp)
  have hscaled (t : ℝ) (ht : t ≤ E) : t*(R/K) ≤ 1/100 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans hrel'
  have hP (p : ℝ) : completedMergerPowerError (2300000/K) R p = P p*(R/K) := by
    dsimp only [completedMergerPowerError,P]
    ring
  have hD : completedMergerMeanError (2300000/K) h*R = D*(R/K) := by
    dsimp only [D,completedMergerMeanError]
    ring
  dsimp only [E] at hscaled
  rw [hP,hP,hD]
  exact ⟨hscaled _ (by linarith only [hp₂,hd]),
    (hscaled _ (by linarith only [hpₕ,hd])).trans (by norm_num),
    hscaled _ (by linarith only [hpₕ,hp₂])⟩

end WindowTree
