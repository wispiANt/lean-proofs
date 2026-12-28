module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace WindowCompare

theorem partition_parameters (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∃ η C B H : ℝ,
      0 < η ∧ η ≤ 1/1000 ∧ 0 < B ∧ 0 ≤ C ∧ 4 ≤ H ∧ 100/a ≤ H ∧
      3*(2*(1+128/η)/H^2) ≤ 1/4 ∧ 2*B ≤ 1/H ∧ 2*B ≤ 1/10000 ∧
      2*B ≤ a*η^2/16384 ∧ 2*B ≤ η/4 ∧ 2*η ≤ 1-a ∧
      2+1000/a ≤ C ∧ 9*(2*(1+128/η))+6*32 ≤ C ∧
      4*(C*Real.sqrt (2*B)) ≤ 1 ∧ 2*(2*C/η)*B ≤ a/2 ∧
      B ≤ min 0.0577 (a/6) := by
  let η := min (1/1000 : ℝ) ((1-a)/4)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  let K := 2*(1+128/η)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := (2+1000/a)+(9*K+6*32)
  have hC : 0 < C := by dsimp [C]; positivity
  let H := 4+100/a+12*(K+1)
  have hH : 0 < H := by dsimp [H]; positivity
  let b := min (1/H) (min (1/10000) (min (a*η^2/16384)
    (min (η/4) (min (1/(4*C)^2) (min (a*η/(4*C)) (a/6))))))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1/H := min_le_left _ _
  have hb' : b ≤ min (1/10000) (min (a*η^2/16384)
    (min (η/4) (min (1/(4*C)^2) (min (a*η/(4*C)) (a/6))))) := min_le_right _ _
  have hb₂ : b ≤ 1/10000 := hb'.trans (min_le_left _ _)
  have hb₃ : b ≤ a*η^2/16384 := (hb'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hb₄ : b ≤ η/4 := ((hb'.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hb'' : b ≤ min (1/(4*C)^2) (min (a*η/(4*C)) (a/6)) :=
    ((hb'.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hb₅ : b ≤ 1/(4*C)^2 := hb''.trans (min_le_left _ _)
  have hb₆ : b ≤ a*η/(4*C) := (hb''.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hb₇ : b ≤ a/6 := (hb''.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hH₀ : 4 ≤ H := by dsimp [H]; linarith [show 0 ≤ 100/a by positivity]
  have hH₁ : 100/a ≤ H := by dsimp [H]; linarith
  have hH₂ : 3*(K/H^2) ≤ 1/4 := by
    have hH₃ : 12*K ≤ H := by dsimp [H]; linarith [show 0 ≤ 100/a by positivity]
    rw [show 3*(K/H^2) = (3*K)/H^2 by ring, div_le_iff₀ (sq_pos_of_pos hH)]
    nlinarith only [hH₀,hH₃,mul_nonneg hH.le (show 0 ≤ H-1 by linarith)]
  have hC₁ : 2+1000/a ≤ C := by dsimp [C]; linarith
  have hC₂ : 9*K+6*32 ≤ C := by dsimp [C]; linarith [show 0 ≤ 1000/a by positivity]
  have hd : 4*(C*Real.sqrt b) ≤ 1 := by
    have hc : 0 < 4*C := by positivity
    have he := Real.sqrt_le_sqrt hb₅
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hc.le] at he
    have h := (le_div_iff₀ hc).mp he
    nlinarith only [h]
  have hlink : 2*(2*C/η)*(b/2) ≤ a/2 := by
    have he := (le_div_iff₀ (show 0 < 4*C by positivity)).mp hb₆
    rw [show 2*(2*C/η)*(b/2) = (2*C*b)/η by ring, div_le_iff₀ hη]
    nlinarith only [he]
  refine ⟨η,C,b/2,H,hη,min_le_left _ _,by positivity,hC.le,hH₀,hH₁,hH₂,?_,?_,?_,?_,?_,
    hC₁,hC₂,?_,hlink,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · have h : η ≤ (1-a)/4 := min_le_right _ _
    linarith
  · rw [show 2*(b/2) = b by ring]
    exact hd
  · exact le_min (by linarith) (by linarith [show 0 ≤ a/6 by positivity])

end WindowCompare
