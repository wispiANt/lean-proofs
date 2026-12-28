module

public import Joined.Location.IncreasingWeightMixture
public import Joined.Location.MeshWeights

@[expose] public section

namespace Window.Location

open Finset

noncomputable def meshProbability {m L : ℕ} (hL : 0 < L) (w : Fin L → ℝ) (j : Fin m) : ℝ :=
  if (∀ x, 0 ≤ w x) ∧ 0 < ∑ x,w x then
    downwardMeshWeight hL w j/(∑ x,w x)
  else 1/(m:ℝ)

theorem mesh_probability_eq {m L : ℕ} (hL : 0 < L) (w : Fin L → ℝ)
    (hW : ∀ x, 0 ≤ w x) (hP : 0 < ∑ x,w x) :
    meshProbability (m := m) hL w = fun j => downwardMeshWeight hL w j/(∑ x,w x) := by
  funext j
  simp only [meshProbability,ite_eq_left (show (∀ x, 0 ≤ w x) ∧ 0 < ∑ x,w x from ⟨hW,hP⟩)]

theorem mesh_probability_nonneg {m L : ℕ} (hL : 0 < L) (w : Fin L → ℝ) (j : Fin m) :
    0 ≤ meshProbability hL w j := by
  unfold meshProbability
  split
  · rename_i h
    exact div_nonneg (downward_mesh_weight_nonneg hL w h.1 j) h.2.le
  · positivity

theorem mesh_probability_sum {m L : ℕ} (hm : 0 < m) (hL : 0 < L) (w : Fin L → ℝ) :
    ∑ j : Fin m,meshProbability hL w j = 1 := by
  classical
  by_cases h : (∀ x, 0 ≤ w x) ∧ 0 < ∑ x,w x
  · simp only [meshProbability,ite_eq_left h,← sum_div,downward_mesh_weight_sum hm hL,
      div_self h.2.ne']
  · have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [meshProbability,ite_eq_right h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one_div_cancel hm']

theorem mesh_probability_monotone {m L : ℕ} (hL : 0 < L) (w : Fin L → ℝ) (hW : Monotone w) :
    Monotone (meshProbability (m := m) hL w) := by
  intro x y hxy
  unfold meshProbability
  split
  · rename_i h
    exact div_le_div_of_nonneg_right (downward_mesh_weight_monotone hL w hW hxy) h.2.le
  · exact le_rfl

theorem mesh_probability_antitone {m L : ℕ} (hL : 0 < L) (w : Fin L → ℝ) (hW : Antitone w) :
    Antitone (meshProbability (m := m) hL w) := by
  intro x y hxy
  unfold meshProbability
  split
  · rename_i h
    exact div_le_div_of_nonneg_right (downward_mesh_weight_antitone hL w hW hxy) h.2.le
  · exact le_rfl

theorem mesh_probability_suffix_flat {m L q Q : ℕ} (hL : 0 < L)
    (hQ : L*Q ≤ m*q) (w : Fin L → ℝ)
    (h : ∀ x y, L-q ≤ x.val → L-q ≤ y.val → w x = w y)
    (x y : Fin m) (hx : m-Q ≤ x.val) (hy : m-Q ≤ y.val) :
    meshProbability hL w x = meshProbability hL w y := by
  unfold meshProbability
  rw [downward_mesh_weight_right_flat hL hQ w h x y hx hy]

/-- A suffix mixture with the same coordinate masses as the transported
increasing probability. The short-suffix exclusion holds for every
extreme interval on which the transported probability is flat. -/
theorem mesh_probability_suffix_mixture {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (w : Fin L → ℝ) (hW : Monotone w) :
    ∃ mass : ℕ → ℝ,
      (∀ k ∈ range m, 0 ≤ mass k) ∧ (∑ k ∈ range m,mass k = 1) ∧
      (∀ x : Fin m, meshProbability hL w x = ∑ k ∈ range m,
        if x ∈ (initialSegment m (m-(k+1)))ᶜ then mass k/(k+1:ℝ) else 0) ∧
      (∀ q, (∀ x y : Fin m, m-q ≤ x.val → m-q ≤ y.val →
        meshProbability hL w x = meshProbability hL w y) →
        ∀ k ∈ range m, k+1 < q → k+1 < m → mass k = 0) := by
  let p := meshProbability (m := m) hL w
  obtain ⟨mass,hN,hMass,_,hRep⟩ := suffix_weight_mixture p (mesh_probability_monotone hL w hW)
    (mesh_probability_nonneg hL w) (mesh_probability_sum hm hL w) 0
      (fun x y hx _ => (hx.not_gt x.isLt).elim)
  refine ⟨mass,hN,hMass,hRep,?_⟩
  intro q hFlat k hk hq hm'
  let x : Fin m := ⟨m-(k+1),by have := mem_range.mp hk; omega⟩
  let y : Fin m := ⟨m-(k+2),by have := mem_range.mp hk; omega⟩
  have hx : m-q ≤ x.val := by simp only [x,Fin.val_mk]; omega
  have hy : m-q ≤ y.val := by simp only [y,Fin.val_mk]; omega
  have h₀ := hFlat x y hx hy
  change p x = p y at h₀
  rw [hRep x,hRep y] at h₀
  have hsum : (∑ j ∈ range m, if j = k then mass j/(j+1:ℝ) else 0) = 0 := by
    rw [← sub_eq_zero] at h₀
    rw [← sum_sub_distrib] at h₀
    convert h₀ using 1
    apply sum_congr rfl
    intro j hj
    have hx' : x ∈ (initialSegment m (m-(j+1)))ᶜ ↔ k ≤ j := by
      simp only [mem_compl,mem_initialSegment,not_lt,x]
      have := mem_range.mp hj
      omega
    have hy' : y ∈ (initialSegment m (m-(j+1)))ᶜ ↔ k+1 ≤ j := by
      simp only [mem_compl,mem_initialSegment,not_lt,y]
      have := mem_range.mp hj
      omega
    rcases lt_trichotomy j k with h|rfl|h
    · simp only [ite_eq_right h.ne,ite_eq_right (fun hx => by have := hx'.mp hx; omega),
        ite_eq_right (fun hy => by have := hy'.mp hy; omega),sub_self]
    · simp only [ite_true,ite_eq_left (hx'.mpr le_rfl),
        ite_eq_right (fun hy => by have := hy'.mp hy; omega),sub_zero]
    · simp only [ite_eq_right h.ne',ite_eq_left (hx'.mpr h.le),
        ite_eq_left (hy'.mpr (by omega)),sub_self]
  rw [sum_ite_eq',ite_eq_left hk,div_eq_zero_iff] at hsum
  exact hsum.resolve_right (by positivity)

end Window.Location
