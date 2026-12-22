module

-- Adapted from erdos-frankl-cross EF.Star (Apache-2.0). Local dependencies and above-half scope.
public import Many.PeakSets

@[expose] public section


open Finset
noncomputable section
namespace EF.Weighted
variable {q : ℝ} {r n t : ℕ}

theorem peak_card (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hw : RangeOK q r) :
    (peaks (n-t) (score q r n t)).card ≤ 2 := by
  by_cases h : diff q r t ((n-t)/r) ≤ 0
  · rw [peak_sets hr ht hn hw h]
    apply card_image_le.trans
    obtain ⟨i,j,_,adj,_,e,_⟩ := profile (single_turns (n := n) (t := t) hr hw)
    rw [e,Nat.card_Icc]
    omega
  let b := n-t-r*((n-t)/r)
  have sub : peaks (n-t) (score q r n t) ⊆ {0,b} := by
    intro l hl
    rcases classify hr ht hn hw hl with ⟨e,_⟩|⟨a,ha,e⟩
    · simp [e]
    rw [last_unique hr hw (lt_of_not_ge h),mem_singleton] at ha
    simp [e,ha,b]
  exact (card_le_card sub).trans (by simpa using card_insert_le 0 ({b} : Finset ℕ))

theorem star_sets (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hw : RangeOK q r)
    (hu : r ≤ n-t) (h : (t:ℝ) ≤ limit q r) :
    let A := peaks ((n-t)/r) (single q r n t)
    let L := peaks (n-t) (score q r n t)
    (n-t ∈ L ∧ 0 ∈ A) ∧
    ((t:ℝ) < limit q r → L = {n-t} ∧ A = {0}) ∧
    ((t:ℝ) = limit q r → L = {n-t,n-t-r} ∧ A = {0,1}) := by
  have hq : 0 < q := hw.1
  have hk : 1 ≤ (n-t)/r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by simpa)
  have d0 : diff q r t 0 ≤ 0 := by rw [diff_zero hr hq];linarith
  have aux (a : ℕ) : diff q r t a ≤ 0 := by
    induction a with
    | zero => exact d0
    | succ a ih => exact (diff_drop hr hw ih).le
  have e := peak_sets (n := n) hr ht hn hw (aux ((n-t)/r))
  have sign := sign_iff (n := n) (a := 0) hr hq (by simpa)
  have dec := sign.1.mpr d0
  obtain ⟨i,j,ij,adj,le,hA,inc,down⟩ := profile (single_turns (n := n) (t := t) hr hw)
  have hi : i = 0 := Nat.eq_zero_of_not_pos fun hp => dec.not_gt (inc 0 hp)
  subst i
  dsimp only
  have h0 : 0 ∈ peaks ((n-t)/r) (single q r n t) := by rw [hA];simp
  refine ⟨⟨?_,h0⟩,?_,?_⟩
  · rw [e];exact mem_image.mpr ⟨0,h0,by simp⟩
  · intro lt
    have strict := sign.2.mpr (by rw [diff_zero hr hq];linarith)
    have hj : j = 0 := by
      by_contra nh
      have h1 : 1 ∈ peaks ((n-t)/r) (single q r n t) := by rw [hA,mem_Icc];omega
      exact strict.not_ge ((below (by omega)).trans (peak_iff.mp h1).2)
    rw [e,hA,hj]
    simp
  · intro eq
    have hj : j = 1 := by
      by_contra ne
      have hlt := down 0 (by omega) hk
      have := sign.2.mp hlt
      rw [diff_zero hr hq] at this
      linarith
    rw [e,hA,hj,show Icc 0 1 = ({0,1} : Finset ℕ) by decide]
    simp

theorem star_only (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hw : RangeOK q r)
    (hu : r ≤ n-t) (h : n-t ∈ peaks (n-t) (score q r n t) ∨
      0 ∈ peaks ((n-t)/r) (single q r n t)) : (t:ℝ) ≤ limit q r := by
  have hq : 0 < q := hw.1
  have h0 : 0 ∈ peaks ((n-t)/r) (single q r n t) := by
    rcases h with hl|ha
    · rcases classify hr ht hn hw hl with ⟨e,_⟩|⟨a,ha,e⟩
      · omega
      have := Nat.mul_le_mul_right a hr
      rwa [show a = 0 by omega] at ha
    exact ha
  have hk : 1 ≤ (n-t)/r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by simpa)
  have hh := (sign_iff (n := n) (a := 0) hr hq (by simpa)).1.mp
    ((below hk).trans (peak_iff.mp h0).2)
  rwa [diff_zero hr hq, sub_nonpos] at hh
end EF.Weighted
