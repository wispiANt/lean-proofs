module
public import FK.MixedSupport
public import FK.MixedCount

@[expose] public section

/-! Tilt the single-mark weights to exploit the support bound. The subset and
variance calculations extend the untilted weight argument in EMC.Marked. -/
noncomputable section
namespace FK.Mixed
open Finset EMC EMC.Marked UniformEMC
variable {n k : ℕ} {i j : Fin n} {F : Finset (Finset (Fin n))}

def share (k : ℕ) := (k:ℝ)/(2*k-1)

def tilt (h : ℝ) (F : Finset (Finset (Fin n))) (i j : Fin n) (X : Finset (Fin n)) :=
  (1-h)*miss F i X + h*miss F j X

lemma miss_order (hshift : Shifted F) (hij : i < j) {X : Finset (Fin n)}
    (hX : X ⊆ ground i j) : insert j X ∈ F → insert i X ∈ F := by
  obtain ⟨hi, hj⟩ := subset_pair_compl.mp hX
  intro ht
  simpa [erase_insert hj] using hshift _ ht i j hij (mem_insert_self _ _)
    (by simp [hij.ne, hi])

lemma outside_mean (hk : 3 ≤ k) (hnt : NoThree F) (hshift : Shifted F) (hij : i < j)
    (hg : (ground i j).card = 3*k-1) {X : Finset (Fin n)}
    (hX : X ∈ layer k (ground i j)) (h : ind F X = 1) :
    share k ≤ avg (layer (k-1) (ground i j \ X)) (tilt (share k) F i j) := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hX
  have hF : X ∈ F := by simpa [ind] using h
  let S := ground i j \ X
  have hcard : S.card = 2*(k-1)+1 := by
    dsimp [S]
    rw [card_sdiff_of_subset hs]
    omega
  have hn : (layer (k-1) S).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hp := support (by omega : 0 < k-1) hcard
    (fun A => 1-miss F j A) (miss F i) (by
      intro A hA
      have ha := (mem_powersetCard.mp hA).1
      constructor
      · by_cases h : insert j A ∈ F <;> simp [miss, ind, h]
      by_cases hi : insert i A ∈ F
      · right
        refine ⟨by simp [miss, ind, hi],?_⟩
        rw [EMC.K, avg]
        apply div_eq_zero_iff.mpr
        left
        apply sum_eq_zero
        intro B hB
        have hd := disjoint_test hnt hij.ne hF hs ha (mem_powersetCard.mp hB).1
        by_cases hj : insert j B ∈ F
        · norm_num [miss, ind, hi,hj] at hd
        · simp [miss,ind,hj]
      left
      have hj := mt (miss_order hshift hij (ha.trans sdiff_subset)) hi
      simp [miss, ind, hi, hj])
  rw [avg_sub, avg_const hn 1, Nat.cast_sub (by omega), Nat.cast_one,
    sub_add_cancel] at hp
  unfold tilt
  rw [avg_add, avg_mul_left, avg_mul_left]
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 ≤ share k := div_nonneg (by positivity) (by linarith)
  have he : share k * (((k:ℝ)-1)/k) = 1-share k := by
    unfold share
    have h₁ : (0:ℝ) < k := by linarith
    have h₂ : 0 < 2*(k:ℝ)-1 := by linarith
    rw [mul_comm,div_mul_div_cancel₀ h₁.ne', eq_sub_iff_add_eq, ← add_div, div_eq_iff h₂.ne']
    ring
  have hp' := mul_le_mul_of_nonneg_left hp hpos
  rw [← mul_assoc,he] at hp'
  dsimp [S] at hp'
  linarith only [hp']

lemma tilt_inside (hk : 3 ≤ k) (hshift : Shifted F) (hi : i.val = 0) (hj : j.val = 1)
    {X : Finset (Fin n)} (hX : X ∈ layer k (ground i j)) (h : ind F X = 1) :
    avg (layer (k-1) X) (tilt (share k) F i j) = 0 := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hX
  obtain ⟨hni, hnj⟩ := subset_pair_compl.mp hs
  have hF : X ∈ F := by simpa [ind] using h
  rw [avg]
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro A hA
  obtain ⟨ha, hcA⟩ := mem_powersetCard.mp hA
  have hl : A ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨ha, by
    rintro rfl
    omega⟩
  obtain ⟨x, hx, hax⟩ := exists_of_ssubset hl
  have he : X.erase x = A := by
    symm
    exact eq_of_subset_of_card_le (subset_erase.mpr ⟨ha,hax⟩)
      (by rw [card_erase_of_mem hx, hc, hcA])
  have hxi : x ≠ i := by rintro rfl; contradiction
  have hxj : x ≠ j := by rintro rfl; contradiction
  have hi' := hshift X hF i x (by omega) hx hni
  have hj' := hshift X hF j x (by omega) hx hnj
  rw [he] at hi' hj'
  simp [tilt, miss, ind, hi', hj']

lemma tilt_variance {α : Type*} [DecidableEq α] {s : Finset α}
    (hk : 3 ≤ k) (hs : s.card = 3*k-1)
    {r x a : ℝ} (ha : 0 ≤ a) {f : Finset α → ℝ}
    (hr : avg (layer (k-1) s) f = r)
    (hx : avg (layer (k-1) s) (fun X => (f X)^2) = r - x) :
    avg (layer k s) (fun X => (avg (layer (k-1) (s \ X)) f +
      a * avg (layer (k-1) X) f - (1+a)*r)^2) ≤
      normSq k a * (r-x-r^2) := by
  have hs' : (layer (k-1) s).Nonempty := powersetCard_nonempty.mpr (by omega)
  let g := fun X => f X - r
  have hg : avg (layer (k-1) s) g = 0 := by
    simp only [g, avg_sub, hr, avg_const hs', sub_self]
  have hg2 : avg (layer (k-1) s) (fun X => (g X)^2) = r-x-r^2 := by
    simp only [g, sub_sq, avg_add, avg_sub, avg_mul_left, avg_mul_right, hr, avg_const hs', hx]
    ring
  rw [← hg2]
  refine le_trans (le_of_eq ?_) (op_bound ha hk hs g hg)
  apply avg_congr
  intro X hX
  obtain ⟨h₁, h₂⟩ := mem_powersetCard.mp hX
  have h₃ : (layer (k-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  have h₄ : (layer (k-1) (s \ X)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_sdiff_of_subset h₁]; omega)
  simp only [g, avg_sub, avg_const h₃, avg_const h₄]
  ring

lemma tilt_moments (hshift : Shifted F) (hij : i < j) (k : ℕ) (h : ℝ) :
    let S := layer (k-1) (ground i j)
    let x := (avg S (miss F j) - avg S (miss F i)) / 4
    let r := avg S (R F i j)
    let m := r + (4*h-2)*x
    avg S (tilt h F i j) = m ∧
    avg S (fun X => (tilt h F i j X)^2) = m - 4*h*(1-h)*x := by
  intro S x r m
  have he : avg S (tilt h F i j) = m := by
    unfold tilt m r x
    rw [avg_add,avg_mul_left,avg_mul_left,mean_R]
    ring
  refine ⟨he,?_⟩
  have ht : ∀ X ∈ S, (tilt h F i j X)^2 = tilt h F i j X -
      h*(1-h)*(miss F j X - miss F i X) := by
    intro X hX
    have hs := miss_order hshift hij (mem_powersetCard.mp hX).1
    by_cases hj : insert j X ∈ F
    · simp [tilt,miss,ind,hj,hs hj]
    by_cases hi : insert i X ∈ F <;> simp [tilt,miss,ind,hi,hj]; ring
  rw [avg_congr ht,avg_sub,avg_mul_left,avg_sub,he]
  unfold x
  ring
end FK.Mixed
