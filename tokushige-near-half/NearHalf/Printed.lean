module

public import NearHalf.Peaks
public import NearHalf.Models

@[expose] public section

/-! The endpoint comparison and transfer of all equality cases to the printed maximum. -/
open Finset EF
namespace NearHalf
variable {r t : ℕ}

private theorem strict_binomial (hr : 3 ≤ r) :
    2+2*(r:ℝ)+r*((r:ℝ)-1) < 2*2^r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have h : (3:ℝ) ≤ r := by exact_mod_cast hr
    rw [pow_succ,Nat.cast_succ]
    nlinarith

private theorem twice_choose (n : ℕ) (hn : 1 ≤ n) :
    2*(n.choose 2 : ℝ) = n*((n:ℝ)-1) := by
  have he : 2*n.choose 2 = n*(n-1) := by
    simpa [Nat.mul_comm] using Nat.choose_succ_right_eq n 1
  have hh := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast [Nat.cast_sub hn] at hh
  exact hh

theorem second_drop (hr : 3 ≤ r) (ht : 1 ≤ t) (hu : t ≤ 2^(r+1)-3*r-1) :
    V r t 2 < V r t 1 := by
  have h : t + 3*r + 1 ≤ 2*2^r := by rw [pow_succ] at hu; omega
  have h' : (t:ℝ) + 3*r + 1 ≤ 2*2^r := by exact_mod_cast h
  have hx := mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ t+r by positivity)
  have hc := twice_choose (t+r*2) (by omega)
  push_cast at hc
  have key : (0:ℝ)+1+((t:ℝ)+r*2)+((t+r*2).choose 2 : ℝ) <
      (0+1+((t:ℝ)+r))*2^r := by
    linarith only [hc,hx,strict_binomial hr]
  simp only [V,sum_range_succ,sum_range_zero,Nat.choose_zero_right,
    Nat.choose_one_right,Nat.mul_one,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have e : (2:ℝ)^(t+r*2) = 2^(t+r)*2^r := by
    rw [← pow_add]; congr 1; omega
  rw [e,div_lt_div_iff₀ (by positivity) (by positivity)]
  convert mul_lt_mul_of_pos_right key (show (0:ℝ) < 2^(t+r) by positivity) using 1
  ring

/-- A peak beyond one contradicts either a strict rising slope or maximality
of the first peak. Work in a finite interval containing the putative peak. -/
theorem printed_subset (hr : 3 ≤ r) (ht : 1 ≤ t) (hu : t ≤ 2^(r+1)-3*r-1)
    {I : Finset ℕ} (hi : Peaks r t I) : I ⊆ {0,1} := by
  intro a ha
  suffices a ≤ 1 by simp; omega
  by_contra! bad
  let H := t+r*a
  let g := single (odds (1/2)) r H t
  have hn : t ≤ H := Nat.le_add_right _ _
  have hk : (H-t)/r = a := by simp [H,Nat.mul_div_cancel_left _ (show 0 < r by omega)]
  have fit (b) (hb : b ≤ a) : t+r*b ≤ H := Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
  have cmp {b c} (hb : b ≤ a) (hc : c ≤ a) : g b ≤ g c ↔ V r t b ≤ V r t c := by
    rw [← scale_single (fit b hb),← scale_single (fit c hc),
      mul_le_mul_iff_right₀ (by positivity)]
  have drop : g 2 < g 1 := lt_of_not_ge fun h =>
    (second_drop hr ht hu).not_ge ((cmp (by omega : 1 ≤ a) (by omega : 2 ≤ a)).mp h)
  have opt := (EF.optimizers r H t hr ht hn (1/2) (by norm_num) le_rfl).1
  change ∃ i j : ℕ, i ≤ j ∧ j ≤ i+1 ∧ j ≤ (H-t)/r ∧
    Weighted.peaks ((H-t)/r) g = Icc i j ∧ _ at opt
  rw [hk] at opt
  obtain ⟨i,j,hij,hadj,hja,eq,rise,fall⟩ := opt
  have hi1 : i ≤ 1 := le_of_not_gt fun h => (rise 1 h).not_ge drop.le
  have hj : j ≤ 1 := by
    by_contra! h
    have hj2 : 2 ∈ Weighted.peaks a g := by rw [eq]; exact mem_Icc.mpr ⟨by omega,h⟩
    exact drop.not_ge ((Weighted.below (by omega : 1 ≤ a)).trans
      (Weighted.peak_iff.mp hj2).2)
  have he := fall (a-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at he
  exact he.not_ge ((cmp (by omega : a-1 ≤ a) le_rfl).mpr ((hi.2 a).mp ha _))

theorem conjecture1_of_general (gen : GeneralUniform) : Conjecture1 := by
  intro r t hr ht hu
  obtain ⟨I,hi,ε,he,N,hN,_,localBound⟩ := gen r t hr ht
  have sub := printed_subset hr ht hu hi
  refine ⟨ε,he,N+(t+r),by omega,?_,?_⟩
  · intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> simp; omega
  intro n hn k hk hd
  obtain ⟨_,⟨F,hF,eq⟩,bound,sharp⟩ := localBound n (by omega) k hk hd
  have fit (a) (ha : a ∈ ({0,1} : Finset ℕ)) : t+r*a ≤ n := by
    simp at ha
    rcases ha with rfl|rfl <;> simp <;> omega
  have valid {a G} (ha : a ∈ ({0,1} : Finset ℕ)) (hg : Model (n := n) r t a k G) :
      (Intersecting r t G ∧ Uniform k G) ∧ G.card = size r t n k a := by
    obtain ⟨C,hC,rfl⟩ := hg
    obtain ⟨h₁,h₂,_,h₃⟩ := (realized (k := k) (fit a ha)).2 C hC
    exact ⟨⟨h₁,h₂⟩,h₃⟩
  have le (a) (ha : a ∈ ({0,1} : Finset ℕ)) : size r t n k a ≤ I.sup (size r t n k) := by
    obtain ⟨C,_,hc⟩ := exists_subset_card_eq
      (show t+r*a ≤ (univ : EF.PointSet n).card by simpa using fit a ha)
    obtain ⟨h,e⟩ := valid ha (G := layer C a k) ⟨C,hc,rfl⟩
    exact e.ge.trans (bound _ h)
  have same : max (size r t n k 0) (size r t n k 1) = I.sup (size r t n k) := by
    refine le_antisymm (max_le (le _ (by simp)) (le _ (by simp))) (Finset.sup_le fun a ha => ?_)
    have h := sub ha
    simp at h
    rcases h with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  dsimp only
  rw [same]
  refine ⟨fun a ha => realized (fit a ha),⟨F,hF,eq⟩,bound,fun G => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨a,ha,hsize,hg⟩ := (sharp G).mp h
    exact ⟨a,sub ha,hsize,hg⟩
  · rintro ⟨a,ha,hsize,hg⟩
    exact ⟨(valid ha hg).1,(valid ha hg).2.trans hsize⟩
end NearHalf
