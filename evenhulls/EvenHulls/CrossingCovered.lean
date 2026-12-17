module

public import EvenHulls.Common
public import EvenHulls.CrossingUpper
public import EvenHulls.TriangleEight

@[expose] public section
noncomputable section
namespace EvenHulls

theorem grid_triple_covered {a b c m : ℕ} (hm : 4 ≤ m) (h : Triangle.covered m (a+b+c))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u v w : Point} (hu : u ∈ grid m 0 0) (hv : v ∈ grid m 0 0) (hw : w ∈ grid m 0 0) :
    let x := (a : ℝ) • u
    let y := (b : ℝ) • v
    let z := (c : ℝ) • w
    ∃ t ∈ scores m (a+b+c),
      det (x-y) (y-z)/2 + gridSupport m (x-y) + gridSupport m (y-z) + gridSupport m (z-x) ≤
        base m * ↑(a+b+c) + t := by
  have hf (x : Point) : ∃ p ∈ cell m (radius m) 0 (-alpha m), gridSupport m x ≤ det x p := by
    obtain ⟨p,hp,he⟩ := (gridSupport_max hm x).1
    exact ⟨p,hp,he.ge⟩
  obtain ⟨_,_,rfl⟩ := hu
  obtain ⟨_,_,rfl⟩ := hv
  obtain ⟨_,_,rfl⟩ := hw
  exact Triangle.triangle_comparison h ha hb hc hf
    (Triangle.spoke_sq _ _) (Triangle.spoke_sq _ _) (Triangle.spoke_sq _ _)

/-- At least forty sides, or at most three cells. -/
theorem maximum_covered {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n) (h : 20 ≤ m ∨ n ≤ 3) :
    ∃ q : ℝ, IsGreatest (scores m (n-1)) q ∧
      IsGreatest (values m n) (1 + (base m * (n-1 : ℕ) + q) / cellArea m) := by
  apply maximum_of_grid_triples hm hn
  intro a b c ha hb hc hs u hu v hv w hw
  exact grid_triple_covered hm (by unfold Triangle.covered; omega) ha hb hc hu hv hw


/-- The comparison is needed only at the total number of available steps.
An unused step can only increase the continuous three-spoke bound. -/
theorem maximum_of_comparison {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    (h : Triangle.Comparison m (n-1)) :
    ∃ q : ℝ, IsGreatest (scores m (n-1)) q ∧
      IsGreatest (values m n) (1 + (base m * (n-1 : ℕ) + q) / cellArea m) := by
  obtain ⟨q,hq⟩ := scores_max (m := m) (by omega) (n-1)
  have upper (z : ℝ) (hz : z ∈ values m n) :
      z ≤ 1 + (base m * (n-1 : ℕ) + q) / cellArea m := by
    have hz' : z ∈ values m (n-1+1) := by rwa [Nat.sub_add_cancel hn]
    rcases upper_or_triangle hm hz' hq with he | ⟨l,v,a,b,T,d,_,hv,hab,hT,hd,hbound,
      i,hi,j,hj,k,hk,h₁,h₂,h₃,he⟩
    · exact he
    have hzero : gridSupport m 0 = 0 := by simp [gridSupport,dot]
    obtain ⟨A,B,C,hA,hB,hC,hs,_,⟨u,_,rfl⟩,_,⟨w,_,rfl⟩,_,⟨r,_,rfl⟩,hval⟩ :=
      gap_triple hm hzero hab hv hT hi hj hk h₁ h₂ h₃ he
    have hf (x : Point) : ∃ p ∈ cell m (radius m) 0 (-alpha m), gridSupport m x ≤ det x p := by
      obtain ⟨p,hp,he⟩ := (gridSupport_max hm x).1
      exact ⟨p,hp,he.ge⟩
    obtain ⟨t,ht,hcomp⟩ := h
    have hlen : ((A+B+C : ℕ) : ℝ) ≤ ((n-1 : ℕ) : ℝ) := Nat.cast_le.mpr (hs.trans_le hd)
    refine hbound.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (hval.trans_le ?_) (cellArea_pos hm).le))
    refine (Triangle.integral_bound hm hA hB hC hf
      (Triangle.spoke_sq _ _) (Triangle.spoke_sq _ _) (Triangle.spoke_sq _ _)).trans ?_
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hlen 2)
        (by norm_num)) (mul_le_mul_of_nonneg_left hlen (radius_pos hm).le)) (Real.sqrt_nonneg _))
      (hcomp.trans (add_le_add le_rfl (hq.2 ht)))
  obtain ⟨r,hr,hl⟩ := sorted_values hm hq (normalized_area hm _) (Crossing.normalized_width hm)
  rw [Nat.sub_add_cancel hn] at hr
  exact ⟨q,hq,(le_antisymm (upper r hr) hl) ▸ hr,fun {z} hz => upper z hz⟩

theorem maximum_of_covered {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    (h : Triangle.covered m (n-1)) :
    ∃ q : ℝ, IsGreatest (scores m (n-1)) q ∧
      IsGreatest (values m n) (1 + (base m * (n-1 : ℕ) + q) / cellArea m) :=
  maximum_of_comparison hm hn (Triangle.comparison h)

end EvenHulls
