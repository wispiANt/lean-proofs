module

public import Joined.BoundaryBadLabels
public import Joined.BoundaryFirstTail
public import Joined.CentralMove
public import Joined.MoveTaggedRanks

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

set_option maxHeartbeats 1400000 in
open Classical in
/-- The prescribed move preserves the dense central rank and the
positive links at every remaining outside label. -/
theorem dense_boundary_move_links (c₁ ε : ℝ) (hc₁ : 0 < c₁) (hε : 0 < ε) (hεhalf : ε ≤ 1/2)
    (s : Sequence) (K : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hp : Tendsto (fun i => (Split.pure (s.params i) (K i)).p (s.family i) 0) atTop (𝓝 1)) :
    let moved i := (badOutside (Split.pure (s.params i) (K i)) (s.family i) ε).card
    let q i := shiftedSplit (s.params i) (K i) (moved i)
    LittleO (fun i => (moved i : ℝ)) (fun i => (s.params i).r) ∧
    Tendsto (fun i => (q i).p (s.family i) 0) atTop (𝓝 1) ∧
    (∀ᶠ i in atTop, ∀ x : Fin (s.params i).n, (q i).m ≤ x.val → ε/2 ≤ rankLink (q i) (s.family i) 0 x) := by
  classical
  intro moved q
  let p i := Split.pure (s.params i) (K i)
  have hmov : LittleO (fun i => (moved i : ℝ)) (fun i => (s.params i).r) :=
    bad_outside_count_small c₁ hc₁ s K h hp ε hεhalf
  refine ⟨hmov, ?_⟩
  have hEst (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in atTop,
      |(p i).p (s.family i) 0-(q i).p (s.family i) 0| ≤ δ ∧
      ∀ x : Fin (s.params i).n, (q i).m ≤ x.val →
        |rankLink (p i) (s.family i) 0 x-rankLink (q i) (s.family i) 0 x| ≤ δ := by
    have hBudget := hmov (δ/6) (by positivity)
    filter_upwards [shifted_rank_populations c₁ hc₁ s K moved h hmov,
      rank_window_numbers c₁ hc₁ s K moved h hmov,hBudget] with i hPop hN hB
    let a := s.params i
    let m := width a (K i)
    let u := moved i
    let w := p i
    let v := q i
    let g := v.g
    obtain ⟨_,hroom,hKd,hr,_,hOut⟩ := hPop
    change (a.r : ℝ)*g ≤ 2*v.N at hOut
    change K i ≤ a.d at hKd
    change 100 ≤ a.r at hr
    have hm : m+u ≤ a.n := hN.width_le
    have hg : 0 < g := by
      have H := hN.g_large
      change 8 ≤ g at H
      omega
    have hgr : (0 : ℝ) < g := by exact_mod_cast hg
    have hrr : (0 : ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
    have hkl : K i+g = a.d := Nat.add_sub_of_le hKd
    have hw : K i ≤ m := by
      dsimp [m,width]
      exact (Nat.le_mul_of_pos_left _ (by omega : 0 < a.r)).trans (Nat.le_add_left _ _)
    have hvg : g ≤ v.N := by
      have H := hN.outside_gap
      change (g : ℝ) ≤ (v.N : ℝ)-g at H
      exact_mod_cast (show (g : ℝ) ≤ v.N by linarith only [H,hgr])
    have hno : v.N ≤ w.N := by
      change a.n-(m+u) ≤ a.n-m
      omega
    have hW₂ : 1 < w.N := by
      have H := hN.g_large
      change 8 ≤ g at H
      omega
    have hwm : 0 < v.m := by
      have H := hN.K_large
      change 8 ≤ K i at H
      change 0 < m+u
      omega
    have hX : v.m < a.n := by
      change g ≤ a.n-v.m at hvg
      omega
    let x : Fin a.n := ⟨v.m,hX⟩
    have hg' : (g-1)+1 = g := by omega
    have hneX (x : Fin a.n) (hx : v.m ≤ x.val) :
        ((((w.rank 0).filter (fun X => x ∈ X)).filter fun X =>
          Disjoint X (initialSegment a.n (m+u) \ initialSegment a.n m))).Nonempty := by
      have HH := tagged_common_avoiding_nonempty m (K i) u (K i) (g-1) hm hw
        (by rw [hg']; exact hvg) (by rw [hg']; exact hkl) x hx
      change ((((w.rank ((K i : ℤ)-K i)).filter (fun Z => x ∈ Z)).filter fun Z =>
        Disjoint Z (initialSegment a.n (m+u) \ initialSegment a.n m))).Nonempty at HH
      rwa [sub_self] at HH
    have hne :
        ((w.rank 0).filter fun X => Disjoint X
          (initialSegment a.n (m+u) \ initialSegment a.n m)).Nonempty := by
      apply (hneX x le_rfl).mono
      intro X hX
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hX).1).1,(mem_filter.mp hX).2⟩
    have hLeft : (K i : ℝ)/v.m ≤ 1/(a.r : ℝ) := by
      apply (div_le_div_iff₀ (by exact_mod_cast hwm) hrr).mpr
      simp only [one_mul]
      exact_mod_cast (show K i*a.r ≤ v.m by change _ ≤ a.t+a.r*K i+u; rw [Nat.mul_comm]; omega)
    have hRight : (g : ℝ)/w.N ≤ 2/(a.r : ℝ) := by
      apply (div_le_div_iff₀ (by exact_mod_cast show 0 < w.N by omega) hrr).mpr
      rw [mul_comm (g : ℝ)]
      exact hOut.trans (mul_le_mul_of_nonneg_left (show (v.N : ℝ) ≤ w.N by exact_mod_cast hno) (by norm_num))
    have hRightT : ((g-1 : ℕ) : ℝ)/(w.N-1 : ℕ) ≤ 4/(a.r : ℝ) := by
      have hsub : 0 < w.N-1 := by omega
      apply (div_le_div_iff₀ (by exact_mod_cast hsub) hrr).mpr
      have h₁ : ((g-1 : ℕ) : ℝ)*(a.r : ℝ) ≤ (g : ℝ)*(a.r : ℝ) := by
        gcongr
        exact_mod_cast Nat.sub_le g 1
      have h₂ : (v.N : ℝ) ≤ (w.N : ℝ) := by exact_mod_cast hno
      rw [Nat.cast_sub (by omega : 1 ≤ w.N),Nat.cast_one]
      have h₃ : (2 : ℝ) ≤ w.N := by exact_mod_cast hW₂
      linarith only [h₁,h₂,h₃,hOut]
    have hu : (u : ℝ) ≤ δ/6*(a.r : ℝ) := by
      simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hB
    have hδu : (u : ℝ)*(5/(a.r : ℝ)) ≤ δ := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hrr).mpr
      linarith only [hu,mul_nonneg hδ.le hrr.le]
    have hSum (t : ℝ) (ht : t ≤ 4/(a.r : ℝ)) :
        (u : ℝ)*(t+(K i : ℝ)/v.m) ≤ δ :=
      (mul_le_mul_of_nonneg_left ((add_le_add ht hLeft).trans_eq (by ring)) (Nat.cast_nonneg _)).trans hδu
    refine ⟨?_,?_⟩
    · have hne' : ((((⟨m,K i⟩ : Split a).rank ((K i : ℤ)-K i)).filter fun X =>
          Disjoint X (initialSegment a.n (m+u) \ initialSegment a.n m))).Nonempty := by
        rw [sub_self]
        exact hne
      have HH := rank_density_move_error m (K i) u (K i) g hm hwm
        (by change 1 < a.n-m at hW₂; omega) hkl (s.family i) hne'
      rw [← Nat.cast_add (R := ℝ) m u] at HH
      change |(w.p (s.family i) ((K i : ℤ)-K i))-(v.p (s.family i) ((K i : ℤ)-K i))| ≤
        (u : ℝ)*((g : ℝ)/w.N+(K i : ℝ)/v.m) at HH
      rw [sub_self] at HH
      exact HH.trans (hSum _ (hRight.trans (div_le_div_of_nonneg_right (by norm_num) hrr.le)))
    · intro x hx
      have HH := tagged_rank_move_error m (K i) u (K i) (g-1) hm hw
        (by rw [hg']; exact hvg) hW₂ hwm (by rw [hg']; exact hkl) x hx (s.family i)
      simp only [Int.sub_self] at HH
      exact HH.trans (hSum _ hRightT)
  have hDiff : Tendsto (fun i => (p i).p (s.family i) 0-(q i).p (s.family i) 0) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hEst (ε/2) (by positivity)] with i Hi
    rw [Real.dist_eq,sub_zero]
    exact Hi.1.trans_lt (by linarith)
  refine ⟨?_,?_⟩
  · change Tendsto (fun i => (p i).p (s.family i) 0) atTop (𝓝 1) at hp
    have H := hp.sub hDiff
    simpa only [sub_sub_cancel,sub_zero] using H
  · filter_upwards [hEst (ε/2) (by positivity),h.1,
        shifted_rank_populations c₁ hc₁ s K moved h hmov] with i hE hBase hPop
    intro x hx
    have hcut : (p i).m ≤ (s.params i).n := by
      have H := hPop.2.1
      change (s.params i).d+((p i).m+moved i) ≤ (s.params i).n at H
      omega
    have hFirst := bad_outside_initial_segment (p i) (s.family i) hBase.2.2.2.2.1 hcut ε
    dsimp only at hFirst
    have hOld : ε ≤ rankLink (p i) (s.family i) 0 x := by
      by_contra! hlt
      have hOutside : x ∈ (initialSegment (s.params i).n (p i).m)ᶜ := by
        refine mem_compl.mpr (fun h => ?_)
        have H := mem_initialSegment.mp h
        change (p i).m + moved i ≤ x.val at hx
        omega
      have hBad : x ∈ badOutside (p i) (s.family i) ε := mem_filter.mpr ⟨hOutside,hlt⟩
      rw [hFirst] at hBad
      exact (not_lt.mpr hx) (mem_initialSegment.mp (mem_sdiff.mp hBad).1)
    linarith only [hOld,(le_abs_self _).trans (hE.2 x hx)]

end WindowRanks
