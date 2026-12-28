module

public import Joined.Location.AuxiliaryAtoms
public import Joined.Location.LocationAuxiliaryCoarse
public import Joined.Location.PrecisionConditionalSigns
public import Joined.Location.RankDiscrepancySum

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

set_option maxHeartbeats 850000 in
/-- A weighted auxiliary rank moment uses the conditional sign moment
and one Cauchy--Schwarz error for substituting its threshold. -/
theorem precision_rank_error_triangle {a : Parameters} (b : Split a) (hd : a.d ≤ a.n)
    (J : Finset ℤ) (g H : Test a.n) (I : ℤ → ℝ)
    (hRange : ∀ X ∈ slice a.n a.d, |g X-H X| ≤ 1) :
    let Q := ∑ j ∈ J,b.W j*(j:ℝ)^2
    (∑ j ∈ J,b.W j*|(j:ℝ)| * |rankTestMean b g j-I j|) ≤
      (∑ j ∈ J,b.W j*|(j:ℝ)| *rankTestMean b (fun X => |H X-I j|) j)+
      √(Q*testDistance a.d g H) := by
  classical
  intro Q
  let S := rankSupport b ∪ J
  let w (j : ℤ) := if j ∈ J then |(j:ℝ)| else 0
  have hS (X : Row a.n) (hX : X ∈ slice a.n a.d) : b.offset X ∈ S :=
    mem_union_left _ (rank_offset_mem_support b X hX)
  have hW (j : ℤ) : 0 ≤ w j := by unfold w; split <;> positivity
  have hJ : J ⊆ S := subset_union_right
  have hTriangle := rank_weighted_disagreement b g S hS I w (fun j _ => hW j)
  have hReduce : (∑ j ∈ S,b.W j*w j*|rankTestMean b g j-I j|) =
      ∑ j ∈ J,b.W j*|(j:ℝ)| * |rankTestMean b g j-I j| := by
    rw [← sum_sdiff hJ]
    have hzero : (∑ j ∈ S \ J,b.W j*w j*|rankTestMean b g j-I j|) = 0 :=
      sum_eq_zero (fun j hj => by simp only [w,ite_eq_right (mem_sdiff.mp hj).2,mul_zero,zero_mul])
    rw [hzero,zero_add]
    exact sum_congr rfl fun j hj => by simp only [w,ite_eq_left hj]
  rw [hReduce] at hTriangle
  let S₀ := (univ : Row a.n)
  have hCard : a.d ≤ S₀.card := by simpa only [S₀,card_univ,Fintype.card_fin] using hd
  have h := weighted_disagreement_of_threshold S₀ a.d hCard g H
    (fun X => I (b.offset X)) (fun X => w (b.offset X))
    (fun X _ hX => hRange X (mem_slice.mpr hX)) (fun X _ _ => hW (b.offset X))
  have hMean (F : Test a.n) : smean S₀ a.d F = expectation (slice a.n a.d) F := by
    simp only [S₀,smean_eq,expectation,slice,card_powersetCard,card_univ,Fintype.card_fin]
  have hSquare : smean S₀ a.d (fun X => (w (b.offset X))^2) = Q := by
    rw [hMean]
    rw [← rank_weighted_sum b S hS (fun j => (w j)^2),← sum_sdiff hJ]
    have hz : (∑ j ∈ S \ J,b.W j*(w j)^2) = 0 := sum_eq_zero (fun j hj => by
      simp only [w,ite_eq_right (mem_sdiff.mp hj).2,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero])
    rw [hz,zero_add]
    exact sum_congr rfl fun j hj => by simp only [w,ite_eq_left hj,sq_abs]
  have hSign : smean S₀ a.d (fun X => w (b.offset X)*|H X-I (b.offset X)|) =
      ∑ j ∈ J,b.W j*|(j:ℝ)| *rankTestMean b (fun X => |H X-I j|) j := by
    rw [hMean]
    rw [← rank_test_mean_total b _ S hS,← sum_sdiff hJ]
    have hTerm (j : ℤ) : rankTestMean b (fun X => w (b.offset X)*|H X-I (b.offset X)|) j =
        w j*rankTestMean b (fun X => |H X-I j|) j := by
      unfold rankTestMean expectation
      rw [← mul_div_assoc,mul_sum]
      congr 1
      exact sum_congr rfl fun X hX => by
        change w (b.offset X)*|H X-I (b.offset X)| = _
        rw [(mem_filter.mp hX).2]
    simp only [hTerm]
    rw [sum_eq_zero (fun j hj => by simp only [w,ite_eq_right (mem_sdiff.mp hj).2,zero_mul,mul_zero]),zero_add]
    exact sum_congr rfl fun j hj => by rw [show w j = |(j:ℝ)| from ite_eq_left hj, mul_assoc]
  rw [hSign,hSquare,hMean,hMean] at h
  exact hTriangle.trans h

/-- The conditional Bernstein estimate and atom upper bound yield the
first moment of the auxiliary threshold's rank disagreement. -/
theorem location_auxiliary_sign_moment {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K)
    (hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ 2)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (B : ℝ) (hB : 0 < B)
    (hv : ∀ᶠ i in atTop, let a := s.params i
      let b' := Split.pure (auxiliaryParameters a (h i)) (K i)
      (∑ x,v i x) = 0 ∧ maxAbs (v i) ≤ B/b'.P ∧
      (1/2:ℝ)/b'.P ≤ precisionPartSlope b'.m (v i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, let a := s.params i
      let b := Split.pure (auxiliaryParameters a (h i)) (K i)
      let V := precisionPartVariance b.m a.r (v i)
      (∑ j ∈ rankBand (locationBandRadius (K i)), b.W j*|(j:ℝ)| *
        rankTestMean b (fun X => |halfspaceScore (v i) X-precisionRankCut j|) j) ≤
      C*b.P*(V+1/(K i:ℝ)) := by
  classical
  let c := min ((1/2:ℝ)^2/64) ((1/2:ℝ)/(16*(2*B)))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨A,hA,hAtoms⟩ := auxiliary_rank_atom_bound hs hCase hLoc 2 hh
  let C := 27*A+8*A*(8/c+8/c^2)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hAtoms,location_precision_conditional_sign hs hCase hLoc hh v B hB hv,
    (location_rank_tendsto hs hCase hLoc).eventually_gt_atTop 0] with i hAt hSign hK
  intro a b V
  let P := b.P
  let T := rankBand (locationBandRadius (K i))
  let S := T.filter (fun j : ℤ => 4 ≤ |j|)
  let e (j : ℤ) := rankTestMean b (fun X => |halfspaceScore (v i) X-precisionRankCut j|) j
  let Q := 4*V+1/(K i:ℝ)
  have hP : 0 < P := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hPk : P^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK' : (0:ℝ) < K i := by exact_mod_cast hK
  have hV : 0 ≤ V := precision_part_variance_nonneg _ _ _ (Nat.cast_nonneg _)
  have hQ : 0 < Q := add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hV) (div_pos zero_lt_one hK')
  have hE (j : ℤ) : e j ≤ 1 := by
    have h := rank_test_mean_range b (fun X => |halfspaceScore (v i) X-precisionRankCut j|) j
      (by intro X _; unfold halfspaceScore precisionRankCut; split <;> split <;> norm_num)
    exact h.2
  have hAt' j : 0 ≤ b.W j ∧ b.W j ≤ A/P := ⟨by unfold Split.W; positivity,hAt j⟩
  have hR : ∑ j ∈ S,b.W j*(j.natAbs:ℝ)*e j ≤ 2*(A/P)*4*(2*(P^2*Q)/c+8/c^2) := by
    apply _root_.Location.rank_discrepancy_moment S (locationBandRadius (K i)) b.W e c (P^2*Q) (A/P) 4
      hc (by positivity) (div_nonneg hA.le hP.le) (by norm_num)
    · intro j hj
      have h : |j| ≤ locationBandRadius (K i) := abs_le.mpr (mem_Icc.mp (mem_filter.mp hj).1)
      exact_mod_cast (Int.natCast_natAbs j ▸ h)
    · exact fun j _ => hAt' j
    · intro j hj
      have hJ : |j| ≤ locationBandRadius (K i) := abs_le.mpr (mem_Icc.mp (mem_filter.mp hj).1)
      have hh := hSign j hJ (mem_filter.mp hj).2
      rw [show (j.natAbs:ℝ) = |(j:ℝ)| by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]]
      exact hh
  have hSmall : ∑ j ∈ T \ S,b.W j*|(j:ℝ)| *e j ≤ 27*A/P := by
    have hLT (j : ℤ) (hj : j ∈ T \ S) : |j| ≤ 3 := by
      obtain ⟨hT,hS⟩ := mem_sdiff.mp hj
      have h : ¬4 ≤ |j| := fun h => hS (mem_filter.mpr ⟨hT,h⟩)
      omega
    have hC : (T \ S).card ≤ 9 := by
      have hh : T \ S ⊆ Icc (-4:ℤ) 4 := by
        intro j hj
        have hp := abs_le.mp (hLT j hj)
        exact mem_Icc.mpr (by omega)
      exact (card_le_card hh).trans_eq (by norm_num [Int.card_Icc])
    calc
      _ ≤ ∑ _ ∈ T \ S,(A/P)*3 := by
        apply sum_le_sum
        intro j hj
        have hj' : |(j:ℝ)| ≤ 3 := by exact_mod_cast hLT j hj
        refine (mul_le_of_le_one_right (mul_nonneg (hAt' j).1 (abs_nonneg _)) (hE j)).trans
          (mul_le_mul (hAt' j).2 hj' (abs_nonneg _) (div_nonneg hA.le hP.le))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have h := mul_le_mul_of_nonneg_right (show ((T \ S).card:ℝ) ≤ 9 by exact_mod_cast hC)
          (show 0 ≤ (A/P)*3 by positivity)
        exact h.trans_eq (by ring)
  change (∑ j ∈ T,b.W j*|(j:ℝ)| * e j) ≤ C*P*(V+1/(K i:ℝ))
  rw [← sum_sdiff (filter_subset _ _ : S ⊆ T)]
  have hR' : ∑ j ∈ S,b.W j*|(j:ℝ)| * e j ≤ 2*(A/P)*4*(2*(P^2*Q)/c+8/c^2) := by
    simpa only [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] using hR
  have hCoeff : 27*A/P+2*(A/P)*4*(2*(P^2*Q)/c+8/c^2) ≤ C*P*(V+1/(K i:ℝ)) := by
    have hrec : 1/P = P*(1/(K i:ℝ)) := by rw [← hPk]; field_simp
    have hScale : 2*(A/P)*4*(2*(P^2*Q)/c+8/c^2) =
        8*A*P*(2*Q/c+(8/c^2)/(K i:ℝ)) := by
      rw [← hPk]
      field_simp
      ring
    let U := V+1/(K i:ℝ)
    have hInv : 1/(K i:ℝ) ≤ U := le_add_of_nonneg_left hV
    have hQb : Q ≤ 4*U := by unfold Q U; linarith only [show 0 ≤ 1/(K i:ℝ) by positivity]
    have h1 : 2*Q/c ≤ (8/c)*U := calc
      _ = Q*(2/c) := by ring
      _ ≤ (4*U)*(2/c) := mul_le_mul_of_nonneg_right hQb (by positivity)
      _ = _ := by ring
    have h2 : (8/c^2)/(K i:ℝ) ≤ (8/c^2)*U := by
      rw [div_eq_mul_inv,← one_div]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    rw [hScale,show 27*A/P = 27*A*(1/P) by ring,hrec]
    calc
      _ ≤ 27*A*(P*U)+8*A*P*((8/c)*U+(8/c^2)*U) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv hP.le) (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))
      _ = _ := by unfold C U; ring
  exact (add_le_add hSmall hR').trans hCoeff

end Window.Location
