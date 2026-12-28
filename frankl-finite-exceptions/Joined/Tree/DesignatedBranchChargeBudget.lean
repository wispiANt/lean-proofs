module

public import Joined.Tree.ActualWeightedDesignatedForest
public import Joined.Tree.GroupedDepth
public import Joined.Tree.MarkedRepairMomentPoint

@[expose] public section

open WindowMerge

namespace WindowTree

/-- The depth envelope pays the centered-mean error of an indexed
completed merge at the same per-row power as the unmarked tree. -/
theorem designated_centered_branch_charge (l s : MergeShape)
    (hl : 0 < l.rows) (hs : 0 < s.rows) (hL : 2^l.height ≤ 2*l.rows) (hS : 2^s.height ≤ 2*s.rows)
    (base charge K h p : ℝ) (hb : 0 ≤ base) (hc : 0 ≤ charge) (hK : 0 < K) :
    let b := ((l.rows+s.rows : ℕ) : ℝ)
    let D := 2300000/(b*K)
    let E := 2300000*(4*(1+1/(h/2-1)))^2 * 4*(base+2*charge)/(2*(1/260 : ℝ)*K)
    let L := ((base+2*charge)*(3/2 : ℝ)^l.height-2*charge)*l.rows
    let R := ((base+2*charge)*(3/2 : ℝ)^s.height-2*charge)*s.rows
    (completedMergerMeanError D h/(2*(1/260 : ℝ)))*(L+R)+p*b ≤
      (E*b^(-83/200 : ℝ)+p)*b := by
  intro b D E L R
  have hl' : (0 : ℝ) ≤ l.rows := Nat.cast_nonneg _
  have hs' : (0 : ℝ) ≤ s.rows := Nat.cast_nonneg _
  have hb' : 0 < b := Nat.cast_pos.mpr (Nat.add_pos_left hl _)
  have hleft : (l.rows : ℝ) ≤ b := by dsimp [b]; exact_mod_cast Nat.le_add_right l.rows s.rows
  have hright : (s.rows : ℝ) ≤ b := by dsimp [b]; exact_mod_cast Nat.le_add_left s.rows l.rows
  have hlb : L ≤ 2*(base+2*charge)*b^(317/200 : ℝ) :=
    (completed_depth_moment_bound l hl hL base charge hb hc).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl' hleft (by norm_num)) (by positivity))
  have hrb : R ≤ 2*(base+2*charge)*b^(317/200 : ℝ) :=
    (completed_depth_moment_bound s hs hS base charge hb hc).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs' hright (by norm_num)) (by positivity))
  have hLR : L+R ≤ 4*(base+2*charge)*b^(317/200 : ℝ) := by linarith only [hlb,hrb]
  let C := 2300000*(4*(1+1/(h/2-1)))^2
  have he : completedMergerMeanError D h/(2*(1/260 : ℝ)) = C/(2*(1/260 : ℝ)*K*b) := by
    dsimp [completedMergerMeanError,D,C]
    ring
  rw [he]
  have hn : 0 ≤ C/(2*(1/260 : ℝ)*K*b) := by dsimp [C]; positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left hLR hn) (le_refl (p*b))).trans_eq ?_
  have hp₁ : b^(317/200 : ℝ) = b*b^(117/200 : ℝ) := by
    rw [show (317/200 : ℝ)=1+117/200 by norm_num,Real.rpow_add hb',Real.rpow_one]
  have hp₂ : b^(-83/200 : ℝ)*b = b^(117/200 : ℝ) := by
    calc
      _ = b^(-83/200 : ℝ)*b^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hb',show (-83/200 : ℝ)+1 = 117/200 by norm_num]
  rw [hp₁,add_mul,mul_assoc E,hp₂]
  change C/(2*(1/260 : ℝ)*K*b)*(4*(base+2*charge)*(b*b^(117/200 : ℝ)))+p*b =
    (C*4*(base+2*charge)/(2*(1/260 : ℝ)*K))*b^(117/200 : ℝ)+p*b
  field_simp

/-- A first completed group of size q or q+1 is charged to the same
decaying branch envelope, with its actual finite failure probability. -/
theorem designated_initial_branch_charge (q b : ℕ) (M K p : ℝ)
    (hb : 0 < b) (hb' : b ≤ q+1) (hK : 0 < K) :
    (b : ℝ)^2*(230*M^2/K)+2*b*M*p ≤
      ((230*M^2/K)*((q : ℝ)+1)^2*(b : ℝ)^(-83/200 : ℝ)+2*M*p)*b := by
  let x := (b : ℝ)
  let y := (q : ℝ)+1
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb.ne'
  have hxy : x ≤ y := by dsimp [x,y]; exact_mod_cast hb'
  have hxpos : 0 < x := by linarith
  have he : x^(-83/200 : ℝ)*x = x^(117/200 : ℝ) := by
    calc
      _ = x^(-83/200 : ℝ)*x^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hxpos,show (-83/200 : ℝ)+1 = 117/200 by norm_num]
  have hbnd : x^2 ≤ y^2*x^(117/200 : ℝ) :=
    (pow_le_pow_left₀ (by linarith) hxy 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hx (by norm_num)))
  have hm := mul_le_mul_of_nonneg_right hbnd (by positivity : 0 ≤ 230*M^2/K)
  change x^2*(230*M^2/K)+2*x*M*p ≤ ((230*M^2/K)*y^2*x^(-83/200 : ℝ)+2*M*p)*x
  rw [add_mul,mul_assoc _ (x^(-83/200 : ℝ)) x,he]
  linarith only [hm]

end WindowTree
