module

public import Duchi.Windows
public import Duchi.Rational

@[expose] public section

/-! Use rationally parametrized unit vectors at spacing δ. An upper bound
on the product comes from multiplying one-edge bounds. The distinct path
gives a lower bound. Choose δ by continuity only after fixing m and n. -/

noncomputable section
namespace Duchi
open Equiv Finset Filter Topology
open scoped RealInnerProductSpace
variable {n m : ℕ} {δ : ℝ}

def grid (n : ℕ) (δ : ℝ) (i : Fin n) := circle (δ*i.val)
def den (n : ℕ) (δ : ℝ) := (1+(δ*n)^2)^2
def denom (n m : ℕ) (δ : ℝ) := den n δ + 2*δ^2*(9*m)
def gridWeight (δ : ℝ) := weight (grid n δ) (fun _ => 1)
def gridFamily (n : ℕ) (δ : ℝ) := blocks (grid n δ) (fun _ => 1)

lemma den_pos (n : ℕ) (δ : ℝ) : 0 < den n δ := by unfold den; positivity

lemma edgeBound (dp : 0 < δ) (ds : δ*n < 1/2) (i j : Fin n) :
    |⟪grid n δ i,grid n δ j⟫| * (den n δ + 2*δ^2*jump i.val j.val) ≤ den n δ := by
  let x := δ*i.val
  let y := δ*j.val
  let p := (1+x^2)*(1+y^2)
  have a : x ≤ δ*n := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le) dp.le
  have b : y ≤ δ*n := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr j.isLt.le) dp.le
  have xp : 0 ≤ x := by unfold x; positivity
  have yp : 0 ≤ y := by unfold y; positivity
  have pp : 1 ≤ p := by unfold p; nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have pl : p ≤ den n δ := by
    unfold den p
    rw [sq (1+_)]
    gcongr
  have pe : 0 < p := by linarith
  let r := 2*(x-y)^2/p
  have rp : 0 ≤ r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_iff₀ pe).mpr (by
    nlinarith [show -(1/2:ℝ) ≤ x-y by linarith, show x-y ≤ 1/2 by linarith])
  have w : 2*δ^2*jump i.val j.val ≤ r*den n δ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left pl rp)
    unfold r
    rw [div_mul_cancel₀ _ pe.ne']
    unfold x y
    linarith only [mul_le_mul_of_nonneg_left (jump_le i.val j.val) (sq_nonneg δ)]
  rw [grid,grid,circleDot]
  change |1-r| * _ ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr r1)]
  linarith only [w,mul_nonneg rp (show 0 ≤ 2*δ^2*jump i.val j.val by positivity)]

lemma gridBound (dp : 0 < δ) (ds : δ*n < 1/2) (l : List (Fin n)) :
    gridWeight δ l * (den n δ + 2*δ^2*raw l) ≤ den n δ := by
  induction l with
  | nil => simp [gridWeight,weight,raw]
  | cons i l ih =>
    cases l with
    | nil => simp [gridWeight,weight,raw]
    | cons j l =>
      have p := den_pos n δ
      have h := edgeBound dp ds i j
      have wp : 0 ≤ gridWeight δ (j::l) := weight_nonneg _ _ (fun _ => zero_le_one) _
      have e := mul_le_mul h ih (mul_nonneg wp (by positivity)) p.le
      apply le_of_mul_le_mul_right _ p
      simp only [gridWeight,weight,one_mul,raw,Nat.cast_add]
      unfold gridWeight at e wp
      linarith only [e,show 0 ≤ |⟪grid n δ i,grid n δ j⟫| * weight (grid n δ) (fun _ => 1) (j::l)
        * (2*δ^2*jump i.val j.val) * (2*δ^2*raw (j::l)) by positivity]

lemma raw_le (i : Fin n) (l : List (Fin n)) : raw (i::l) ≤ 9*l.length := by
  induction l generalizing i with
  | nil => simp [raw]
  | cons j l ih =>
    rw [raw,List.length_cons]
    have h := ih j
    unfold jump
    split_ifs <;> omega

lemma gridUpper (dp : 0 < δ) (ds : δ*n < 1/2) (l : List (Fin n)) (hl : l.length = m+1) :
    score (gridFamily n δ) l ≤ 1 + (-(2*δ^2)/denom n m δ)*energy l := by
  cases l with
  | nil => simp at hl
  | cons i l =>
    simp at hl
    apply blockUpper _ _ (fun _ => unitCircle _) (fun _ => zero_le_one)
    intro σ
    let L := (i::l).map σ
    have e := gridBound dp ds L
    have r : (raw L : ℝ) ≤ 9*m := by
      exact_mod_cast (show raw L ≤ 9*m by simpa [L,hl] using raw_le (σ i) (l.map σ))
    have p := den_pos n δ
    have a : gridWeight δ L ≤ 1 := by
      apply le_of_mul_le_mul_right _ (show 0 < den n δ + 2*δ^2*raw L by positivity)
      linarith [show 0 ≤ 2*δ^2*raw L by positivity]
    have q : 0 < denom n m δ := by unfold denom; positivity
    change gridWeight δ L ≤ _
    field_simp
    unfold denom
    linarith only [e, mul_nonneg (sub_nonneg.mpr a)
      (mul_nonneg (show 0 ≤ 2*δ^2 by positivity) (sub_nonneg.mpr r)),
      mul_le_mul_of_nonneg_left (show energy (i::l) ≤ raw L from energy_le _ σ) (sq_nonneg δ)]


lemma gridLower (δ : ℝ) (f : Fin (m+1) → Fin n)
    (hf : ∀ i : Fin m, (f i.succ).val = (f i.castSucc).val + 1) :
    1 - 2*δ^2*m ≤ gridWeight δ (List.ofFn f) := by
  induction m with
  | zero => simp [List.ofFn_succ,gridWeight,weight]
  | succ m ih =>
    have t := ih (fun i => f i.succ) (fun i => hf i.succ)
    have e := hf 0
    change (f 1).val = (f 0).val + 1 at e
    have b : 1-2*δ^2 ≤ |⟪grid n δ (f 0), grid n δ (f 1)⟫| := by
      rw [grid,grid,circleDot,e,Nat.cast_add,Nat.cast_one]
      apply le_trans _ (le_abs_self _)
      apply sub_le_sub_left
      rw [show (δ*(f 0).val-δ*((f 0).val+1))^2 = δ^2 by ring]
      apply div_le_self (by positivity)
      · exact one_le_mul_of_one_le_of_one_le (by simp; positivity) (by simp; positivity)
    have r := abs_real_inner_le_norm (grid n δ (f 0)) (grid n δ (f 1))
    simp only [grid,unitCircle,mul_one] at r
    rw [List.ofFn_succ,List.ofFn_succ]
    rw [List.ofFn_succ] at t
    unfold gridWeight at *
    rw [weight,one_mul]
    push_cast
    have a := mul_le_mul_of_nonneg_left t (abs_nonneg ⟪grid n δ (f 0), grid n δ (f 1)⟫)
    change _ ≤ |⟪grid n δ (f 0), grid n δ (f 1)⟫| * _
    unfold grid at *
    linarith only [a,b,mul_le_mul_of_nonneg_right r (show 0 ≤ 2*δ^2*m by positivity)]

def path (hn : m+1 ≤ n) := List.ofFn (Fin.castLE hn)

lemma pathLower (hn : m+1 ≤ n) (δ : ℝ) :
    (Fintype.card (Perm (Fin n)) : ℝ) * (1-2*δ^2*m) ≤
      shuffle (path hn) (score (gridFamily n δ)) := by
  have t (σ : Perm (Fin n)) : 1-2*δ^2*m ≤ score (gridFamily n δ) ((path hn).map σ) := by
    have e := gridLower δ (Fin.castLE hn) (fun i => rfl)
    rw [path,List.ofFn_succ]
    rw [List.ofFn_succ] at e
    unfold gridFamily
    rw [blockInvariant (grid n δ) (fun _ => 1) (fun _ => unitCircle _) (fun _ => zero_le_one)]
    apply le_trans e
    simpa only [gridWeight,Perm.coe_one,List.map_id] using blockLower (grid n δ) (fun _ => 1)
      (fun _ => unitCircle _) (fun _ => zero_le_one) (Fin.castLE hn 0)
      (List.ofFn fun i : Fin m => Fin.castLE hn i.succ) 1
  simpa only [shuffle,sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun σ _ => t σ)

lemma chooseStep (hm : 4 ≤ m) (hn : m+1 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ δ*n < 1/2 ∧
      (m:ℝ)*n^(m+1)*denom n m δ < total n m := by
  have a : ContinuousAt (fun δ : ℝ => δ*n) 0 :=
    continuousAt_id.mul continuousAt_const
  have b : ContinuousAt (fun δ : ℝ => (m:ℝ)*n^(m+1)*denom n m δ) 0 := by
    unfold denom den
    exact continuousAt_const.mul ((continuousAt_const.add (a.pow 2) |>.pow 2).add
      ((continuousAt_const.mul (continuousAt_id.pow 2)).mul continuousAt_const))
  have u := a.eventually_lt (continuousAt_const (y := (1:ℝ)/2)) (by norm_num)
  have v := b.eventually_lt (continuousAt_const (y := total n m))
    (by simpa [denom,den] using long_gap hm hn)
  exact ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)).and
    ((u.and v).filter_mono nhdsWithin_le_nhds)).exists

theorem long_negative (hm : 4 ≤ m) (hn : m+1 ≤ n) :
    ∃ δ : ℝ, (∀ i, Proj (gridFamily n δ i)) ∧ equalRank (gridFamily n δ) ∧
      ¬ comparison (path hn) (score (gridFamily n δ)) := by
  obtain ⟨δ,dp,ds,h⟩ := chooseStep hm hn
  refine ⟨δ,projBlocks _ _ (fun _ => unitCircle _) (fun _ => Or.inr rfl), rankBlocks _ _, ?_⟩
  have e := iid_mono (m := m+1) (gridUpper dp ds)
  rw [iid_affine,mul_one] at e
  have q : 0 < denom n m δ := by unfold denom den; positivity
  have t : iid (m+1) (score (gridFamily n δ)) < n^(m+1)*(1-2*δ^2*m) := by
    apply lt_of_le_of_lt e
    unfold total at h
    field_simp
    linarith only [mul_lt_mul_of_pos_left h (sq_pos_of_pos dp)]
  unfold comparison
  rw [show (path hn).length = m+1 by simp [path],Fintype.card_fin]
  have cp : (0:ℝ) < Fintype.card (Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  exact not_le.mpr (by linarith only [mul_lt_mul_of_pos_left t cp,
    mul_le_mul_of_nonneg_left (pathLower hn δ) (show 0 ≤ (n:ℝ)^(m+1) by positivity)])

end Duchi
