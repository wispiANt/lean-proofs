module

public import Joined.WindowMerge.GrowingLoss

@[expose] public section

namespace WindowMerge

private theorem free_budget_step (x y G a : ℝ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hxy : x ≤ y+1) (hyx : y ≤ x+1) (hG : 0 ≤ G) :
    10*G*x*(a-x^(-2/5:ℝ))+10*G*y*(a-y^(-2/5:ℝ))+G*(x+y)*(x+y)^(-2/5:ℝ) ≤
      10*G*(x+y)*(a-(x+y)^(-2/5:ℝ)) := by
  have hpow : (11/10:ℝ) ≤ (3/2:ℝ)^(2/5:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num : (0:ℝ) ≤ 11/10)
      (by positivity : 0 ≤ (3/2:ℝ)^(2/5:ℝ)) (by norm_num : (0:ℝ) < 5)).mp
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3/2)]
    norm_num [show (2/5:ℝ)*5=2 by norm_num, Real.rpow_natCast]
  have hs (z : ℝ) (hz : 2 ≤ z) (hle : 3/2*z ≤ x+y) :
      G*z*(11/10*(x+y)^(-2/5:ℝ)) ≤ G*z*z^(-2/5:ℝ) := by
    have hz' : 0 < z := by linarith
    have hn : 0 < x+y := by linarith
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_
    rw [show (-2/5:ℝ) = -(2/5) by ring,Real.rpow_neg hn.le,Real.rpow_neg hz'.le,
      ← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),
      ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/2) hz'.le]
    exact Real.rpow_le_rpow (by positivity) hle (by norm_num)
  linarith only [hs x hx (by linarith),hs y hy (by linarith)]

private theorem free_gain_step (x y G K C τ X Y : ℝ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hC : 0 ≤ C) (ht : 0 ≤ τ) (hK : 0 ≤ K) (hG : G = 2*C*τ*K)
    (hX : X ≤ K*x^(8/5:ℝ)) (hY : Y ≤ K*y^(8/5:ℝ)) :
    C*τ/(x+y)*(X+Y) ≤ G*(x+y)*(x+y)^(-2/5:ℝ) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hn : 0 < x+y := by positivity
  have h (z : ℝ) (hz : 0 ≤ z) (hle : z ≤ x+y) : K*z^(8/5:ℝ) ≤ K*(x+y)^(8/5:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz hle (by norm_num)) hK
  refine (mul_le_mul_of_nonneg_left (add_le_add (hX.trans (h x hx'.le (by linarith)))
    (hY.trans (h y hy'.le (by linarith)))) (by positivity : 0 ≤ C*τ/(x+y))).trans_eq ?_
  rw [hG,show (8/5:ℝ) = 2+(-2/5) by norm_num,Real.rpow_add hn,Real.rpow_two]
  field_simp
  <;> ring

set_option maxHeartbeats 1200000 in
theorem free_balanced_tree_realization (A threshold depth r : ℕ) (tree : MergeShape)
    (hA : 4 ≤ A) (hbal : tree.IsBalanced A) (hrows : tree.rows ≤ r)
    (hstop : r < 2^depth*(threshold-1)+1)
    (base R L C τ : ℝ) (hb : 0 ≤ base) (hR : 1 ≤ R) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (Valid : MergeShape → ℝ → ℝ → ℝ → Prop)
    (hleaf : ∀ e, A ≤ e+1 → e+1 ≤ r → ∃ U m, Valid (.leaf e) U m 0 ∧
      U ≤ base * (.leaf e : MergeShape).rows) :
    let K := R^depth*(base+302*L)
    let G := 2*C*τ*K
    (∀ x y, let t := MergeShape.split x y
      let n : ℝ := t.rows
      t.IsBalanced A → t.rows ≤ r →
      ∀ X mx bx Y my by', Valid x X mx bx → Valid y Y my by' →
      X ≤ K*(x.rows:ℝ)^(8/5:ℝ) → Y ≤ K*(y.rows:ℝ)^(8/5:ℝ) →
      ∃ s : ℝ, |s-mx-my| ≤ C*τ/n*(X+Y) ∧
        (∃ U m, Valid t U m (bx+by'+|s-mx-my|) ∧ |m-s| ≤ 1 ∧
          U ≤ (3/2)*R^(if threshold ≤ t.rows then 1 else 0 : ℕ)*(X+Y)+L*n^(8/5:ℝ))) →
    ∃ U m budget, Valid tree U m budget ∧ U ≤ K*(tree.rows:ℝ)^(8/5:ℝ) ∧
      budget ≤ 10*G*(tree.rows:ℝ)*(A:ℝ)^(-2/5:ℝ) := by
  intro K G hstep
  let exc := fun t : MergeShape => decide (threshold ≤ t.rows)
  let B := base+302*L
  have hB : 0 ≤ B := by unfold B; positivity
  have hR' : 0 < R := by linarith
  have hK : 0 ≤ K := by unfold K; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  let a := (A:ℝ)^(-2/5:ℝ)
  let n := fun t : MergeShape => (t.rows:ℝ)
  let strong := fun (t : MergeShape) (U : ℝ) =>
    U ≤ R^(t.exceptionalDepth exc)*(B*n t*(n t-1)^(3/5:ℝ))
  have weak (t : MergeShape) (ht : t.IsBalanced A) (hr : t.rows ≤ r)
      (hn : 4 ≤ n t) {U : ℝ} (hs : strong t U) : U ≤ K*n t^(8/5:ℝ) := by
    have hd : t.exceptionalDepth exc ≤ depth := balanced_exceptional_depth_le t ht hr hstop
    have hn' : 0 < n t := by linarith
    have he : n t^(8/5:ℝ) = n t*n t^(3/5:ℝ) := by
      rw [show (8/5:ℝ)=1+3/5 by norm_num,Real.rpow_add hn',Real.rpow_one]
    rw [he,show K = R^depth*B from rfl,mul_assoc,← mul_assoc B]
    exact LE.le.trans hs (mul_le_mul (pow_le_pow_right₀ hR hd)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
        (by positivity)) (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)) (by positivity))
  have aux (t : MergeShape) (ht : t.IsBalanced A) (hr : t.rows ≤ r) :
      ∃ U m budget, Valid t U m budget ∧ 4 ≤ n t ∧ strong t U ∧
      budget ≤ 10*G*n t*(a-(n t)^(-2/5:ℝ)) := by
    induction t with
    | leaf j =>
      let t := MergeShape.leaf j
      have hn : (A:ℝ) ≤ n t := by unfold n; exact_mod_cast (show A ≤ t.rows from ht)
      have ha : (4:ℝ) ≤ A := by exact_mod_cast hA
      have hn' : 4 ≤ n t := ha.trans hn
      obtain ⟨U,m,hv,h₁⟩ := hleaf j ht hr
      change U ≤ base*n t at h₁
      refine ⟨U,m,0,hv,hn',?_,?_⟩
      · change U ≤ R^0*(B*n t*(n t-1)^(3/5:ℝ))
        rw [pow_zero,one_mul]
        have hn₀ : 0 ≤ n t := by linarith
        exact (h₁.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith : base ≤ B) hn₀)).trans
          (le_mul_of_one_le_right (by positivity)
            (Real.one_le_rpow (by linarith) (by norm_num)))
      · change 0 ≤ 10*G*n t*(a-(n t)^(-2/5:ℝ))
        exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sub_nonneg.mpr
          (Real.rpow_le_rpow_of_nonpos (by linarith) hn (by norm_num)))
    | split x y ix iy =>
      let t := MergeShape.split x y
      have he : n t = n x+n y := Nat.cast_add _ _
      have hr' : x.rows+y.rows ≤ r := hr
      obtain ⟨hxy,hyx,hx,hy⟩ := ht
      have hxy' : n x ≤ n y+1 := by unfold n; exact_mod_cast hxy
      have hyx' : n y ≤ n x+1 := by unfold n; exact_mod_cast hyx
      obtain ⟨X,mx,bx,hvx,hnx,hux,hbx⟩ := ix hx (by omega)
      obtain ⟨Y,my,by',hvy,hny,huy,hby⟩ := iy hy (by omega)
      have hn : 4 ≤ n t := by linarith
      obtain ⟨s,hg,hs⟩ := hstep x y ⟨hxy,hyx,hx,hy⟩ hr X mx bx Y my by' hvx hvy
        (weak x hx (by omega) hnx hux) (weak y hy (by omega) hny huy)
      let cost := |s-mx-my|
      let budget := bx+by'+cost
      have hcost : cost ≤ G*n t*(n t)^(-2/5:ℝ) := by
        change cost ≤ C*τ/n t*(X+Y) at hg
        rw [he] at hg ⊢
        exact hg.trans (free_gain_step _ _ G K C τ _ _ (by linarith) (by linarith)
          hC hτ hK rfl (weak x hx (by omega) hnx hux) (weak y hy (by omega) hny huy))
      have hbudget : budget ≤ 10*G*n t*(a-(n t)^(-2/5:ℝ)) := by
        change bx+by'+cost ≤ _
        rw [he] at hcost ⊢
        exact (add_le_add (add_le_add hbx hby) hcost).trans
          (free_budget_step _ _ G a (by linarith) (by linarith) hxy' hyx' hG)
      obtain ⟨U,m,hv,hm',hu⟩ := hs
      refine ⟨U,m,budget,hv,hn,?_,hbudget⟩
      · let j := max (x.exceptionalDepth exc) (y.exceptionalDepth exc)
        let k : ℕ := if threshold ≤ t.rows then 1 else 0
        have hd : t.exceptionalDepth exc = j+k := by
          change j+(if decide (threshold ≤ t.rows) then 1 else 0) = j+k
          simp [k]
        have hmul (z : MergeShape) (hz : 4 ≤ n z) {W : ℝ} (hu : strong z W) (hj : z.exceptionalDepth exc ≤ j) :
            W ≤ R^j*(B*n z*(n z-1)^(3/5:ℝ)) := by
          have hz' : 0 < n z := by linarith
          have hz'' : 0 < n z-1 := by linarith
          exact LE.le.trans hu (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hj) (by positivity))
        have hsum := add_le_add (hmul x hnx hux (le_max_left _ _)) (hmul y hny huy (le_max_right _ _))
        have h₀ := growing_loss_step (n x) (n y) B L (by linarith) (by linarith) hxy' hyx' hL
          (by unfold B; linarith)
        change U ≤ (3/2)*R^k*(X+Y)+L*(n t)^(8/5:ℝ) at hu
        change U ≤ R^(t.exceptionalDepth exc)*(B*n t*(n t-1)^(3/5:ℝ))
        rw [hd,he]
        rw [he] at hu
        have hnx₀ : 0 < n x := by linarith
        have hny₀ : 0 < n y := by linarith
        refine hu.trans ((add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (3/2)*R^k))
          (le_mul_of_one_le_left (by positivity : 0 ≤ L*(n x+n y)^(8/5:ℝ)) (one_le_pow₀ (n := j+k) hR))).trans ?_)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₀ (pow_nonneg hR'.le (j+k)))
        rw [pow_add]
        ring
  obtain ⟨U,m,budget,hv,hn,hs,hb'⟩ := aux tree hbal hrows
  have hn' : 0 < n tree := by linarith
  have hbud : budget ≤ 10*G*n tree*a :=
    hb'.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  refine ⟨U,m,budget,hv,weak tree hbal hrows hn hs,hbud⟩
theorem free_canonical_tree_realization (A r : ℕ) (tree : MergeShape)
    (hA : 4 ≤ A) (hr : 41943040 ≤ r) (hbal : tree.IsBalanced A) (hrows : 5*tree.rows ≤ 3*r)
    (base C τ : ℝ) (hb : 0 ≤ base) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (Valid : MergeShape → ℝ → ℝ → ℝ → Prop)
    (hleaf : ∀ e, A ≤ e+1 → 5*(e+1) ≤ 3*r → ∃ U m, Valid (.leaf e) U m 0 ∧
      U ≤ base * (.leaf e : MergeShape).rows) :
    let K := (65:ℝ)^25*(base+302*50000001)
    let G := 2*C*τ*K
    (∀ x y, let t := MergeShape.split x y
      let n : ℝ := t.rows
      let extra := if (r:ℝ) ≤ 10485760*n then (64:ℝ) else 0
      t.IsBalanced A → 5*t.rows ≤ 3*r →
      ∀ X mx bx Y my by', Valid x X mx bx → Valid y Y my by' →
      X ≤ K*(x.rows:ℝ)^(8/5:ℝ) → Y ≤ K*(y.rows:ℝ)^(8/5:ℝ) →
      ∃ s : ℝ, |s-mx-my| ≤ C*τ/n*(X+Y) ∧
        (∃ U m, Valid t U m (bx+by'+|s-mx-my|) ∧ |m-s| ≤ 1 ∧
          U ≤ (3/2)*(1+extra)*(X+Y)+50000001*n^(8/5:ℝ))) →
    ∃ U m budget, Valid tree U m budget ∧ U ≤ K*(tree.rows:ℝ)^(8/5:ℝ) ∧
      budget ≤ 10*G*(tree.rows:ℝ)*(A:ℝ)^(-2/5:ℝ) := by
  intro K G step
  let threshold := (r+10485759)/10485760
  have hstop : 3*r/5 < 2^25*(threshold-1)+1 := by
    unfold threshold
    norm_num
    omega
  refine free_balanced_tree_realization A threshold 25 (3*r/5) tree hA hbal (by omega)
    hstop base 65 50000001 C τ hb (by norm_num) (by norm_num) hC hτ Valid
    (fun e he he' => hleaf e he (by omega)) ?_
  intro x y t n ht htr X mx bx Y my by' hvx hvy hx hy
  have he : threshold ≤ t.rows ↔ (r:ℝ) ≤ 10485760*n := by
    change threshold ≤ t.rows ↔ (r:ℝ) ≤ 10485760*(t.rows:ℝ)
    rw [show ((10485760:ℝ)*(t.rows:ℝ)) = ((10485760*t.rows:ℕ):ℝ) by push_cast; rfl,
      Nat.cast_le]
    unfold threshold
    omega
  have hfactor : (65:ℝ)^(if threshold ≤ t.rows then 1 else 0 : ℕ) =
      1+(if (r:ℝ) ≤ 10485760*n then (64:ℝ) else 0) := by
    rw [if_congr he rfl rfl]
    split <;> norm_num
  rw [hfactor]
  exact step x y ht (by change 5*t.rows ≤ 3*r; omega) X mx bx Y my by' hvx hvy hx hy

end WindowMerge
