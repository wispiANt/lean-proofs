module

public import FixedProof.Critical.Path
public import FixedProof.Many.Sections
public import FixedProof.Many.Bias

@[expose] public section

/-! The value `val M x` for `-1 ≤ x ≤ M` including both ends, and the radius of a family closed under subsets. -/
open Finset MEF
namespace Critical
noncomputable section
variable {q : ℝ} {M : ℕ} {x y : ℝ}

/-- `cdf` with the values 0 at `-1` and 1 at `M`. -/
def val (q : ℝ) (M : ℕ) (x : ℝ) : ℝ := if x ≤ -1 then 0 else if (M:ℝ) ≤ x then 1 else cdf q M x

theorem val_bot : val q M (-1) = 0 := by simp [val]
theorem val_top (h : (M:ℝ) ≤ x) : val q M x = 1 := by
  have : (0:ℝ) ≤ M := M.cast_nonneg
  unfold val; rw [ite_eq_right (by linarith), ite_eq_left h]
theorem val_mid (h0 : -1 < x) (h1 : x < M) : val q M x = cdf q M x := by
  unfold val; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem val_strict (hq : 0 < q) (hq1 : q < 1) : StrictMonoOn (val q M) (Set.Icc (-1) M) := by
  intro x hx y hy h
  rcases hx.1.eq_or_lt with e | hx0
  · rw [← e, val_bot]
    rcases hy.2.eq_or_lt with e' | hy1
    · rw [val_top e'.ge]; norm_num
    · rw [val_mid (by linarith) hy1]; exact cdf_pos hq hq1 (by linarith) hy1
  rw [val_mid hx0 (h.trans_le hy.2)]
  rcases hy.2.eq_or_lt with e' | hy1
  · rw [val_top e'.ge]; exact cdf_lt_one hq hq1 hx0 (h.trans_le hy.2)
  · rw [val_mid (hx0.trans h) hy1]; exact cdf_strict hq hq1 ⟨hx0,h.trans hy1⟩ ⟨hx0.trans h,hy1⟩ h

theorem val_zero (hq1 : q < 1) : val q M 0 = (1-q)^M := by
  rcases Nat.eq_zero_or_pos M with rfl | h
  · rw [val_top (by simp)]; simp
  · have : (0:ℝ) < M := by exact_mod_cast h
    rw [val_mid (by norm_num) this, cdf_zero hq1 this, Real.rpow_natCast]

theorem val_last (hq : 0 < q) (hq1 : q < 1) : val q (M+1) M = 1-q^(M+1) := by
  have hM : (0:ℝ) ≤ M := M.cast_nonneg
  rw [val_mid (by linarith) (by push_cast; linarith)]
  have h : inc q ((M:ℝ)+1) 1 = (1-q^(M+1))/(M+1) := by
    unfold inc dens
    simp only [sub_self, Real.rpow_zero, mul_one, add_sub_cancel_right, Real.rpow_natCast]
    rw [integral_pow]; simp
  have hb : ProbabilityTheory.beta ((M:ℝ)+1) 1 = 1/(M+1) := by
    have g := (Real.Gamma_pos_of_pos (show (0:ℝ) < M+1 by linarith)).ne'
    unfold ProbabilityTheory.beta
    rw [Real.Gamma_add_one (show (M:ℝ)+1 ≠ 0 by linarith), Real.Gamma_one]
    field_simp
  unfold cdf reg
  push_cast
  rw [add_sub_cancel_left, h, hb]; field_simp

theorem val_pascal (hq : 0 < q) (hq1 : q < 1) (h0 : 0 ≤ x) (h1 : x ≤ M) :
    val q (M+1) x = (1-q)*val q M x + q*val q M (x-1) := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [zero_sub, val_bot, val_zero hq1, val_zero hq1, pow_succ]; ring
  rcases h1.eq_or_lt with rfl | h1
  · obtain ⟨m,rfl⟩ : ∃ m, M = m+1 := Nat.exists_eq_add_one.mpr (by exact_mod_cast h0)
    rw [val_last hq hq1, val_top le_rfl]
    push_cast
    rw [add_sub_cancel_right, val_last hq hq1]; ring
  · rw [val_mid (by linarith) (by push_cast; linarith), val_mid (by linarith) h1, val_mid (by linarith) (by linarith)]
    push_cast
    exact cdf_pascal hq hq1 h0 h1

/-- The measure of a family of sets, with probability `q` for each label. -/
def nu (q : ℝ) {n : ℕ} (G : Family n) : ℝ := (1-q)^n * weight (q/(1-q)) G

variable {n : ℕ} {G H : Family n}

theorem nu_split (hq1 : q < 1) (G : Family (n+1)) : nu q G = (1-q)*nu q (absent G) + q*nu q (present G) := by
  have : 1-q ≠ 0 := by linarith
  unfold nu; rw [section_weight, pow_succ]; field_simp

theorem nu_mono (hq : 0 < q) (hq1 : q < 1) (h : G ⊆ H) : nu q G ≤ nu q H := by
  have : 0 < 1-q := by linarith
  unfold nu weight
  gcongr

theorem nu_eq (hq : 0 < q) (hq1 : q < 1) (h : G ⊆ H) (he : nu q G = nu q H) : G = H := by
  have : 0 < 1-q := by linarith
  by_contra hne
  obtain ⟨X,hX,hn⟩ := exists_of_ssubset (h.ssubset_of_ne hne)
  have : nu q G < nu q H := by
    unfold nu weight
    gcongr
    exact sum_lt_sum_of_subset h hX hn (by positivity) fun _ _ _ => by positivity
  linarith

theorem nu_pos (hq : 0 < q) (hq1 : q < 1) (h : G.Nonempty) : 0 < nu q G := by
  have : 0 < 1-q := by linarith
  unfold nu weight
  exact mul_pos (by positivity) (sum_pos (fun _ _ => by positivity) h)

theorem nu_empty : nu q (∅ : Family n) = 0 := by simp [nu, weight]

theorem nu_point : nu q ({∅} : Family n) = (1-q)^n := by simp [nu, weight]

theorem nu_univ (hq1 : q < 1) : nu q (univ : Family n) = 1 := by
  have h : 1-q ≠ 0 := by linarith
  have := weight_ball (q/(1-q)) (∅ : PointSet n) 0
  have e : ball (∅ : PointSet n) 0 = univ := by ext; simp
  rw [e] at this
  unfold nu
  rw [this]
  simp only [Finset.card_empty, tsub_zero, S, zero_add, range_one, sum_singleton, Nat.choose_self, Nat.cast_one, pow_zero, mul_one]
  rw [← mul_pow]; field_simp; simp

theorem nu_top (hq1 : q < 1) : nu q (univ.erase univ : Family n) = 1-q^n := by
  have h : 1-q ≠ 0 := by linarith
  have := add_sum_erase univ (fun X : PointSet n => (q/(1-q))^X.card) (Finset.mem_univ univ)
  rw [← nu_univ hq1 (n := n)]
  unfold nu weight
  rw [← this, mul_add, Finset.card_univ, Fintype.card_fin, div_pow]; field_simp; ring

theorem empty_mem (hd : Downward G) (h : G.Nonempty) : ∅ ∈ G := by
  obtain ⟨X,hX⟩ := h; exact hd X hX _ (Finset.empty_subset _)

/-- Each family closed under subsets has a radius. -/
theorem radius_exists (hq : 0 < q) (hq1 : q < 1) (hd : Downward G) :
    ∃ x ∈ Set.Icc (-1:ℝ) n, val q n x = nu q G ∧ (G.Nonempty → 0 ≤ x) ∧ (G ≠ univ → x ≤ n-1) := by
  have n0 : (0:ℝ) ≤ n := n.cast_nonneg
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact ⟨-1,⟨le_rfl,by linarith⟩,by rw [val_bot,nu_empty],by simp,fun _ => by linarith⟩
  by_cases hu : G = univ
  · exact ⟨n,⟨by linarith,le_rfl⟩,by rw [val_top le_rfl,hu,nu_univ hq1],fun _ => n0,fun h => absurd hu h⟩
  have npos : n ≠ 0 := by
    rintro rfl
    apply hu
    refine Finset.eq_univ_iff_forall.mpr fun X => ?_
    rw [Subsingleton.elim X ∅]; exact empty_mem hd hne
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero npos
  have m0 : (0:ℝ) ≤ m := m.cast_nonneg
  have low : val q (m+1) 0 ≤ nu q G := by
    rw [val_zero hq1, ← nu_point]
    exact nu_mono hq hq1 (Finset.singleton_subset_iff.mpr (empty_mem hd hne))
  have high : nu q G ≤ val q (m+1) m := by
    rw [val_last hq hq1, ← nu_top hq1]
    refine nu_mono hq hq1 fun X hX => Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    exact hu (Finset.eq_univ_iff_forall.mpr fun Y => hd _ hX _ (Finset.subset_univ _))
  rw [val_mid (by norm_num) (by push_cast; linarith)] at low
  rw [val_mid (by linarith) (by push_cast; linarith)] at high
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc m0 ((cdf_cont (M := ((m+1:ℕ):ℝ)) hq hq1).mono fun y hy =>
    ⟨by linarith [hy.1],by push_cast; linarith [hy.2]⟩) ⟨low,high⟩
  refine ⟨x,⟨by linarith [hx.1],by push_cast; linarith [hx.2]⟩,?_,fun _ => hx.1,fun _ => by push_cast; linarith [hx.2]⟩
  rw [val_mid (by linarith [hx.1]) (by push_cast; linarith [hx.2])]; exact he

/-- The radius of a family. -/
def rad (q : ℝ) (G : Family n) : ℝ :=
  open Classical in if h : ∃ x ∈ Set.Icc (-1:ℝ) n, val q n x = nu q G then h.choose else 0

theorem rad_eq (hq : 0 < q) (hq1 : q < 1) (hx : x ∈ Set.Icc (-1:ℝ) n) (h : val q n x = nu q G) : rad q G = x := by
  have ex : ∃ x ∈ Set.Icc (-1:ℝ) n, val q n x = nu q G := ⟨x,hx,h⟩
  unfold rad
  rw [dite_eq_left ex]
  exact (val_strict hq hq1).injOn ex.choose_spec.1 hx (ex.choose_spec.2.trans h.symm)

theorem rad_spec (hq : 0 < q) (hq1 : q < 1) (hd : Downward G) :
    rad q G ∈ Set.Icc (-1:ℝ) n ∧ val q n (rad q G) = nu q G ∧ (G.Nonempty → 0 ≤ rad q G) ∧ (G ≠ univ → rad q G ≤ n-1) := by
  obtain ⟨x,hx,h,h1,h2⟩ := radius_exists hq hq1 hd
  rw [rad_eq hq hq1 hx h]; exact ⟨hx,h,h1,h2⟩

theorem rad_empty (hq : 0 < q) (hq1 : q < 1) : rad q (∅ : Family n) = -1 :=
  rad_eq hq hq1 ⟨le_rfl,by linarith [show (0:ℝ) ≤ n from n.cast_nonneg]⟩ (by rw [val_bot,nu_empty])

/-- The full ball of radius `a` has value `val n a`. -/
theorem nu_ball (hq : 0 < q) (hq1 : q < 1) (n a : ℕ) : nu q (ball (univ : PointSet n) a) = val q n a := by
  induction n generalizing a with
  | zero =>
    rw [val_top (by simp), show ball (univ : PointSet 0) a = univ from
      Finset.eq_univ_iff_forall.mpr fun X => mem_ball.mpr (by rw [Subsingleton.elim X ∅]; simp), nu_univ hq1]
  | succ n ih =>
    rcases le_or_gt (n+1) a with h | h
    · rw [val_top (by exact_mod_cast h), show ball (univ : PointSet (n+1)) a = univ by
        ext X; simp; exact (card_finset_fin_le X).trans h, nu_univ hq1]
    have ea : absent (ball (univ : PointSet (n+1)) a) = ball univ a := by ext X; simp [liftSet]
    rw [nu_split hq1, ea, ih, val_pascal hq hq1 a.cast_nonneg (by exact_mod_cast (Nat.lt_succ_iff.mp h))]
    congr 2
    cases a with
    | zero =>
      have : present (ball (univ : PointSet (n+1)) 0) = ∅ := by ext X; simp [withLast]
      rw [this, nu_empty]; simp [val_bot]
    | succ a =>
      have : present (ball (univ : PointSet (n+1)) (a+1)) = ball univ a := by
        ext X; simp [withLast, card_insert_of_notMem (last_out X)]; simp [liftSet]
      rw [this, ih]; push_cast; rw [add_sub_cancel_right]
end
end Critical
