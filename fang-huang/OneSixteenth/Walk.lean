module
public import OneSixteenth.Trig
public import OneEighth.Products

@[expose] public section


/-! Kernel-checked linear lower bounds for `-log |cos (k π a / 3)|`. -/
namespace FangHuang
open Real

def atanSum (s : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, i, t => t / (2*i+1) + fN (t*s/1000000000) fun t' => atanSum s n (i+1) t'

/-- Lower bound for `-10^9 log (U/10^12)`. -/
def logL (U : ℕ) : ℕ :=
  if 1000000000000 ≤ U then 0 else
    fN ((1000000000000 - U) * 1000000000 / (1000000000000 + U)) fun y =>
      fN (y*y/1000000000) fun s => 2 * atanSum s 8 0 y

theorem nat_div_real (a b : ℕ) (c : ℝ) (hc : 0 < c) (hb : (b:ℝ) = c) : ((a / b : ℕ) : ℝ) ≤ a / c := by
  rw [← hb]; exact Nat.cast_div_le

theorem atanSum_le (s : ℕ) (Y : ℝ) (hY : 0 ≤ Y) (hs : (s:ℝ)/10^9 ≤ Y^2) :
    ∀ n i t : ℕ, (t:ℝ)/10^9 ≤ Y^(2*i+1) →
      (atanSum s n i t : ℝ)/10^9 ≤ ∑ j ∈ Finset.range n, Y^(2*(i+j)+1)/(2*(i+j)+1) := by
  intro n
  induction n with
  | zero => intro i t _; simp [atanSum]
  | succ n ih =>
    intro i t ht
    rw [atanSum, fN_eq, Finset.sum_range_succ', add_comm (∑ _ ∈ _, _)]
    push_cast
    rw [add_div]
    apply add_le_add
    · have h1 : ((t / (2*i+1) : ℕ):ℝ) ≤ t / (2*i+1) := nat_div_real t (2*i+1) _ (by positivity) (by push_cast; ring)
      simp only [add_zero]
      calc ((t / (2*i+1) : ℕ):ℝ)/10^9 ≤ ((t:ℝ)/(2*i+1))/10^9 := by gcongr
        _ = ((t:ℝ)/10^9)/(2*i+1) := by ring
        _ ≤ _ := by gcongr
    · have h2 : ((t*s/1000000000 : ℕ):ℝ)/10^9 ≤ Y^(2*(i+1)+1) := by
        have := nat_div_real (t*s) 1000000000 (10^9) (by norm_num) (by norm_num)
        calc ((t*s/1000000000 : ℕ):ℝ)/10^9 ≤ (((t*s:ℕ):ℝ)/10^9)/10^9 := by gcongr
          _ = ((t:ℝ)/10^9)*((s:ℝ)/10^9) := by push_cast; ring
          _ ≤ Y^(2*i+1)*Y^2 := by gcongr
          _ = _ := by ring
      refine (ih (i+1) _ h2).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      congr 1
      · congr 1; ring
      · ring

theorem logL_spec (U : ℕ) (hU : 0 < U) (u : ℝ) (h1 : u ≤ 1) (hu : u ≤ (U:ℝ)/10^12) :
    u ≤ exp (-((logL U : ℝ)/10^9)) := by
  unfold logL
  split_ifs with h
  · simpa using h1
  · rw [not_le] at h
    have h' : (U:ℝ) < 10^12 := by exact_mod_cast h
    have hU' : (0:ℝ) < U := by exact_mod_cast hU
    simp only [fN_eq]
    set y := (1000000000000 - U) * 1000000000 / (1000000000000 + U) with hy
    set Y : ℝ := (10^12 - U)/(10^12 + U) with hYd
    have Y0 : 0 ≤ Y := div_nonneg (by linarith) (by linarith)
    have Y1 : Y < 1 := by rw [hYd, div_lt_one (by linarith)]; linarith
    have yY : (y:ℝ)/10^9 ≤ Y := by
      have := nat_div_real ((1000000000000 - U) * 1000000000) (1000000000000 + U) (10^12+U) (by linarith) (by push_cast; ring)
      rw [← hy] at this
      push_cast [Nat.cast_sub h.le] at this
      rw [div_le_iff₀ (by norm_num)]
      refine this.trans (le_of_eq ?_)
      rw [hYd]; ring
    have sY : ((y*y/1000000000 : ℕ):ℝ)/10^9 ≤ Y^2 := by
      have := nat_div_real (y*y) 1000000000 (10^9) (by norm_num) (by norm_num)
      calc ((y*y/1000000000 : ℕ):ℝ)/10^9 ≤ (((y*y:ℕ):ℝ)/10^9)/10^9 := by gcongr
        _ = ((y:ℝ)/10^9)*((y:ℝ)/10^9) := by push_cast; ring
        _ ≤ Y*Y := by gcongr
        _ = _ := by ring
    have a := atanSum_le _ Y Y0 sY 8 0 y (by simpa using yY)
    have b := hasSum_log_sub_log_of_abs_lt_one (x := Y) (by rwa [abs_of_nonneg Y0])
    have c := sum_le_hasSum (Finset.range 8) (fun j _ => by positivity) b
    have e : ∑ j ∈ Finset.range 8, (2:ℝ)*(1/(2*j+1))*Y^(2*j+1) = 2 * ∑ j ∈ Finset.range 8, Y^(2*(0+j)+1)/(2*((0:ℕ)+j)+1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [zero_add, Nat.cast_zero]; ring
    rw [e] at c
    have l : log (1+Y) - log (1-Y) = -log ((U:ℝ)/10^12) := by
      have p1 : 1 + Y = 2*10^12/(10^12+U) := by rw [hYd]; field_simp; ring
      have p2 : 1 - Y = 2*U/(10^12+U) := by rw [hYd]; field_simp; ring
      rw [p1, p2, ← log_div (by positivity) (by positivity), ← log_inv]
      congr 1; field_simp
    rw [l] at c
    refine hu.trans ?_
    rw [← exp_log (show 0 < (U:ℝ)/10^12 by positivity)]
    apply exp_le_exp.mpr
    push_cast
    have : 2 * (atanSum (y*y/1000000000) 8 0 y : ℝ)/10^9 = 2*((atanSum (y*y/1000000000) 8 0 y : ℝ)/10^9) := by ring
    rw [this]; linarith

/-- Walk along the grid, testing `cond m L` where `exp (-L/10^9)` bounds the cosine on cell `m`. -/
def walk (cond : ℕ → ℕ → Bool) (c s : ℤ) : ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, _, _ => true
  | n+1, m, x, y => fZ (rx c s x y) fun x' => fZ (ry c s x y) fun y' =>
      fN (logL (max x.natAbs x'.natAbs + 5400000)) fun L =>
        cond m L && fN (m+1) fun m' => walk cond c s n m' x' y'

theorem walk_spec (cond : ℕ → ℕ → Bool) (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) :
    ∀ (n m : ℕ) (x y : ℤ), m + n ≤ 4608 → Near2 x y (m * ang k) (m * (66/10^12)) →
      walk cond (cosC k) (sinC k) n m x y = true →
      ∀ j, m ≤ j → j < m + n → ∃ L : ℕ, cond j L = true ∧
        ∀ θ, j * ang k ≤ θ → θ ≤ (j+1) * ang k → |cos θ| ≤ exp (-((L:ℝ)/10^9)) := by
  intro n
  induction n with
  | zero => intro m x y _ _ _ j h h'; omega
  | succ n ih =>
    intro m x y hm hN hw j hj hj'
    rw [walk] at hw
    simp only [fZ_eq, fN_eq, Bool.and_eq_true] at hw
    have hmr : (m:ℝ) + 1 ≤ 4608 := by exact_mod_cast (show m + 1 ≤ 4608 by omega)
    have hN' := near2_step (by nlinarith) hN (const_ok k h1 h6).1 (const_ok k h1 h6).2
    have e1 : (m:ℝ) * ang k + ang k = ((m+1:ℕ):ℝ) * ang k := by push_cast; ring
    have e2 : (m:ℝ) * (66/10^12) + 66/10^12 = ((m+1:ℕ):ℝ) * (66/10^12) := by push_cast; ring
    rw [e1, e2] at hN'
    rcases Nat.lt_or_ge m j with h | h
    · exact ih (m+1) _ _ (by omega) hN' hw.2 j h (by omega)
    · obtain rfl : j = m := by omega
      refine ⟨_, hw.1, fun θ h1' h2' => ?_⟩
      refine logL_spec _ (by omega) _ (abs_cos_le_one θ) ?_
      generalize rx (cosC k) (sinC k) x y = x' at hN' ⊢
      have a := near2_re hN
      have b := near2_re hN'
      have ek : (j:ℝ) * (66/10^12) ≤ 31/10^8 := by nlinarith
      have ek' : ((j+1:ℕ):ℝ) * (66/10^12) ≤ 31/10^8 := by push_cast; nlinarith
      have ab (z : ℤ) (t : ℝ) (h : |(z:ℝ)/10^12 - t| ≤ 31/10^8) : |t| ≤ (z.natAbs:ℝ)/10^12 + 31/10^8 := by
        have : ((z.natAbs:ℕ):ℝ) = |(z:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [this]
        have q : |(z:ℝ)|/10^12 = |(z:ℝ)/10^12| := by rw [abs_div, abs_of_pos (show (0:ℝ) < 10^12 by norm_num)]
        rw [q]
        have := abs_sub_abs_le_abs_sub t ((z:ℝ)/10^12)
        rw [abs_sub_comm] at this; linarith
      have a' := ab x _ (a.trans ek)
      have b' := ab x' _ (b.trans ek')
      have hang : 0 < ang k ∧ ang k ≤ 1/200 := by
        have p := pi_gt_three
        have p2 := pi_lt_d2
        have h1r : (1:ℝ) ≤ k := by exact_mod_cast h1
        have h6r : (k:ℝ) ≤ 6 := by exact_mod_cast h6
        unfold ang
        exact ⟨by positivity, by rw [div_le_iff₀ (by norm_num)]; nlinarith⟩
      have key := cos_between (A := max |cos (j * ang k)| |cos (((j+1:ℕ):ℝ) * ang k)|) h1' (by push_cast; exact h2')
        (by push_cast; linarith [hang.2]) (by push_cast; linarith [hang.1]) (le_max_left _ _) (le_max_right _ _)
      have m1 : max |cos (j * ang k)| |cos (((j+1:ℕ):ℝ) * ang k)| ≤ 1 := max_le (abs_cos_le_one _) (abs_cos_le_one _)
      have m2 : max |cos (j * ang k)| |cos (((j+1:ℕ):ℝ) * ang k)| ≤ ((max x.natAbs x'.natAbs : ℕ):ℝ)/10^12 + 31/10^8 := by
        have l1 : (x.natAbs:ℝ) ≤ ((max x.natAbs x'.natAbs : ℕ):ℝ) := Nat.cast_le.mpr (le_max_left _ _)
        have l2 : (x'.natAbs:ℝ) ≤ ((max x.natAbs x'.natAbs : ℕ):ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        apply max_le
        · refine a'.trans ?_
          have := div_le_div_of_nonneg_right l1 (show (0:ℝ) ≤ 10^12 by norm_num)
          linarith
        · refine b'.trans ?_
          have := div_le_div_of_nonneg_right l2 (show (0:ℝ) ≤ 10^12 by norm_num)
          linarith
      generalize max |cos (j * ang k)| |cos (((j+1:ℕ):ℝ) * ang k)| = A at key m1 m2
      generalize max x.natAbs x'.natAbs = X at m2 ⊢
      have e : (((X + 5400000 : ℕ)):ℝ)/10^12 = (X:ℝ)/10^12 + 54/10^7 := by push_cast; ring
      rw [e]
      have : A * (5/10^6) ≤ 5/10^6 := by nlinarith
      nlinarith

/-- `exp (-(α + β a²)/10^9)` dominates the cosine for `a` in `[m0/1536, m1/1536]`. -/
def Line (k m0 m1 : ℕ) (α β : ℤ) : Prop :=
  ∀ a : ℝ, (m0:ℝ)/1536 ≤ a → a ≤ m1/1536 → |cos (k * π * a / 3)| ≤ exp (-((α + β * a^2)/10^9))

/-- A line to be tested: range, intercept and slope. -/
abbrev LineD := ℕ × ℕ × ℤ × ℤ

def lineOK (k : ℕ) (m L : ℕ) (d : LineD) : Bool :=
  decide (m < d.1) || decide (d.2.1 ≤ m) ||
  (decide (k * (m+1) ≤ 2304) && decide (d.2.2.1 ≤ 0) && decide (d.2.2.2 ≤ 548311355 * (k*k))) ||
  decide (d.2.2.1 * 2359296 + d.2.2.2 * (if 0 ≤ d.2.2.2 then ((m+1)*(m+1):ℕ) else (m*m:ℕ)) ≤ (L*2359296:ℕ))

def linesOK (k : ℕ) (l : List LineD) : Bool :=
  walk (fun m L => l.all (lineOK k m L)) (cosC k) (sinC k) 1548 0 1000000000000 0

theorem lines_spec (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) (l : List LineD) (h : linesOK k l = true)
    (d : LineD) (hd : d ∈ l) (hm : d.2.1 ≤ 1548) (h01 : d.1 < d.2.1) : Line k d.1 d.2.1 d.2.2.1 d.2.2.2 := by
  intro a ha0 ha1
  obtain ⟨m0, m1, α, β⟩ := d
  simp only at *
  have k0 : (0:ℝ) < k := by exact_mod_cast h1
  -- choose the cell
  obtain ⟨m, hm0, hm1, hma, hma'⟩ : ∃ m : ℕ, m0 ≤ m ∧ m < m1 ∧ (m:ℝ)/1536 ≤ a ∧ a ≤ (m+1)/1536 := by
    have a0 : 0 ≤ a := le_trans (by positivity) ha0
    rcases Nat.lt_or_ge ⌊1536*a⌋₊ m1 with hf | hf
    · refine ⟨⌊1536*a⌋₊, Nat.le_floor (by rw [div_le_iff₀ (by norm_num)] at ha0; linarith), hf, ?_, ?_⟩
      · rw [div_le_iff₀ (by norm_num)]; linarith [Nat.floor_le (show 0 ≤ 1536*a by linarith)]
      · rw [le_div_iff₀ (by norm_num)]; linarith [Nat.lt_floor_add_one (1536*a)]
    · refine ⟨m1-1, by omega, by omega, ?_, ?_⟩
      · have : (m1:ℝ) ≤ 1536*a := (Nat.cast_le.mpr hf).trans (Nat.floor_le (by linarith))
        rw [Nat.cast_sub (by omega), div_le_iff₀ (by norm_num)]; push_cast; linarith
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
  obtain ⟨L, hL, hc⟩ := walk_spec _ k h1 h6 1548 0 1000000000000 0 (by norm_num)
    (by simpa using near2_zero) h m (by omega) (by omega)
  have hL' := List.all_eq_true.mp hL _ hd
  have a0 : 0 ≤ a := le_trans (by positivity) hma
  have hθ := hc (k * π * a / 3) (by
      unfold ang
      rw [div_le_iff₀ (by norm_num)] at hma
      have : (k:ℝ)*π*m ≤ k*π*(a*1536) := by gcongr
      linarith) (by
      unfold ang
      rw [le_div_iff₀ (by norm_num)] at hma'
      have : (k:ℝ)*π*(a*1536) ≤ k*π*(m+1) := by gcongr
      linarith)
  unfold lineOK at hL'
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hL'
  rcases hL' with ((h | h) | ⟨⟨h, hα⟩, hβ⟩) | h
  · omega
  · omega
  · -- the quadratic bound on the first quarter period
    have hk : (k:ℝ) * (m+1) ≤ 2304 := by exact_mod_cast h
    have hka : (k:ℝ) * a ≤ 3/2 := by
      rw [le_div_iff₀ (by norm_num)] at hma'
      have : (k:ℝ)*(a*1536) ≤ k*(m+1) := by gcongr
      linarith
    have hp : 0 ≤ k * π * a / 3 := by positivity
    have hq : k * π * a / 3 ≤ π/2 := by nlinarith [pi_pos]
    have hcos : 0 ≤ cos (k * π * a / 3) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hq
    rw [abs_of_nonneg hcos]
    refine (cos_le_exp (by rwa [abs_of_nonneg hp])).trans (exp_le_exp.mpr ?_)
    have hα' : (α:ℝ) ≤ 0 := by exact_mod_cast hα
    have hβ' : (β:ℝ) ≤ 548311355 * (k*k) := by exact_mod_cast hβ
    have p := pi_gt_d20
    have hpi : (548311355:ℝ)/10^9 ≤ π^2/18 := by norm_num at p ⊢; nlinarith
    have a2 : (β:ℝ)*a^2 ≤ 548311355*(k*k)*a^2 := by gcongr
    have a3 : (548311355:ℝ)/10^9*((k*a)^2) ≤ π^2/18*((k*a)^2) := by gcongr
    have : (α + β*a^2)/10^9 ≤ (k*π*a/3)^2/2 := by
      rw [add_div]
      have : (α:ℝ)/10^9 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hα' (by norm_num)
      have : (β:ℝ)*a^2/10^9 ≤ 548311355*(k*k)*a^2/10^9 := by gcongr
      nlinarith
    linarith
  · refine hθ.trans (exp_le_exp.mpr (neg_le_neg ?_))
    gcongr
    have h' : (α:ℝ)*2359296 + β*(((if 0 ≤ β then ((m+1)*(m+1):ℕ) else (m*m:ℕ)) : ℤ):ℝ) ≤ L*2359296 := by exact_mod_cast h
    rw [div_le_iff₀ (by norm_num)] at hma
    rw [le_div_iff₀ (by norm_num)] at hma'
    split_ifs at h' with hb
    · have hb' : (0:ℝ) ≤ β := by exact_mod_cast hb
      have : (a*1536)^2 ≤ (m+1)^2 := by gcongr
      have := mul_le_mul_of_nonneg_left this hb'
      push_cast at h'; nlinarith
    · have hb' : (β:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hb).le
      have : (m:ℝ)^2 ≤ (a*1536)^2 := by gcongr
      have := mul_le_mul_of_nonpos_left this hb'
      push_cast at h'; nlinarith

end FangHuang
