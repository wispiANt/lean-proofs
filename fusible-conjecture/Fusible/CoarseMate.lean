module

public import Fusible.MonP
public import Fusible.Counts
public import Fusible.PredecessorRollback
public import Fusible.MinimalFailure

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate
open GapA2 Cell EnxLimit Freeze PredecessorRollback
open Theorem6 (bit bit_pos bit_le bit_lt bit_succ)
noncomputable section

variable {C : ℕ} {P v F g : ℚ} {n : ℕ}

/-- Follow adjacent bases only while the fixed source is strictly below the window.
The height parameter belongs to the base, independently of the target height. -/
theorem find_stop {r : ℚ} (ih : IH P) (fv : IsFusible v)
    (fr : IsFusible r) (rp : r < P) (win : InW v r) (top : F < v + 1) :
    ∃ (j : ℕ) (Y ρ : ℚ), IsFusible Y ∧ gapOf Y = 2^j * gapOf v ∧
      v - Y = (2^(j+1) - 2) * gapOf v ∧ IsFusible ρ ∧ ρ < P ∧ InW Y ρ ∧
      hmax ρ + j = hmax r ∧ (∀ i : ℤ, cnt (Edef Y ρ) i = cnt (Edef v r) i - j) ∧
      F < Y + 1 ∧ (¬ IsSucc Y ∨ Y + 1 - 2 * gapOf Y ≤ F) := by
  suffices walk : ∀ (k j : ℕ) (Y ρ : ℚ), hmax Y = k → IsFusible Y →
      gapOf Y = 2^j * gapOf v → v - Y = (2^(j+1) - 2) * gapOf v →
      IsFusible ρ → ρ < P → InW Y ρ → hmax ρ + j = hmax r →
      (∀ i : ℤ, cnt (Edef Y ρ) i = cnt (Edef v r) i - j) → F < Y + 1 →
      ∃ (l : ℕ) (Z σ : ℚ), IsFusible Z ∧ gapOf Z = 2^l * gapOf v ∧
        v - Z = (2^(l+1) - 2) * gapOf v ∧ IsFusible σ ∧ σ < P ∧ InW Z σ ∧
        hmax σ + l = hmax r ∧ (∀ i : ℤ, cnt (Edef Z σ) i = cnt (Edef v r) i - l) ∧
        F < Z + 1 ∧ (¬ IsSucc Z ∨ Z + 1 - 2 * gapOf Z ≤ F) from
    walk _ 0 v r rfl fv (by simp) (by norm_num) fr rp win rfl (by simp) top
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro j Y ρ hk fy gy pos fρ lt w ht shift bound
    by_cases stop : ¬ IsSucc Y ∨ Y + 1 - 2 * gapOf Y ≤ F
    · exact ⟨j,Y,ρ,fy,gy,pos,fρ,lt,w,ht,shift,bound,stop⟩
    push Not at stop
    obtain ⟨z,fz,yz,gz,hz⟩ := MonP.succ_facts stop.1
    have base := MonP.base_of_succ fz yz gz (MonP.InW.wc w)
    obtain ⟨p,iv⟩ := cell_iv base
    obtain ⟨fσ,price⟩ := cell_exact ih fρ lt iv
    obtain ⟨-, -, -, nextW, less⟩ := descent_value iv
    obtain ⟨a,eq,counts⟩ := MonP.cell_lemma' fy (MonP.InW.wc w) base iv
    have az : a = 0 := by
      have prod : (a : ℚ) * gapOf z = 0 := by linarith only [eq,yz]
      have zero := (mul_eq_zero.mp prod).resolve_right (gapOf_pos z).ne'
      exact_mod_cast zero
    subst a
    refine ihk (hmax z) (by omega) (j+1) z _ rfl fz ?_ ?_ fσ (less.trans lt)
      nextW (by omega) ?_ (by linarith only [stop.2,yz,gz])
    · linear_combination gz + 2 * gy
    · linear_combination pos + yz + gz + 2 * gy
    · intro i
      have delta : (hmax Y : ℤ) - hmax z = 1 := by rw [hz]; push_cast; ring
      rw [counts i, delta, show i + 1 - 1 = i by ring, shift i, pc_zero]
      omega

/-- A coarse mate and the initial base are both aligned at twice the initial gap. -/
theorem odd_offset (row : InputN C P v F g n) (coarse : gapOf v < bit (hmax g))
    (j : ℕ) :
    ∃ q : ℤ, g - v - 2^(j+1) * gapOf v + gapOf v / 2^n =
      gapOf v / 2^n * (2*q+1) := by
  have le : hmax g ≤ hmax v := by
    by_contra! bad
    exact coarse.not_ge (bit_le bad)
  obtain ⟨a,ha⟩ := gSub (Splits.gridF row.split.right le) (Splits.gridF row.iv.1 le_rfl)
  have diff : g - v = a * (2 * gapOf v) := by rw [ha,Splits.two_gap]; ring
  refine ⟨(a - 2^j) * 2^n,?_⟩
  rw [diff,pow_succ]
  push_cast
  field_simp

/-- Apply the checked digit calculation only to live columns of the stopped target. -/
theorem stop_word {m e B X R : ℚ} {j : ℕ} {q : ℤ}
    (hm : 0 < m) (he : 0 < e) (ed : e ≤ m / 2^n)
    (odd : B = m / 2^n * (2*q+1)) (pos : 0 < B + e)
    (src : X = (B+e)/(2^j*m)) (shift : ∀ i : ℤ, cnt R i = cnt (e/m) i - j) :
    Pw X R := by
  intro i live
  rw [shift i] at live
  rw [shift i,src]
  exact CountRows.coarse_stop_count hm he ed odd pos i (by omega)

/-- Coarse mates pay in either orientation, without an attainment or loss test. -/
theorem coarse_price (row : InputN C P v F g n) (ih : IH P)
    (coarse : gapOf v < bit (hmax g)) : hmax F ≤ hmax (ref P v n) := by
  let r := ref P v n
  let e := v + 1 - r
  have fr : IsFusible r := membership row.lim.1 row.iv ih
  have rp : r < P := (descent_value row.iv).2.2.2.2
  have hm := gapOf_pos v
  obtain ⟨lo,hi⟩ := (window_iff row.iv.1 P n).mp row.iv
  have he : 0 < e := sub_pos.mpr hi
  have ed : e ≤ gapOf v / 2^n := by unfold e r; linarith
  have small := div_le_self hm.le (show (1:ℚ) ≤ 2^n from one_le_pow₀ (by norm_num))
  have win : InW v r := ⟨by unfold r; linarith,hi⟩
  have sum : F + g = Z v - gapOf v / 2^n + r := by
    unfold r
    rw [ref_value]
    linarith [row.split.value]
  have top : F < v + 1 := by
    have dpos : 0 < gapOf v / 2^n := by positivity
    change F + g = Z v - gapOf v / 2^n + ref P v n at sum
    linarith only [hi,sum,dpos,row.high.2]
  obtain ⟨j,Y,ρ,fy,gy,dist,fρ,lt,w,price,shift,below,stop⟩ :=
    find_stop ih row.iv.1 fr rp win top
  let B := g - v - 2^(j+1) * gapOf v + gapOf v / 2^n
  have offset : Y + 1 - F = B + e := by
    unfold B e
    unfold Z at sum
    linarith only [sum,dist]
  have pos : 0 < B + e := by rw [← offset]; exact sub_pos.mpr below
  have src : Edef Y F = (B+e)/(2^j*gapOf v) := by unfold Edef; rw [offset,gy]
  obtain ⟨q,odd⟩ := odd_offset row coarse j
  have word := stop_word hm he ed odd pos src shift
  have fp : F < P := (row.split.operand (f := F) (Or.inl rfl)).2
  exact (MonP.main ih Y fy F ρ row.split.left fρ w below stop fp lt word).trans
    ((Nat.le_add_right (hmax ρ) j).trans_eq price)

theorem minimal_cap (m : MinimalFailure.Minimal C P v F g n) :
    bit (hmax g) ≤ gapOf v :=
  le_of_not_gt fun coarse => m.failed.loss.not_ge (coarse_price m.failed.row m.failed.ih coarse)

theorem minimal_filter (m : MinimalFailure.Minimal C P v F g n) :
    (n = 0 ∧ bit (hmax g) = gapOf v) ∨
    (bit (hmax g) < gapOf v / 2^n ∧
      (ref P v n - (v+1-gapOf v / 2^n) < bit (hmax g) ∨
        (4:ℤ) ∣ ⌊ref P v n / bit (hmax g)⌋)) :=
  loss_filter m.failed.row m.failed.ih m.failed.att m.failed.loss (minimal_cap m)

/-- The same minimum supplies the swapped row and its cap at equal height. -/
theorem reversed_cap (m : MinimalFailure.Minimal C P v F g n) (tie : hmax g = hmax F) :
    InputN C P v g F n ∧ bit (hmax F) ≤ gapOf v :=
  ⟨attaining_swap m.failed.row m.failed.att ((attaining_succ_iff m.failed.row m.failed.att).mpr tie),
   by rw [← tie]; exact minimal_cap m⟩

/-! ## Numerical carry witness -/

/-- The floor in units of bit H is an odd multiple of 2^(H-D).
The coarse bracket locates D strictly beyond M and leaves an entire D tick below. -/
theorem carry_witness {H M : ℕ} {r U : ℚ} (grid : EnxLimit.Grid U M)
    (fine : bit H < bit M) (room : bit H ≤ r - (U - bit M)) (hi : r < U)
    (four : (4:ℤ) ∣ ⌊r / bit H⌋) :
    ∃ (D : ℕ) (a : ℤ), M < D ∧ D + 2 ≤ H ∧
      ⌊r / bit H⌋ = (2*a+1)*2^(H-D) ∧
      bit D < bit M ∧ bit D ≤ r - (U - bit M) ∧
      ∃ R θ : ℚ, EnxLimit.Grid R (D-1) ∧ r = R + bit D + θ ∧ 0 ≤ θ ∧ θ < bit H := by
  classical
  let b := ⌊r / bit H⌋
  let x := (b:ℚ) * bit H
  have pos := bit_pos H
  have xr : x ≤ r := (le_div_iff₀ pos).mp (Int.floor_le _)
  have rx : r < x + bit H := by
    have h := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one (r / bit H))
    unfold x b
    linarith
  have xl : U - bit M < x := by linarith
  have nongrid : ¬ EnxLimit.Grid x M := by
    intro gx
    have step : x + bit M ≤ U := gStep gx grid (xr.trans_lt hi)
    linarith
  have mh : M < H := lt_of_not_ge fun le => fine.not_ge (bit_le le)
  have two : 2 ≤ H := by
    by_contra! bad
    have h1 : H = 1 := by omega
    obtain ⟨z,hz⟩ := four
    apply nongrid
    apply gUp (n := 0) _ (Nat.zero_le _)
    refine ⟨2*z,?_⟩
    unfold x b
    rw [hz,h1]
    norm_num [bit]
    ring
  have gh : EnxLimit.Grid x (H-2) := by
    obtain ⟨z,hz⟩ := four
    refine ⟨z,?_⟩
    unfold x b bit
    rw [hz,show (2:ℚ)^H = 2^(H-2)*2^2 by rw [← pow_add,Nat.sub_add_cancel two]]
    push_cast
    field_simp
    ring
  have ex : ∃ d, EnxLimit.Grid x d := ⟨_,gh⟩
  let D := Nat.find ex
  have gd : EnxLimit.Grid x D := Nat.find_spec ex
  have md : M < D := lt_of_not_ge fun le => nongrid (gUp gd le)
  have dh : D ≤ H-2 := Nat.find_min' ex gh
  have step : U - bit M + bit D ≤ x :=
    gStep (gUp (gSub grid (gPow _ _ le_rfl)) md.le) gd xl
  obtain ⟨z,zx⟩ := gd
  have prev : (2:ℚ)^D = 2^(D-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ D)]
  have odd : z = 2*(z/2)+1 := by
    by_contra bad
    have even : z = 2*(z/2) := by omega
    have smaller : EnxLimit.Grid x (D-1) := by
      refine ⟨z/2,?_⟩
      rw [zx,prev]
      have cast : (z:ℚ) = 2*((z/2:ℤ):ℚ) := by exact_mod_cast even
      rw [cast]
      ring
    have : D ≤ D-1 := Nat.find_min' ex smaller
    omega
  refine ⟨D,z/2,md,by omega,?_,bit_lt md,by linarith,x-bit D,r-x,?_,by ring,
    sub_nonneg.mpr xr,by linarith⟩
  · change b = _
    rw [← odd]
    have eq : (b:ℚ) = z*2^(H-D) := by
      change (b:ℚ)* (1/2^H) = z / 2^D at zx
      rw [show (2:ℚ)^H = 2^D * 2^(H-D) by rw [← pow_add,Nat.add_sub_of_le (by omega : D ≤ H)]] at zx
      field_simp at zx
      linarith
    exact_mod_cast eq
  · refine ⟨z/2,?_⟩
    have cast : (z:ℚ) = 2*((z/2:ℤ):ℚ)+1 := by exact_mod_cast odd
    unfold bit
    rw [zx,prev,cast]
    ring

/-! ## Prefix comparisons for the three widths -/

open Theorem6.GridCredit

/-- Doubling the integral head moves each one one place earlier. -/
theorem double_head (a s : ℕ) : pc (a / 2^s) ≤ pc (2*a / 2^s) := by
  cases s with
  | zero =>
    simp only [pow_zero,Nat.div_one]
    rw [pc_rec (2*a),show 2*a/2 = a by omega]
    omega
  | succ s =>
    have eq : 2*a / 2^(s+1) = a / 2^s := by
      rw [pow_succ',← Nat.div_div_eq_div_mul,show 2*a/2 = a by omega]
    rw [eq]
    exact pc_div_mono a s

/-- Within a unit interval move its first bit to column s+1, retaining the tail.
The complementary heads are a and twice a even when the tail is zero. -/
theorem move_count (s : ℕ) {X : ℚ} (xp : 0 < X) (xu : X ≤ 1) (i : ℤ) :
    cnt ((1:ℚ)/2 - (1-X)/2^(s+1)) i ≤
      cnt (1 - 1/2^(s+1) - (1-X)/2^(s+1)) i := by
  let a : ℕ := 2^s - 1
  have aa : (a:ℚ) = 2^s - 1 := by
    dsimp [a]
    rw [Nat.cast_sub (one_le_pow₀ (by norm_num : 1 ≤ (2:ℕ)))]
    norm_num
  have left : (1:ℚ)/2 - (1-X)/2^(s+1) = (a+X)/2^(s+1) := by
    rw [aa,pow_succ]; field_simp; ring
  have right : 1 - 1/2^(s+1) - (1-X)/2^(s+1) = (((2*a:ℕ):ℚ)+X)/2^(s+1) := by
    push_cast
    rw [aa,pow_succ]; field_simp; ring
  rw [left,right,cnt_scale,cnt_scale,cnt_nat_add _ xp xu,cnt_nat_add _ xp xu]
  exact Nat.add_le_add_right (double_head _ _) _

/-- Halving the offset from the left edge prepends a one to the deficit. -/
theorem delay_count {X : ℚ} (xp : 0 < X) (xu : X ≤ 1) (i : ℤ) :
    cnt X i ≤ cnt ((1+X)/2) i := by
  by_cases nonneg : 0 ≤ i
  · rw [cnt_small xp (xu.trans (one_le_zpow₀ (by norm_num) nonneg))]
    exact Nat.zero_le _
  have eq : (1+X)/2 = (((1:ℕ):ℚ)+X)/2^1 := by simp
  rw [eq,cnt_scale,cnt_nat_add _ xp xu]
  simp only [Nat.cast_one,show (i+1).toNat = 0 by omega,pow_zero,Nat.div_one,pc_one]
  have step := cnt_succ X i
  omega

/-- Remove the common aligned prefix, keeping every integer threshold. -/
theorem cell_counts {R r y : ℚ} {k : ℕ} (grid : EnxLimit.Grid R k)
    (yr : y ≤ r) (lo : R ≤ y) (hi : r < R + bit k) (rt : r < (C:ℚ)+1)
    (cmp : ∀ i : ℤ, cnt (1 - (r-R)*2^k) i ≤ cnt (1 - (y-R)*2^k) i)
    (i : ℤ) : cnt ((C:ℚ)+1-r) i ≤ cnt ((C:ℚ)+1-y) i := by
  obtain ⟨z,hz⟩ := gSub (gAdd (Theorem6.BandT.grid_nat C k) (gOne k)) grid
  have den : (0:ℚ) < 2^k := by positivity
  have zp : 0 < z := by
    have h : (0:ℚ) < z / 2^k := by rw [← hz]; linarith
    exact_mod_cast (div_pos_iff_of_pos_right den).mp h
  obtain ⟨a,ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z-1 by omega)
  have cast : (z:ℚ) = (a:ℚ)+1 := by exact_mod_cast (show z = a+1 by omega)
  rw [cast,eq_div_iff den.ne'] at hz
  have eval (x : ℚ) : (C:ℚ)+1-x = (a+(1-(x-R)*2^k))/2^k := by
    rw [eq_div_iff den.ne']
    linarith
  have bounds (x : ℚ) (lx : R ≤ x) (hx : x < R + bit k) :
      0 < 1-(x-R)*2^k ∧ 1-(x-R)*2^k ≤ 1 := by
    have h : x - R < 1/2^k := by change x - R < bit k; linarith
    exact ⟨sub_pos.mpr ((lt_div_iff₀ den).mp h),
      sub_le_self _ (mul_nonneg (sub_nonneg.mpr lx) den.le)⟩
  obtain ⟨rp,ru⟩ := bounds r (lo.trans yr) hi
  obtain ⟨yp,yu⟩ := bounds y lo (yr.trans_lt hi)
  rw [eval r,eval y,cnt_scale,cnt_scale,cnt_nat_add _ rp ru,cnt_nat_add _ yp yu]
  exact Nat.add_le_add_left (cmp _) _

/-- Move the isolated digit to the u column, inclusive of the identity move. -/
theorem slide {R θ : ℚ} {k H : ℕ} (grid : EnxLimit.Grid R k)
    (le : k+1 ≤ H) (low : 0 ≤ θ) (high : θ < bit H)
    (rt : R + bit (k+1) + θ < (C:ℚ)+1) (i : ℤ) :
    cnt ((C:ℚ)+1-(R+bit (k+1)+θ)) i ≤ cnt ((C:ℚ)+1-(R+bit H+θ)) i := by
  have small := bit_le le
  refine cell_counts grid (by linarith) (by linarith [bit_pos H])
    (by linarith [bit_succ k]) rt ?_ i
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le le
  let X := 1 - θ*2^H
  have xp : 0 < X := sub_pos.mpr ((lt_div_iff₀ (by positivity : (0:ℚ) < 2^H)).mp high)
  have xu : X ≤ 1 := sub_le_self _ (mul_nonneg low (by positivity))
  have power : (2:ℚ)^H = 2^k * 2^(s+1) := by rw [← pow_add]; congr 1; omega
  have tail : θ*2^k = (1-X)/2^(s+1) := by
    unfold X
    rw [power]
    field_simp
    ring
  have lead : bit (k+1)*2^k = 1/2 := by unfold bit; rw [pow_succ]; field_simp
  have last : bit H*2^k = 1/2^(s+1) := by unfold bit; rw [power]; field_simp
  intro j
  rw [show 1-(R+bit (k+1)+θ-R)*2^k = 1/2-(1-X)/2^(s+1) by linarith,
      show 1-(R+bit H+θ-R)*2^k = 1-1/2^(s+1)-(1-X)/2^(s+1) by linarith]
  exact move_count s xp xu j

/-- The bottom parent has half the offset after the same digit move. -/
theorem bottom_counts {R θ : ℚ} {k H : ℕ} (grid : EnxLimit.Grid R k)
    (le : k+1 ≤ H) (low : 0 ≤ θ) (high : θ < bit H)
    (rt : R + bit (k+1) + θ < (C:ℚ)+1) (i : ℤ) :
    cnt ((C:ℚ)+1-(R+bit (k+1)+θ)) i ≤ cnt ((C:ℚ)+1-(R+(bit H+θ)/2)) i := by
  have small := bit_le le
  have pos := bit_pos H
  have size : bit H+θ < bit k := by linarith [bit_succ k]
  refine (slide grid le low high rt i).trans
    (cell_counts grid (by linarith) (by linarith) (by linarith) (by linarith) ?_ i)
  intro j
  have den : (0:ℚ) < 2^k := by positivity
  have h : (R+bit H+θ-R)*2^k < 1 := (lt_div_iff₀ den).mp
    (show R+bit H+θ-R < bit k by linarith)
  rw [show 1-(R+(bit H+θ)/2-R)*2^k = (1+(1-(R+bit H+θ-R)*2^k))/2 by ring]
  exact delay_count (sub_pos.mpr h) (sub_le_self _ (mul_nonneg (by linarith) den.le)) j

theorem weak_credit {x y : ℚ} (fx : IsFusible x) (fy : IsFusible y)
    (counts : ∀ i : ℤ, cnt ((C:ℚ)+1-y) i ≤ cnt ((C:ℚ)+1-x) i) :
    PrefixCredit C x y (max (hmax x) (hmax y)) 0 := by
  have grid := gAdd (Theorem6.BandT.grid_nat C (max (hmax x) (hmax y))) (gOne _)
  exact ⟨gSub grid (Splits.gridF fx (le_max_left _ _)),gSub grid (Splits.gridF fy (le_max_right _ _)),
    fun _ _ => counts _,counts _⟩

/-! ## Earlier mates -/

/-- If the missing point were aligned it would be an occupied rounding.
The natural divisor is W/u, and the natural dividend is g/u + 1. -/
theorem missing_residue {D : ℕ} (row : InputN C P v F g n)
    (le : D ≤ hmax g) (small : bit D ≤ gapOf v)
    (missing : ¬ IsFusible (g-bit D+bit (hmax g))) :
    ¬ (2:ℕ)^(hmax g-D) ∣ ⌊g / bit (hmax g)⌋₊ + 1 := by
  intro bad
  have pos := bit_pos (hmax g)
  have nonneg := row.split.right.nonneg
  obtain ⟨z,hz⟩ := Splits.gridF row.split.right le_rfl
  have val : g / bit (hmax g) = z := by
    unfold bit
    rw [div_eq_iff (by positivity : (1:ℚ)/2^(hmax g) ≠ 0)]
    refine hz.trans ?_
    ring
  have zn : 0 ≤ z := by exact_mod_cast (val ▸ div_nonneg nonneg pos.le : (0:ℚ) ≤ z)
  obtain ⟨a,ha⟩ := Int.eq_ofNat_of_zero_le zn
  rw [ha,Int.cast_natCast] at val
  rw [val,Nat.floor_natCast] at bad
  obtain ⟨b,hb⟩ := bad
  have gb : EnxLimit.Grid (g + bit (hmax g)) D := by
    refine ⟨b,?_⟩
    have add : (a:ℚ)+1 = 2^(hmax g-D)*(b:ℚ) := by exact_mod_cast hb
    calc
      _ = ((a:ℚ)+1)*bit (hmax g) := by rw [add_mul,one_mul,← (div_eq_iff pos.ne').mp val]
      _ = _ := by
        rw [add]
        unfold bit
        push_cast
        rw [show (2:ℚ)^(hmax g) = 2^D * 2^(hmax g-D) by rw [← pow_add,Nat.add_sub_of_le le]]
        field_simp
  have gp : v + 2 * gapOf v ≤ g := row.high.2
  apply missing
  have grid : EnxLimit.Grid (g-bit D+bit (hmax g)) D := by
    rw [sub_add_eq_add_sub]
    exact gSub gb (gPow _ _ le_rfl)
  exact Shape.rounded row.split.right grid (by linarith [row.band,gapOf_pos v])
    (show g-bit D+bit (hmax g)-bit D < g by linarith [bit_le le])
    (show g < g-bit D+bit (hmax g)+bit D by linarith)

/-- Common carry/edge proof. The window width is chosen at j and the isolated
digit is at k+1. In the edge case the rollback width is twice this digit. -/
theorem shifted_missing (row : InputN C P v F g n) (ih : IH P)
    (loss : hmax (ref P v n) < hmax F) {D j k : ℕ} {R θ : ℚ}
    (small : bit D ≤ gapOf v) (dh : D < hmax g) (fine : k+1 < hmax g)
    (grid : EnxLimit.Grid R k) (low : 0 ≤ θ) (high : θ < bit (hmax g))
    (digit : ref P v n = R + bit (k+1) + θ)
    (shift : bit D + gapOf v / 2^n = bit (k+1) + gapOf v / 2^j)
    (room : v+1-gapOf v / 2^j ≤ R+bit (hmax g)+θ) :
    ¬ IsFusible (g-bit D+bit (hmax g)) := by
  intro fp
  let p := g-bit D+bit (hmax g)
  let Q := (F+p+1)/2
  let y := R+bit (hmax g)+θ
  have rt := ((window_iff row.iv.1 P n).mp row.iv).2
  have yr : y < ref P v n := by unfold y; linarith [bit_lt fine]
  have eq : ref Q v j = y := by
    unfold y
    rw [ref_value] at digit
    rw [ref_value]
    unfold Q p
    linarith [row.split.value]
  have iv : InIv v (S v) Q j := by
    rw [window_iff row.iv.1,eq]
    exact ⟨room,yr.trans rt⟩
  have pg : p < g := by unfold p; linarith [bit_lt dh]
  have leg : |F-p| < 1 := by
    have lt := (reference_bracket row ih).1
    have gp : v+2*gapOf v ≤ g := row.high.2
    rw [abs_lt]
    have orig := (abs_lt.mp row.split.valid).1
    unfold p at pg ⊢
    constructor <;> linarith [gapOf_pos v,bit_pos (hmax g)]
  obtain ⟨fy,ht⟩ := (earlier_mate row ih fp pg leg rfl iv).2.2.2.2
  have cy := (partner_band row iv).1
  rw [eq] at fy ht cy
  have fr : IsFusible (ref P v n) := membership row.lim.1 row.iv ih
  apply loss.not_ge
  refine pay_credit (c := 0) row ih fy ht (by linarith [gapOf_pos v]) yr (weak_credit fy fr ?_)
  rw [digit]
  exact slide grid fine.le low high (digit ▸ (partner_band row row.iv).2)

/-- At index zero compare the earlier parent itself, even for equal ticks. -/
theorem bottom_missing (row : InputN C P v F g 0) (ih : IH P)
    (loss : hmax (ref P v 0) < hmax F) (cap : bit (hmax g) ≤ gapOf v)
    (edge : ref P v 0 - (v+1-gapOf v) < bit (hmax g)) :
    ¬ IsFusible (g-4*gapOf v+bit (hmax g)) := by
  intro fp
  let p := g-4*gapOf v+bit (hmax g)
  let Q := (F+p+1)/2
  let R := v+1-2*gapOf v
  let f := ref P v 0 - (v+1-gapOf v)
  have pos := bit_pos (hmax g)
  have gp : v+2*gapOf v ≤ g := row.high.2
  have eq : ref P v 0 = F + g - Z v + gapOf v := by
    rw [ref_value,pow_zero,div_one]; linarith [row.split.value]
  have pg : p < g := by unfold p; linarith
  have leg : |F-p| < 1 := by
    rw [abs_lt]
    have orig := (abs_lt.mp row.split.valid).1
    unfold Z at eq
    unfold p at pg ⊢
    constructor <;> linarith
  obtain ⟨fq,ht,_⟩ := Splits.fuse_lb row.split.left fp leg (show Q = (F+p+1)/2 from rfl)
  have loc : Q = R + (bit (hmax g)+f)/2 := by
    unfold Z at eq
    unfold Q p R f
    linarith
  have digit : ref P v 0 = R + bit (hmax v+1) + f := by
    change ref P v 0 = R + gapOf v + f
    unfold R f
    ring
  have low : 0 ≤ f := by
    have lower := ((window_iff row.iv.1 P 0).mp row.iv).1
    rw [pow_zero,div_one] at lower
    exact sub_nonneg.mpr lower
  have high : f < bit (hmax g) := edge
  have qr : Q < ref P v 0 := by
    change ref P v 0 = R + gapOf v + f at digit
    linarith
  have grid : EnxLimit.Grid R (hmax v) := by
    unfold R
    rw [Splits.two_gap]
    exact gSub (gAdd (Splits.gridF row.iv.1 le_rfl) (gOne _)) (gPow _ _ le_rfl)
  have cr : (C:ℚ) ≤ R := by
    have h := gStep (gSub (Theorem6.BandT.grid_nat C (hmax v)) (gOne _))
      (Splits.gridF row.iv.1 le_rfl) row.cut.1
    unfold R
    linarith [Splits.two_gap v]
  have le : hmax v+1 ≤ hmax g := le_of_not_gt fun bad => (bit_lt bad).not_ge cap
  have fr : IsFusible (ref P v 0) := membership row.lim.1 row.iv ih
  apply loss.not_ge
  refine pay_credit (c := 0) row ih fq (by omega) (by linarith) qr (weak_credit fq fr ?_)
  rw [digit,loc]
  exact bottom_counts grid le low high (digit ▸ (partner_band row row.iv).2)

/-! ## Width selection and application -/

/-- The numerical table before testing the operand residue. The factorization
of b specifies its low bit without introducing a valuation function. -/
def Width (v r : ℚ) (n H D : ℕ) : Prop :=
  let d := gapOf v / 2^n
  let u := bit H
  let f := r-(v+1-d)
  let b := ⌊r/u⌋
  u ≤ gapOf v ∧ u ≤ d ∧ D+2 ≤ H ∧ hmax v+1+n ≤ D+2 ∧
    ((u < d ∧ u ≤ f ∧ (4:ℤ) ∣ b ∧ (∃ a : ℤ, b = (2*a+1)*2^(H-D)) ∧
       bit D < d ∧ bit D ≤ f) ∨
     (u < d ∧ f < u ∧ 1 ≤ n ∧ bit D = 2*d) ∨
     (n = 0 ∧ f < u ∧ bit D = 4*gapOf v))

/-- The only exemption from the residue test is the bottom row. -/
def Surv (v r g : ℚ) (n D : ℕ) : Prop :=
  Width v r n (hmax g) D ∧
    ((n = 0 ∧ r-(v+1-gapOf v / 2^n) < bit (hmax g)) ∨
      ¬ (2:ℕ)^(hmax g-D) ∣ ⌊g / bit (hmax g)⌋₊ + 1)

def Missing (g : ℚ) (D : ℕ) : Prop := ¬ IsFusible (g-bit D+bit (hmax g))

/-- Select once. The last clause uses no ordering of the arms and can
therefore be applied again at the identical D in a tie. -/
theorem choose_width (m : MinimalFailure.Minimal C P v F g n) :
    ∃ D, Width v (ref P v n) n (hmax g) D ∧
      ∀ A B, InputN C P v A B n → hmax B = hmax g → hmax (ref P v n) < hmax A →
        Surv v (ref P v n) B n D ∧ Missing B D := by
  have row := m.failed.row
  have ih := m.failed.ih
  have cap := minimal_cap m
  let M := hmax v+1+n
  let H := hmax g
  let r := ref P v n
  let d := gapOf v / 2^n
  let f := r-(v+1-d)
  have dm : d = bit M := (Splits.pw_add _ _).symm
  have small : d ≤ gapOf v := div_le_self (gapOf_pos v).le
    (one_le_pow₀ (by norm_num))
  obtain ⟨lo,hi⟩ := (window_iff row.iv.1 P n).mp row.iv
  have low : 0 ≤ f := sub_nonneg.mpr lo
  have high : f < d := by unfold f r; linarith
  have grid : EnxLimit.Grid (v+1) M :=
    gAdd (Splits.gridF row.iv.1 (by unfold M; omega)) (gOne _)
  have filtered := minimal_filter m
  by_cases room : bit H ≤ f
  · have carry : bit H < d ∧ (4:ℤ) ∣ ⌊r / bit H⌋ := by
      rcases filtered with ⟨-,eq⟩ | ⟨lt,edge | four⟩
      · exact (room.trans_lt (high.trans_le small)).ne eq |>.elim
      · exact absurd edge room.not_gt
      · exact ⟨lt,four⟩
    obtain ⟨D,a,md,dh,odd,lt,le,R,θ,gR,digit,lθ,hθ⟩ :=
      carry_witness (r := r) grid (dm ▸ carry.1 : bit H < bit M)
        (by rw [← dm]; exact room) hi carry.2
    rw [← dm] at lt le
    have width : Width v r n H D :=
      ⟨cap,carry.1.le,dh,show M ≤ D+2 by omega,.inl ⟨carry.1,room,carry.2,⟨a,odd⟩,lt,le⟩⟩
    refine ⟨D,width,?_⟩
    intro A B ab hb loss
    change hmax B = H at hb
    have same : D-1+1 = D := by omega
    have miss : Missing B D := by
      refine shifted_missing (j := n) ab ih loss (lt.le.trans small) (by omega)
        (by omega) gR lθ (by rw [hb]; exact hθ) (by rw [same]; exact digit)
        (by rw [same]) ?_
      change v+1-d ≤ _
      linarith [bit_pos (hmax B)]
    refine ⟨⟨?_,.inr (missing_residue ab (by omega) (lt.le.trans small) miss)⟩,miss⟩
    rw [hb]
    exact width
  push Not at room
  have ud : bit H ≤ d := by
    rcases filtered with ⟨zero,eq⟩ | ⟨lt,_⟩
    · unfold d H; rw [zero,pow_zero,div_one,eq]
    · exact lt.le
  have mh : M ≤ H := le_of_not_gt fun bad => (bit_lt bad).not_ge (dm ▸ ud : bit H ≤ bit M)
  cases n with
  | zero =>
    have hv : 1 ≤ hmax v := SE1.hmax_pos row.iv.1 (by linarith [row.band])
    let D := hmax v - 1
    have wd : bit D = 4*gapOf v := by
      have eq := bit_succ D
      rw [show D+1 = hmax v by unfold D; omega] at eq
      change bit D = 4*bit (hmax v+1)
      rw [bit_succ]
      linarith
    have width : Width v r 0 H D :=
      ⟨cap,ud,by dsimp [D]; dsimp [M] at mh; omega,by dsimp [D]; omega,.inr (.inr ⟨rfl,room,wd⟩)⟩
    refine ⟨D,width,?_⟩
    intro A B ab hb loss
    change hmax B = H at hb
    have edge : ref P v 0 - (v+1-gapOf v) < bit (hmax B) := by
      rw [hb]; simpa only [f,d,r,pow_zero,div_one] using room
    refine ⟨⟨by rw [hb]; exact width,.inl ⟨rfl,by rw [pow_zero,div_one]; exact edge⟩⟩,?_⟩
    unfold Missing
    rw [wd]
    exact bottom_missing ab ih loss (by rw [hb]; exact cap) edge
  | succ j =>
    have lt : bit H < d := by
      rcases filtered with ⟨h,_⟩ | ⟨lt,_⟩
      · contradiction
      · exact lt
    have strict : M < H := lt_of_not_ge fun bad => lt.not_ge (dm.symm ▸ bit_le bad : d ≤ bit H)
    let D := hmax v+1+j
    have md : M = D+1 := by unfold M D; omega
    have wd : bit D = 2*d := by rw [dm,md,bit_succ]; ring
    have wj : gapOf v / 2^j = bit D := (Splits.pw_add _ _).symm
    have bound : bit D ≤ gapOf v := bit_le (Nat.le_add_right _ j)
    let R := v+1-bit D
    have gR : EnxLimit.Grid R D := gSub
      (gAdd (Splits.gridF row.iv.1 (by unfold D; omega)) (gOne _)) (gPow _ _ le_rfl)
    have digit : r = R + bit (D+1) + f := by
      rw [← md,← dm]
      unfold R f
      linarith
    have width : Width v r (j+1) H D :=
      ⟨cap,ud,by omega,show M ≤ D+2 by omega,.inr (.inl ⟨lt,room,by omega,wd⟩)⟩
    refine ⟨D,width,?_⟩
    intro A B ab hb loss
    change hmax B = H at hb
    have miss : Missing B D := by
      refine shifted_missing (j := j) ab ih loss bound (by omega) (by omega)
        gR low (by rw [hb]; exact room) digit ?_ ?_
      · rw [wj,← md,← dm]; exact add_comm _ _
      · rw [wj]
        unfold R
        linarith [bit_pos (hmax B)]
    refine ⟨⟨?_,.inr (missing_residue ab (by omega) bound miss)⟩,miss⟩
    rw [hb]
    exact width

theorem minimal_width (m : MinimalFailure.Minimal C P v F g n) :
    ∃ D, Surv v (ref P v n) g n D ∧ Missing g D ∧
      (hmax g = hmax F → Surv v (ref P v n) F n D ∧ Missing F D) := by
  obtain ⟨D,_,useD⟩ := choose_width m
  obtain ⟨surv,miss⟩ := useD F g m.failed.row rfl m.failed.loss
  refine ⟨D,surv,miss,fun tie => useD g F (reversed_cap m tie).1 tie.symm ?_⟩
  rw [tie]
  exact m.failed.loss

end
end FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.find_stop
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.odd_offset
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.stop_word
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.coarse_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.minimal_cap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.minimal_filter
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.reversed_cap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.carry_witness
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.double_head
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.move_count
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.delay_count
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.cell_counts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.slide
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.bottom_counts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.weak_credit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.missing_residue
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.shifted_missing
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.bottom_missing
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.choose_width
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.minimal_width
