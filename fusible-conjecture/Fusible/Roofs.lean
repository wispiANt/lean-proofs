module

public import Fusible.CoarseMate
public import Fusible.Left
public import Fusible.JointWalk

@[expose] public section

/-! Roof geometry on the unreduced pair. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Roofs
open GapA2 Cell EnxLimit Freeze PredecessorRollback Joint
open Theorem6 (bit bit_pos bit_le bit_lt bit_succ)
noncomputable section

variable {C n D k H : ℕ} {P v F g : ℚ}

theorem exact_height (row : InputN C P v F g n) (kh : k < hmax g) :
    ¬ EnxLimit.Grid g k := by
  intro h
  exact RunLow32.not_succ_of_grid (q := hmax g-1) (by omega)
    (gUp h (by omega)) row.sg

theorem scale (kh : k ≤ H) : (2:ℚ)^(H-k) * bit H = bit k := by
  unfold bit
  rw [show (2:ℚ)^H = 2^k * 2^(H-k) by rw [← pow_add,Nat.add_sub_of_le kh]]
  field_simp

/-- Subtracting a coarser floor preserves the odd last digit. -/
theorem offsets (row : InputN C P v F g n) (kh : k < hmax g) :
    ∃ a b : ℕ, a % 2 = 1 ∧ b % 2 = 1 ∧ a+b = 2^(hmax g-k) ∧
      g = gridFloor g k + a * bit (hmax g) ∧
      roofAt g k = g + b * bit (hmax g) := by
  let H := hmax g
  have le : k ≤ H-1 := by unfold H; omega
  have pos := bit_pos H
  have off := exact_height row kh
  have val := gSub (Splits.gridF row.split.right le_rfl)
    (gUp (gridFloor_grid g k) kh.le)
  obtain ⟨z,hz⟩ := val
  have step : g - gridFloor g k = (z:ℚ) * bit H := by
    rw [hz]; unfold H bit; ring
  have zp : 0 < (z:ℚ) := pos_of_mul_pos_left
    (step ▸ sub_pos.mpr (gridFloor_lt off) : 0 < (z:ℚ) * bit H) pos.le
  have zn : 0 < z := by exact_mod_cast zp
  obtain ⟨a,ha⟩ := Int.eq_ofNat_of_zero_le zn.le
  rw [ha,Int.cast_natCast] at step
  have odd : a % 2 = 1 := by
    by_contra bad
    have even : (a:ℚ) = (↑(a/2 : ℕ) : ℚ)*2 := by
      exact_mod_cast (by omega : a = a/2*2)
    have hh : H-1+1 = H := by unfold H; omega
    have tick := bit_succ (H-1)
    rw [hh] at tick
    have grid : EnxLimit.Grid (g - gridFloor g k) (H-1) := by
      refine ⟨↑(a/2 : ℕ),?_⟩
      rw [step,even,tick,Int.cast_natCast]
      unfold bit
      ring
    apply exact_height row (show H-1 < hmax g by unfold H; omega)
    simpa using gAdd grid (gUp (gridFloor_grid g k) le)
  have sc := scale (H := H) kh.le
  have lt : (a:ℚ) < 2^(H-k) := by
    apply (mul_lt_mul_iff_left₀ pos).mp
    rw [← step,sc]
    linarith [lt_gridFloor_add g k]
  have small : a < 2^(H-k) := by exact_mod_cast lt
  let b := 2^(H-k)-a
  have sum : a+b = 2^(H-k) := Nat.add_sub_of_le small.le
  have bo : b % 2 = 1 := by
    rw [show H-k = H-k-1+1 by unfold H; omega,pow_succ] at sum
    omega
  have add : (a:ℚ)+b = 2^(H-k) := by exact_mod_cast sum
  rw [← add,add_mul] at sc
  change ∃ a b : ℕ, a % 2 = 1 ∧ b % 2 = 1 ∧ a+b = 2^(H-k) ∧
    g = gridFloor g k + a * bit H ∧ roofAt g k = g + b * bit H
  exact ⟨a,b,odd,bo,sum,by linarith,by unfold roofAt; linarith⟩

theorem arm_sum (row : InputN C P v F g n) :
    F + g = Z v + ref P v n - gapOf v / 2^n := by
  rw [ref_value]
  linarith [row.split.value]

theorem parent (row : InputN C P v F g n) : v+1 ≤ P := by
  have := (window_iff row.iv.1 P n).mp row.iv
  have eq := arm_sum row
  unfold Z at eq
  have small : gapOf v / 2^n ≤ gapOf v :=
    div_le_self (gapOf_pos v).le (one_le_pow₀ (by norm_num))
  linarith [row.split.value,this.1]

theorem floor_lower (row : InputN C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D)
    {x : ℚ} (high : Z v ≤ x) (dk : D ≤ k) : 2 ≤ gridFloor x k - bit k := by
  have small : bit D ≤ 4 * gapOf v := by
    have bound : gapOf v / 2^n ≤ gapOf v :=
      div_le_self (gapOf_pos v).le (one_le_pow₀ (by norm_num))
    rcases w.2.2.2.2 with ⟨_,_,_,_,lt,_⟩ | ⟨_,_,_,eq⟩ | ⟨_,_,eq⟩
    · linarith [gapOf_pos v]
    · linarith [gapOf_pos v]
    · exact eq.le
  have two : EnxLimit.Grid 2 (hmax v) := by
    simpa using Theorem6.BandT.grid_nat 2 (hmax v)
  have sep : 2 + 2 * gapOf v ≤ v := by
    rw [Splits.two_gap]
    exact gStep two (Splits.gridF row.iv.1 le_rfl) row.band
  have start : 2 + bit k ≤ x := by
    unfold Z at high
    linarith [bit_le dk]
  have base : EnxLimit.Grid (2 + bit k) k :=
    gAdd (by simpa using Theorem6.BandT.grid_nat 2 k) (grid_bit k)
  by_contra! bad
  have step : gridFloor x k + bit k ≤ 2 + bit k :=
    gStep (gridFloor_grid x k) base (by linarith)
  linarith [lt_gridFloor_add x k]

/-- At bottom the strict inequality g > L saves a whole u tick. In
particular F itself, including its suffix, stays below the half-grid cap. -/
theorem bottom_arms (row : InputN C P v F g 0)
    (cap : bit (hmax g) ≤ gapOf v)
    (small : ref P v 0 - (v+1-gapOf v) < bit (hmax g)) :
    F < v+1-2*gapOf v ∧ g ≤ v+1-2*gapOf v := by
  have vh : hmax v ≤ hmax g := by
    have : hmax v+1 ≤ hmax g := le_of_not_gt fun bad => (bit_lt bad).not_ge cap
    omega
  have gv := Splits.gridF row.iv.1 vh
  have gm : EnxLimit.Grid (2*gapOf v) (hmax g) := by
    rw [Splits.two_gap]; exact gPow _ _ vh
  have gg := Splits.gridF row.split.right le_rfl
  have lt : Z v < g := row.high.2.lt_of_ne (by
    intro e
    exact (SE1.runlim_ns row.iv.1).2.2 (e.symm ▸ row.sg : IsSucc (Z v)))
  have step : Z v + bit (hmax g) ≤ g := gStep (gAdd gv gm) gg lt
  have lower : v+2*gapOf v ≤ F := row.high.1
  have eq := arm_sum row
  rw [pow_zero,div_one] at eq
  unfold Z at eq step
  refine ⟨by linarith, le_of_not_gt fun bad => ?_⟩
  have jump : v+1-2*gapOf v + bit (hmax g) ≤ g :=
    gStep (gSub (gAdd gv (gOne _)) gm) gg bad
  linarith


theorem upper (row : InputN C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D)
    (start : min D (hmax v+1+n) ≤ k) :
    roofAt F k ≤ v+1 ∧ roofAt g k ≤ v+1 := by
  have gv := Splits.gridF row.iv.1 (le_refl _)
  have top := gAdd gv (gOne _)
  have eq := arm_sum row
  obtain ⟨_,hi⟩ := (window_iff row.iv.1 P n).mp row.iv
  have dpos : 0 < gapOf v / 2^n := div_pos (gapOf_pos v) (by positivity)
  by_cases fine : hmax v ≤ k
  · have bound (x : ℚ) (lt : x < v+1) : roofAt x k ≤ v+1 :=
      gStep (gridFloor_grid x k) (gUp top fine) ((gridFloor_le x k).trans_lt lt)
    exact ⟨bound F (by linarith [row.high.2]),bound g (by linarith [row.high.1])⟩
  have dk : D ≤ k := by omega
  have large : 2*gapOf v < bit D := by
    rw [Splits.two_gap]
    exact bit_lt (by omega)
  have dm : gapOf v / 2^n ≤ gapOf v :=
    div_le_self (gapOf_pos v).le (one_le_pow₀ (by norm_num))
  rcases w.2.2.2.2 with ⟨_,_,_,_,lt,_⟩ | ⟨_,_,_,wd⟩ | ⟨rfl,small,wd⟩
  · linarith [gapOf_pos v]
  · linarith
  rw [pow_zero,div_one] at small
  obtain ⟨f,g'⟩ := bottom_arms row w.1 small
  have bound (x : ℚ) (strict : gridFloor x k < v+1-2*gapOf v) :
      roofAt x k ≤ v+1 := by
    by_contra! bad
    have step : v+1 + 2*gapOf v ≤ roofAt x k := by
      rw [Splits.two_gap]
      exact gStep top (gUp (roof_grid x k) (by omega)) bad
    unfold roofAt at step
    linarith [bit_le dk]
  have kh : k < hmax g := by
    have := w.2.2.1
    have := w.2.2.2.1
    omega
  exact ⟨bound F ((gridFloor_le F k).trans_lt f),
    bound g ((gridFloor_lt (exact_height row kh)).trans_le g')⟩

theorem initial (row : InputN C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D) :
    LeftRows.InitialRoofs v g D := by
  refine ⟨floor_lower row w row.high.2 le_rfl, (upper row w (min_le_left _ _)).2, ?_⟩
  obtain ⟨a,b,ao,bo,s,hg,_⟩ := offsets row (show D < hmax g by have := w.2.2.1; omega)
  refine ⟨a,b,ao,bo,s,?_⟩
  rw [show (a:ℚ)/2^(hmax g) = a * bit (hmax g) by unfold bit; ring]
  exact hg

theorem selected (m : MinimalFailure.Minimal C P v F g n) :
    ∃ D, CoarseMate.Surv v (ref P v n) g n D ∧ CoarseMate.Missing g D ∧
      LeftRows.InitialRoofs v g D := by
  obtain ⟨D,s,miss,_⟩ := CoarseMate.minimal_width m
  exact ⟨D,s,miss,initial m.failed.row s.1⟩


/-- Uniqueness of the power of two in the carry witness. -/
theorem valuation_le {i j : ℕ} {a b : ℤ}
    (e : (2*a+1)*2^i = (2*b+1)*2^j) : i ≤ j := by
  by_contra! bad
  rw [show i = (i-j-1+1)+j by omega,pow_add,pow_succ,← mul_assoc] at e
  have h := mul_right_cancel₀ (by positivity : (2:ℤ)^j ≠ 0) e
  rw [← mul_assoc] at h
  omega

/-- Read the natural-floor integration table at its own D. No residue
information is needed for rounding. -/
theorem width_of_table (row : InputN C P v F g n)
    (s :
      let u := bit (hmax g)
      let d := gapOf v / 2^n
      let f := ref P v n - (v+1-d)
      let b := ⌊ref P v n / u⌋₊
      let good := ¬ ⌊bit D / u⌋₊ ∣ (⌊g / u⌋₊ + 1)
      u ≤ gapOf v ∧ u ≤ d ∧
        ((u < d ∧ u ≤ f ∧ 4 ∣ b ∧
          (∃ k a : ℕ, b = 2^k * (2*a+1) ∧ bit D = u * 2^k) ∧ good) ∨
         (u < d ∧ f < u ∧ 1 ≤ n ∧ bit D = 2*d ∧ good) ∨
         (n = 0 ∧ f < u ∧ bit D = 4*gapOf v))) :
    CoarseMate.Width v (ref P v n) n (hmax g) D := by
  let M := hmax v+1+n
  let H := hmax g
  let r := ref P v n
  let d := gapOf v / 2^n
  have dm : d = bit M := (Splits.pw_add _ _).symm
  obtain ⟨cap,ud,cases⟩ := s
  refine ⟨cap,ud,?_⟩
  rcases cases with ⟨lt,room,four,⟨i,a,odd,wd⟩,_⟩ | ⟨lt,small,hn,wd,_⟩ | ⟨zero,small,wd⟩
  · obtain ⟨lo,hi⟩ := (window_iff row.iv.1 P n).mp row.iv
    have rp : 0 ≤ r := by
      have dm' : d ≤ gapOf v := div_le_self (gapOf_pos v).le (one_le_pow₀ (by norm_num))
      have one : gapOf v ≤ 1 := by
        change bit (hmax v+1) ≤ 1
        simpa [bit] using bit_le (Nat.zero_le (hmax v+1))
      change v+1-d ≤ r at lo
      linarith [row.band]
    have cast := Int.natCast_floor_eq_floor (div_nonneg rp (bit_pos H).le)
    have div4 : (4:ℤ) ∣ ⌊r / bit H⌋ := by rw [← cast]; exact_mod_cast four
    have fac : ⌊r / bit H⌋ = (2*(a:ℤ)+1)*2^i := by
      rw [← cast,mul_comm]
      exact_mod_cast odd
    have grid : EnxLimit.Grid (v+1) M :=
      gAdd (Splits.gridF row.iv.1 (by unfold M; omega)) (gOne _)
    obtain ⟨E,b,me,eh,eq,ed,ef,_⟩ := CoarseMate.carry_witness (r := r) grid
      (dm ▸ lt : bit H < bit M) (by rw [← dm]; exact room) hi div4
    have same : i = H-E :=
      le_antisymm (valuation_le (fac.symm.trans eq)) (valuation_le (eq.symm.trans fac))
    have bits : bit D = bit E := by
      change bit D = bit H * 2^i at wd
      rw [wd,same,mul_comm,scale (by omega : E ≤ H)]
    have de : D = E := le_antisymm
      (le_of_not_gt fun h => (bit_lt h).ne bits)
      (le_of_not_gt fun h => (bit_lt h).ne bits.symm)
    subst D
    rw [← dm] at ed ef
    exact ⟨eh,show M ≤ E+2 by omega,.inl ⟨lt,room,div4,⟨b,eq⟩,ed,ef⟩⟩
  · have mh : M < H := lt_of_not_ge fun bad => lt.not_ge (dm.symm ▸ bit_le bad : d ≤ bit H)
    have bits : bit (D+1) = bit M := by rw [bit_succ,← dm,wd]; unfold d; ring
    have md : D+1 = M := le_antisymm
      (le_of_not_gt fun h => (bit_lt h).ne bits)
      (le_of_not_gt fun h => (bit_lt h).ne bits.symm)
    exact ⟨show D+2 ≤ H by omega,show M ≤ D+2 by omega,.inr (.inl ⟨lt,small,hn,wd⟩)⟩
  · have vh : hmax v+1 ≤ hmax g := le_of_not_gt fun bad => (bit_lt bad).not_ge cap
    have bits : bit (D+2) = bit (hmax v+1) := by
      change bit (D+1+1) = gapOf v
      rw [bit_succ,bit_succ,wd]
      ring
    have vd : D+2 = hmax v+1 := le_antisymm
      (le_of_not_gt fun h => (bit_lt h).ne bits)
      (le_of_not_gt fun h => (bit_lt h).ne bits.symm)
    exact ⟨by omega,by omega,.inr (.inr ⟨zero,small,wd⟩)⟩

/-- Integration.FirstRoof with its transparent predicates expanded.
Missing remains a premise for compatibility with the consumer. -/
theorem firstRoof {C n D : ℕ} {P v F g : ℚ} (m : MinimalFailure.Minimal C P v F g n)
    (s :
      let u := bit (hmax g)
      let d := gapOf v / 2^n
      let f := ref P v n - (v+1-d)
      let b := ⌊ref P v n / u⌋₊
      let good := ¬ ⌊bit D / u⌋₊ ∣ (⌊g / u⌋₊ + 1)
      u ≤ gapOf v ∧ u ≤ d ∧
        ((u < d ∧ u ≤ f ∧ 4 ∣ b ∧
          (∃ k a : ℕ, b = 2^k * (2*a+1) ∧ bit D = u * 2^k) ∧ good) ∨
         (u < d ∧ f < u ∧ 1 ≤ n ∧ bit D = 2*d ∧ good) ∨
         (n = 0 ∧ f < u ∧ bit D = 4*gapOf v)))
    (_miss : ¬ IsFusible (g - bit D + bit (hmax g))) :
    LeftRows.InitialRoofs v g D :=
  initial m.failed.row (width_of_table m.failed.row s)


/-! ### Removing the suffix -/

theorem suffix_eq (x : ℚ) (H : ℕ) :
    x - bit H * ⌊x / bit H⌋ = x - gridFloor x H := by
  rw [show x / bit H = x * 2^H by unfold bit; field_simp]
  unfold gridFloor bit
  ring

theorem suffix_bounds {x θ : ℚ} (e : θ = x - bit H * ⌊x / bit H⌋) :
    0 ≤ θ ∧ θ < bit H := by
  rw [e,suffix_eq]
  exact ⟨sub_nonneg.mpr (gridFloor_le x H),by linarith [lt_gridFloor_add x H]⟩

theorem carry_grid {r : ℚ} {a : ℤ} (dh : D ≤ H)
    (fac : ⌊r / bit H⌋ = (2*a+1)*2^(H-D)) :
    gridFloor r H = ((2*a+1:ℤ):ℚ) * bit D := by
  have eq := suffix_eq r H
  rw [fac] at eq
  have h : bit H * (↑((2*a+1)*2^(H-D) : ℤ) : ℚ) = gridFloor r H := by linarith
  rw [← h,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← scale dh]
  ring

theorem aligned (row : InputN C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D)
    {θ : ℚ} (tail :
      let f := ref P v n - (v+1-gapOf v / 2^n)
      θ = f - bit (hmax g) * ⌊f / bit (hmax g)⌋) :
    EnxLimit.Grid (F+g-θ) D := by
  let M := hmax v+1+n
  let H := hmax g
  let d := gapOf v / 2^n
  let r := ref P v n
  let f := r - (v+1-d)
  have dm : d = bit M := (Splits.pw_add _ _).symm
  have dh : D+2 ≤ H := w.2.2.1
  have sum : F+g = v+2*gapOf v + r - d := arm_sum row
  have offset : f = r - (v+1-d) := rfl
  have low : 0 ≤ f := sub_nonneg.mpr ((window_iff row.iv.1 P n).mp row.iv).1
  have rem : θ = f - gridFloor f H := tail.trans (suffix_eq f H)
  have tiny (small : f < bit H) : θ = f := by
    have zero : EnxLimit.Grid 0 H := ⟨0,by simp⟩
    rw [rem,gridFloor_eq zero low (by simpa using small),sub_zero]
  have gv := Splits.gridF row.iv.1 (le_refl _)
  have gm : EnxLimit.Grid (2*gapOf v) (hmax v) := by
    rw [Splits.two_gap]; exact grid_bit _
  rcases w.2.2.2.2 with ⟨_,_,_,⟨a,fac⟩,lt,_⟩ | ⟨_,small,hn,wd⟩ | ⟨zero,small,wd⟩
  · have md : M < D := lt_of_not_ge fun bad => lt.not_ge (dm.symm ▸ bit_le bad : d ≤ bit D)
    have vd : hmax v ≤ D := by unfold M at md; omega
    have gd : EnxLimit.Grid d D := dm.symm ▸ gUp (grid_bit M) md.le
    have base := gSub (gAdd (gUp gv vd) (gOne _)) gd
    have bounds : 0 ≤ θ ∧ θ < bit H := suffix_bounds (x := f) tail
    have gr : EnxLimit.Grid (r-θ) H := by
      rw [show r-θ = v+1-d + gridFloor f H by linarith]
      exact gAdd (gUp base (by omega)) (gridFloor_grid _ _)
    have cut : gridFloor r H = r-θ :=
      gridFloor_eq gr (by linarith [bounds.1]) (by linarith [bounds.2])
    have coarse : EnxLimit.Grid (r-θ) D := by
      rw [← cut,carry_grid (by omega : D ≤ H) (a := a) fac]
      exact ⟨2*a+1,by unfold bit; ring⟩
    rw [show F+g-θ = v+2*gapOf v + (r-θ) - d by linarith]
    exact gSub (gAdd (gUp (gAdd gv gm) vd) coarse) gd
  · have bits : bit (D+1) = bit M := by rw [bit_succ,← dm,wd]; unfold d; ring
    have md : M ≤ D+1 := le_of_not_gt fun bad => (bit_lt bad).ne bits.symm
    have vd : hmax v ≤ D := by unfold M at md; omega
    have eq : bit D = 2*d := wd
    rw [tiny small,show F+g-f = v+(v+2*gapOf v)+1-bit D by linarith]
    exact gSub (gAdd (gUp (gAdd gv (gAdd gv gm)) vd) (gOne _)) (grid_bit _)
  · have vd : hmax v ≤ D+1 := by
      apply le_of_not_gt
      intro bad
      have lt : bit (hmax v) < bit (D+1) := bit_lt bad
      rw [bit_succ,wd] at lt
      have : 2*gapOf v = bit (hmax v) := Splits.two_gap _
      linarith
    have twice : EnxLimit.Grid (v+v) D := by
      obtain ⟨z,hz⟩ := gUp gv vd
      refine ⟨z,?_⟩
      rw [hz,pow_succ]; ring
    have d0 : d = gapOf v := by unfold d; rw [zero,pow_zero,div_one]
    rw [tiny small,show F+g-f = v+v+1 by linarith]
    exact gAdd twice (gOne _)


/-- The u-grid separation on the g side is strictly larger than θ.
Thus even F with its original suffix lies inside the opposite open cell. -/
theorem opposite {θ : ℚ} (row : InputN C P v F g n)
    (grid : EnxLimit.Grid (F+g-θ) k) (lo : 0 ≤ θ) (hi : θ < bit (hmax g))
    (kh : k < hmax g) :
    roofAt F k = F+g-θ-gridFloor g k ∧
    gridFloor (F-θ) k = gridFloor F k ∧
    gridFloor F k < F-θ ∧ F < roofAt F k := by
  have sep : gridFloor g k + bit (hmax g) ≤ g :=
    gStep (gUp (gridFloor_grid g k) kh.le) (Splits.gridF row.split.right le_rfl)
      (gridFloor_lt (exact_height row kh))
  have step := lt_gridFloor_add g k
  have base := gSub (gSub grid (gridFloor_grid g k)) (grid_bit k)
  have eq := gridFloor_eq (x := F) base (by linarith) (by linarith)
  have eq' := gridFloor_eq (x := F-θ) base (by linarith) (by linarith)
  exact ⟨by unfold roofAt; rw [eq]; ring,eq'.trans eq.symm,by linarith,lt_roof F k⟩

theorem tie_zero {θ : ℚ} (row : InputN C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D)
    (tail :
      let f := ref P v n - (v+1-gapOf v / 2^n)
      θ = f - bit (hmax g) * ⌊f / bit (hmax g)⌋)
    (tie : hmax g = hmax F) : θ = 0 := by
  have dh : D+2 ≤ hmax g := w.2.2.1
  have gr := gUp (aligned row w tail) (by omega : D ≤ hmax g)
  have sum := gAdd (Splits.gridF row.split.left tie.ge)
    (Splits.gridF row.split.right (le_refl _))
  have bounds := suffix_bounds (x := ref P v n - (v+1-gapOf v / 2^n)) (H := hmax g) tail
  apply le_antisymm _ bounds.1
  by_contra! pos
  have step : F+g-θ + bit (hmax g) ≤ F+g := gStep gr sum (by linarith)
  linarith [bounds.2]

/-- At every scale through 2u, both honest ceilings are occupied.
The floor and offset equations also identify the complementary digits. -/
theorem geometry (row : InputN C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D)
    (dk : D ≤ k) (kh : k < hmax g) :
    let H := hmax g
    let u := bit H
    let f := ref P v n - (v+1-gapOf v / 2^n)
    let θ := f - u * ⌊f / u⌋
    0 ≤ θ ∧ θ < u ∧ (hmax g = hmax F → θ = 0) ∧
    EnxLimit.Grid (F+g-θ) k ∧ gridFloor (F-θ) k = gridFloor F k ∧
    v+1 ≤ P ∧
    (∀ x, x = F ∨ x = g →
      2 ≤ gridFloor x k - bit k ∧ IsFusible (gridFloor x k) ∧
      gridFloor x k < x ∧ x < roofAt x k ∧ IsFusible (roofAt x k) ∧
      roofAt x k ≤ v+1) ∧
    ∃ a b : ℕ, a % 2 = 1 ∧ b % 2 = 1 ∧ a+b = 2^(H-k) ∧ pc a + pc b = H-k+1 ∧
      g = gridFloor g k + a*u ∧ roofAt g k = g + b*u ∧
      roofAt F k = F + a*u - θ ∧ F-θ = gridFloor F k + b*u := by
  intro H u f θ
  have bounds := suffix_bounds (x := f) (θ := θ) (H := H) rfl
  have grid := gUp (aligned (θ := θ) row w rfl) dk
  obtain ⟨eq,same,strict,_⟩ := opposite row grid bounds.1 bounds.2 kh
  have top := upper row w ((min_le_left _ _).trans dk)
  refine ⟨bounds.1,bounds.2,tie_zero row w rfl,grid,same,parent row,?_,?_⟩
  · have occ (x : ℚ) (fx : IsFusible x) (high : Z v ≤ x)
        (lt : gridFloor x k < x) (cap : roofAt x k ≤ v+1) :
        2 ≤ gridFloor x k - bit k ∧ IsFusible (gridFloor x k) ∧
        gridFloor x k < x ∧ x < roofAt x k ∧ IsFusible (roofAt x k) ∧
        roofAt x k ≤ v+1 := by
      have lower := floor_lower row w high dk
      have off : ¬ EnxLimit.Grid x k := fun gx =>
        lt.ne (gridFloor_eq gx le_rfl (lt_add_of_pos_right x (bit_pos k)))
      exact ⟨lower,floor_fus fx (by linarith [bit_pos k]),lt,lt_roof _ _,
        roof_fus fx fx.nonneg off,cap⟩
    intro x hx
    rcases hx with rfl | rfl
    · exact occ _ row.split.left row.high.1 (by linarith [bounds.1]) top.1
    · exact occ _ row.split.right row.high.2 (gridFloor_lt (exact_height row kh)) top.2
  · obtain ⟨a,b,ao,bo,s,ga,gb⟩ := offsets row kh
    change g = gridFloor g k + a*u at ga
    change roofAt g k = g + b*u at gb
    refine ⟨a,b,ao,bo,s,complementary_odd_numerator_weight ao s,ga,gb,by linarith,?_⟩
    unfold roofAt at eq gb
    linarith

theorem moves (row : InputN C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D)
    (dk : D ≤ k) (kh : k+1 < hmax g) :
    (roofAt F (k+1) = roofAt F k - bit (k+1) ∧
      roofAt g (k+1) = roofAt g k) ∨
    (roofAt F (k+1) = roofAt F k ∧
      roofAt g (k+1) = roofAt g k - bit (k+1)) := by
  let f := ref P v n - (v+1-gapOf v / 2^n)
  let θ := f - bit (hmax g) * ⌊f / bit (hmax g)⌋
  have bounds := suffix_bounds (x := f) (θ := θ) (H := hmax g) rfl
  have grid := gUp (aligned (θ := θ) row w rfl) dk
  have here := (opposite row grid bounds.1 bounds.2 (by omega)).1
  have next := (opposite row (gUp grid (Nat.le_succ k)) bounds.1 bounds.2 kh).1
  rcases dig_cases g (k+1) with h | h
  · right
    refine ⟨?_,roof_zero h⟩
    rw [next,here,gridFloor_succ,h]
    simp
  · left
    refine ⟨?_,roof_one h⟩
    rw [next,here,gridFloor_succ,h]
    push_cast
    ring


/-- A half choice at k+1 is unchanged by discarding the suffix. -/
theorem half_choice (row : InputN C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D)
    (dk : D ≤ k) (kh : k+1 < hmax g) :
    let u := bit (hmax g)
    let f := ref P v n - (v+1-gapOf v / 2^n)
    let θ := f - u * ⌊f / u⌋
    dig (F-θ) (k+1) = dig F (k+1) ∧ dig F (k+1) + dig g (k+1) = 1 := by
  intro u f θ
  have bounds := suffix_bounds (x := f) (θ := θ) (H := hmax g) rfl
  have grid := gUp (aligned (θ := θ) row w rfl) dk
  have here := opposite row grid bounds.1 bounds.2 (by omega)
  have next := opposite row (gUp grid (Nat.le_succ k)) bounds.1 bounds.2 kh
  have d := next.2.1
  rw [gridFloor_succ,gridFloor_succ,here.2.1] at d
  have pos := bit_pos (k+1)
  have same := mul_right_cancel₀ pos.ne' (add_left_cancel d)
  refine ⟨by exact_mod_cast same,?_⟩
  rcases moves row w dk kh with ⟨f0,g1⟩ | ⟨f1,g0⟩
  · rcases dig_cases F (k+1) with h | h
    · rcases dig_cases g (k+1) with h' | h'
      · linarith [roof_zero h']
      · omega
    · linarith [roof_one h]
  · rcases dig_cases F (k+1) with h | h
    · linarith [roof_zero h]
    · rcases dig_cases g (k+1) with h' | h'
      · omega
      · linarith [roof_one h']

/-- The endpoints at 2u. There is no refinement assertion from 2u to u. -/
theorem last_scale (row : InputN C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D) :
    let H := hmax g
    let u := bit H
    let f := ref P v n - (v+1-gapOf v / 2^n)
    let θ := f - u * ⌊f / u⌋
    roofAt g (H-1) = g + u ∧ roofAt F (H-1) = F + u - θ := by
  intro H u f θ
  have dh : D+2 ≤ H := w.2.2.1
  obtain ⟨_,_,_,_,_,_,_,a,b,ao,bo,s,_,_,eg,ef,_⟩ :=
    geometry row w (k := H-1) (by omega) (show H-1 < H by omega)
  change a+b = 2^(H-(H-1)) at s
  rw [show H-(H-1) = 1 by omega,pow_one] at s
  rw [show b = 1 by omega,Nat.cast_one,one_mul] at eg
  rw [show a = 1 by omega,Nat.cast_one,one_mul] at ef
  exact ⟨eg,ef⟩

/-- Reuse exactly the width from the first orientation. No swapped
minimality, limit assumption, or normalization witness is required. -/
theorem both_initial (m : MinimalFailure.Minimal C P v F g n) :
    ∃ D, CoarseMate.Surv v (ref P v n) g n D ∧ CoarseMate.Missing g D ∧
      LeftRows.InitialRoofs v g D ∧
      (hmax g = hmax F → CoarseMate.Surv v (ref P v n) F n D ∧
        CoarseMate.Missing F D ∧ LeftRows.InitialRoofs v F D) := by
  obtain ⟨D,s,miss,swap⟩ := CoarseMate.minimal_width m
  refine ⟨D,s,miss,initial m.failed.row s.1,fun tie => ?_⟩
  obtain ⟨t,mf⟩ := swap tie
  exact ⟨t,mf,initial (CoarseMate.reversed_cap m tie).1 t.1⟩


end
end FusibleNumber.TheoremC.HeightBridge.EB.Roofs

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.exact_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.scale
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.offsets
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.arm_sum
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.parent
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.floor_lower
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.bottom_arms
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.upper
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.initial
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.selected
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.valuation_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.width_of_table
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.firstRoof
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.suffix_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.suffix_bounds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.carry_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.aligned
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.opposite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.tie_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.geometry
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.moves
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.half_choice
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.last_scale
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.both_initial
