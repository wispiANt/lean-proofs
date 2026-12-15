module

public import Fusible.TallestResidual

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_succ bit_lt bit_le)
open Theorem6.GridCredit
noncomputable section

variable {C : ℕ} {P v F g : ℚ} {n : ℕ}

/-- The mate can be any occupied point below the right operand.
Only the strictly earlier parent is passed to IH. -/
theorem earlier_mate (row : InputN C P v F g n) (ih : IH P)
    {p Q : ℚ} {j : ℕ} (fp : IsFusible p) (pg : p < g) (leg : |F-p| < 1)
    (val : Q = (F+p+1)/2) (iv : InIv v (S v) Q j) :
    F < Q ∧ Q < P ∧ IsFusible Q ∧ hmax F + 1 ≤ hmax Q ∧
    IsFusible (ref Q v j) ∧ hmax F ≤ hmax (ref Q v j) := by
  have fq : F < Q := by rw [val]; exact fuse_gt_left leg
  have qp : Q < P := by linarith [row.split.value]
  obtain ⟨occ,ht,_⟩ := Splits.fuse_lb row.split.left fp leg val
  obtain ⟨fy,eq⟩ := ih Q occ qp v (S v) j iv
  change hmax Q = hmax (ref Q v j) + 1 at eq
  exact ⟨fq,qp,occ,ht,fy,by omega⟩

/-- The affine partner formula, even outside the window. -/
theorem ref_value (q v : ℚ) (j : ℕ) :
    ref q v j = 2*q - 1 - Z v + gapOf v / 2^j := by
  unfold ref partner S Z
  ring

/-- The closed bottom and open top of a window in partner coordinates. -/
theorem window_iff (fv : IsFusible v) (q : ℚ) (j : ℕ) :
    InIv v (S v) q j ↔
    v + 1 - gapOf v / 2^j ≤ ref q v j ∧ ref q v j < v + 1 := by
  have diff : S v - v = gapOf v := by unfold S; ring
  have half : (S v - v) / 2^(j+1) = gapOf v / 2^j / 2 := by
    rw [diff, pow_succ]; ring
  rw [ref_value]
  constructor
  · intro h
    have lo := h.2.2.2.2.1
    have hi := h.2.2.2.2.2
    rw [diff] at lo
    rw [half] at hi
    unfold S at lo hi
    unfold Z
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    refine ⟨fv,(succ_eq fv).1,lt_add_of_pos_right _ (gapOf_pos v),(succ_eq fv).2,?_⟩
    rw [Set.mem_Ico,half,diff]
    unfold S
    unfold Z at lo hi
    constructor <;> linarith

/-- The run limit lies below the predecessor. Both operands lie above
the limit and below v+1, so lowering the mate preserves strict legality. -/
theorem predecessor (row : InputN C P v F g n) :
    let p := g - bit (hmax g)
    IsFusible p ∧ Z v ≤ p ∧ p < g ∧ |F-p| < 1 := by
  obtain ⟨p,fp,sp⟩ := row.sg
  have ht : hmax g = hmax p + 1 := by rw [sp]; exact hmax_succ fp
  have tick : bit (hmax g) = gapOf p := by rw [ht]; rfl
  have pred : g - bit (hmax g) = p := by rw [tick,sp]; ring
  have lp : Z v ≤ p := Theorem6.limit_le_pred (SE1.runlim_ns row.iv.1) fp
    (show Z v ≤ S p by rw [← show g = S p from sp]; exact row.high.2)
  have pg : p < g := by linarith [gapOf_pos p]
  have rt := ((window_iff row.iv.1 P n).mp row.iv).2
  have lower := row.high.1
  have arms : F < v+1 ∧ g < v+1 := by
    have sum := row.split.value
    have pos : 0 < gapOf v / 2^n := div_pos (gapOf_pos _) (by positivity)
    rw [ref_value] at rt
    constructor <;> linarith [row.high.2]
  have vz : v < Z v := by unfold Z; linarith [gapOf_pos v]
  simp only [pred]
  refine ⟨fp,lp,pg,?_⟩
  rw [abs_lt]
  constructor <;> linarith [arms.1,arms.2]

/-- Choose a width by specifying its actual partner. The two inequalities
are exactly the interval test, including when the new parent is the bottom. -/
theorem visit (row : InputN C P v F g n) (ih : IH P) (j : ℕ) {y : ℚ}
    (loc : y = ref P v n - bit (hmax g) - gapOf v / 2^n + gapOf v / 2^j)
    (lo : v + 1 - gapOf v / 2^j ≤ y) (hi : y < v + 1) :
    IsFusible y ∧ hmax F ≤ hmax y := by
  let p := g - bit (hmax g)
  let Q := (F+p+1)/2
  have eq : ref Q v j = y := by
    rw [loc,ref_value,ref_value]
    dsimp [Q,p]
    linarith [row.split.value]
  have iv : InIv v (S v) Q j := by
    rw [window_iff row.iv.1, eq]
    exact ⟨lo,hi⟩
  obtain ⟨fp,_,pg,leg⟩ := predecessor row
  rw [← eq]
  exact (earlier_mate row ih fp pg leg rfl iv).2.2.2.2

/-- Equal ticks use the preceding window. Index zero is excluded. -/
theorem equal_price (row : InputN C P v F g n) (ih : IH P)
    (eq : bit (hmax g) = gapOf v / 2^n) (pos : 1 ≤ n) :
    hmax F ≤ hmax (ref P v n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  change bit (hmax g) = gapOf v / 2^(j+1) at eq
  have twice : gapOf v / 2^j = 2 * (gapOf v / 2^(j+1)) := by rw [pow_succ]; ring
  obtain ⟨lo,hi⟩ := (window_iff row.iv.1 P (j+1)).mp row.iv
  exact (visit (n := j+1) row ih j (y := ref P v (j+1)) (by linarith) (by linarith) hi).2

/-- The width u is realized at an earlier index. In particular u ≥ 2d,
with equality allowed, and the index may be zero when u = m. -/
theorem wide_index (v : ℚ) (n H : ℕ) (lt : gapOf v / 2^n < bit H)
    (cap : bit H ≤ gapOf v) :
    ∃ j < n, gapOf v / 2^j = bit H ∧ 2 * (gapOf v / 2^n) ≤ bit H := by
  have left : hmax v + 1 ≤ H := by
    by_contra! bad
    exact (bit_lt bad).not_ge cap
  have right : H < hmax v + 1 + n := by
    by_contra! bad
    have bound := bit_le bad
    rw [show bit (hmax v + 1 + n) = gapOf v / 2^n from Splits.pw_add _ _] at bound
    exact lt.not_ge bound
  refine ⟨H - (hmax v + 1),by omega,?_,?_⟩
  · unfold gapOf bit
    rw [← Splits.pw_add,Nat.add_sub_of_le left]
  · have h := bit_le (show H+1 ≤ hmax v+1+n by omega)
    rw [bit_succ H, show bit (hmax v+1+n) = gapOf v / 2^n from Splits.pw_add _ _] at h
    linarith

theorem wide_visit (row : InputN C P v F g n) (ih : IH P)
    (lt : gapOf v / 2^n < bit (hmax g)) (cap : bit (hmax g) ≤ gapOf v) :
    IsFusible (ref P v n - gapOf v / 2^n) ∧ hmax F ≤ hmax (ref P v n - gapOf v / 2^n) := by
  obtain ⟨j,_,width,room⟩ := wide_index v n _ lt cap
  obtain ⟨lo,hi⟩ := (window_iff row.iv.1 P n).mp row.iv
  apply visit row ih j
  · linarith
  · linarith
  · exact (sub_lt_self _ (div_pos (gapOf_pos _) (by positivity))).trans hi

/-- Incrementing a prefix ending in 0 adds one digit. Ending in 01
gives a neutral carry, which becomes a gain after one right shift.
All higher prefixes are unchanged after at most two shifts. -/
theorem shifted_count (M : ℕ) (ok : M % 4 ≠ 3) (s : ℕ) :
    pc (M / 2^s) + (if s = 0 ∧ M % 2 = 0 then 1 else 0) ≤ pc ((M+1) / 2^s) := by
  match s with
  | 0 =>
    simp only [Nat.pow_zero,Nat.div_one]
    rw [pc_rec M,pc_rec (M+1), pc_rec (M/2),pc_rec ((M+1)/2),
      show (M+1)/2/2 = M/2/2 by omega]
    split <;> omega
  | 1 =>
    simp only [Nat.pow_one]
    rw [pc_rec (M/2),pc_rec ((M+1)/2), show (M+1)/2/2 = M/2/2 by omega]
    split <;> omega
  | s+2 =>
    have eq : (M+1)/4 = M/4 := by omega
    rw [Nat.pow_add, Nat.mul_comm (2^s), ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [show (2:Nat)^2 = 4 by decide,eq]
    simp

/-- Resolve both deficits at the grid of r refined to include column H.
The scaled remainder X belongs to (0,1], so both counts have the
same suffix even when X = 1. -/
theorem deficit_credit {r : ℚ} {H M : ℕ} (fr : IsFusible r)
    (lo : (M:ℚ) < ((C:ℚ)+1-r)*2^H) (hi : ((C:ℚ)+1-r)*2^H ≤ M+1)
    (ok : M % 4 ≠ 3) :
    PrefixCredit C (r-bit H) r (max H (hmax r)) (if M % 2 = 0 then 1 else 0) := by
  let Y := (C:ℚ)+1-r
  let X := Y*2^H - M
  let a := max H (hmax r)
  have xp : 0 < X := sub_pos.mpr lo
  have xu : X ≤ 1 := by dsimp [X,Y]; linarith
  have gy : EnxLimit.Grid Y a := gSub
    (gAdd (Theorem6.BandT.grid_nat C a) (gOne a)) (Splits.gridF fr (le_max_right _ _))
  have lhs : (C:ℚ)+1-(r-bit H) = Y+bit H := by dsimp [Y]; ring
  have den : (0:ℚ) < 2^H := by positivity
  have yval : Y = ((M:ℚ)+X)/2^H := by
    rw [eq_div_iff den.ne']; dsimp [X]; ring
  have xval : Y+bit H = (((M+1:ℕ):ℚ)+X)/2^H := by
    unfold bit
    rw [eq_div_iff den.ne']; push_cast; dsimp [X]; field_simp; ring
  have counts (k : ℕ) :
      cnt Y (-(k:ℤ)) + (if k ≥ H ∧ M % 2 = 0 then 1 else 0) ≤
      cnt (Y+bit H) (-(k:ℤ)) := by
    have h := shifted_count M ok (-(k:ℤ)+H).toNat
    simp only [show (-(k:ℤ)+H).toNat = 0 ↔ k ≥ H by omega] at h
    rw [xval,yval,cnt_scale,cnt_scale,cnt_nat_add _ xp xu,cnt_nat_add _ xp xu]
    omega
  simp only [PrefixCredit,lhs]
  refine ⟨gAdd gy (gPow _ _ (le_max_left _ _)),gy,?_,?_⟩
  · intro k _
    exact (Nat.le_add_right _ _).trans (counts k)
  · simpa only [show a ≥ H from le_max_left _ _,true_and] using counts a

/-- At the d-column the integer part contributed by C-v is even.
The upper endpoint of the remainder interval is included. -/
theorem wide_credit (row : InputN C P v F g n) (ih : IH P) :
    PrefixCredit C (ref P v n - gapOf v / 2^n) (ref P v n)
      (max (hmax v + 1 + n) (hmax (ref P v n))) 1 := by
  let K := hmax v + n
  let r := ref P v n
  have fr : IsFusible r := membership row.lim.1 row.iv ih
  have gd : EnxLimit.Grid ((C:ℚ)-v) K :=
    gSub (Theorem6.BandT.grid_nat C K) (Splits.gridF row.iv.1 (Nat.le_add_right _ _))
  obtain ⟨z,hz⟩ := gd
  have hz0 : 0 < z := by
    have h := sub_pos.mpr row.cut.2
    rw [hz,lt_div_iff₀ (by positivity),zero_mul] at h
    exact_mod_cast h
  obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le hz0.le
  rw [Int.cast_natCast] at hz
  have twice : ((C:ℚ)-v)*2^(K+1) = ((2*N:ℕ):ℚ) := by
    rw [hz,pow_succ]; push_cast; field_simp
  have idx : hmax v + 1 + n = K+1 := by dsimp [K]; omega
  have d : gapOf v / 2^n = bit (K+1) := by rw [← idx]; exact (Splits.pw_add _ _).symm
  obtain ⟨left,right⟩ := (window_iff row.iv.1 P n).mp row.iv
  rw [d] at left
  have den : (0:ℚ) < 2^(K+1) := by positivity
  have lo : ((2*N:ℕ):ℚ) < ((C:ℚ)+1-r)*2^(K+1) := by
    rw [← twice]; exact mul_lt_mul_of_pos_right (by dsimp [r]; linarith) den
  have hi : ((C:ℚ)+1-r)*2^(K+1) ≤ ((2*N:ℕ):ℚ)+1 := by
    rw [← twice,← sub_le_iff_le_add',← sub_mul,← le_div_iff₀ den]
    change (C:ℚ)+1-r-(C-v) ≤ bit (K+1)
    dsimp [r]; linarith
  rw [idx,d]
  simpa only [show 2*N % 2 = 0 by omega, if_true] using
    deficit_credit fr lo hi (by omega)

/-- Any actual window over v lands in the row's band. -/
theorem partner_band (row : InputN C P v F g n) {q : ℚ} {j : ℕ}
    (iv : InIv v (S v) q j) : (C:ℚ) + gapOf v ≤ ref q v j ∧ ref q v j < (C:ℚ)+1 := by
  have lower := gStep
    (gSub (Theorem6.BandT.grid_nat C (hmax v)) (gOne _))
    (Splits.gridF iv.1 le_rfl) row.cut.1
  have small := div_le_self (gapOf_pos v).le (show (1:ℚ) ≤ 2^j from one_le_pow₀ (by norm_num))
  obtain ⟨lo,hi⟩ := (window_iff iv.1 q j).mp iv
  constructor <;> linarith [Splits.two_gap v,gapOf_pos v,row.cut.2]

/-- Apply finite word credit to the price from the earlier mate.
Adjacency certifies the room needed to use IH at the successor. -/
theorem pay_credit (row : InputN C P v F g n) (ih : IH P) {y : ℚ} {a c : ℕ}
    (fy : IsFusible y) (ht : hmax F ≤ hmax y) (cy : (C:ℚ) ≤ y) (yr : y < ref P v n)
    (credit : PrefixCredit C y (ref P v n) a c) :
    hmax F + c ≤ hmax (ref P v n) := by
  have c1 : (1:ℚ) ≤ C := by linarith [row.band,row.cut.2]
  have fr : IsFusible (ref P v n) := membership row.lim.1 row.iv ih
  have sy : S y ≤ ref P v n := by
    by_contra! bad
    exact (succ_eq fy).2 _ fr ⟨yr,bad⟩
  have sr := (reference_bracket row ih).2.1
  have sp : S y < P := sy.trans_lt ((lt_add_of_pos_right _ (gapOf_pos (ref P v n))).trans sr)
  have rt := (partner_band row row.iv).2
  exact (Nat.add_le_add_right ht c).trans (prefix_height_credit ih (by exact_mod_cast c1)
    fy fr cy (cy.trans yr.le) (yr.trans rt) rt sp credit)

/-- Strict credit needs no attainment hypothesis. -/
theorem wide_price (row : InputN C P v F g n) (ih : IH P)
    (lt : gapOf v / 2^n < bit (hmax g)) (cap : bit (hmax g) ≤ gapOf v) :
    hmax F < hmax (ref P v n) := by
  obtain ⟨fy,ht⟩ := wide_visit row ih lt cap
  have cy : (C:ℚ) ≤ ref P v n - gapOf v / 2^n := by
    linarith [(partner_band row row.iv).1]
  exact pay_credit row ih fy ht cy (sub_lt_self _ (div_pos (gapOf_pos _) (by positivity)))
    (wide_credit row ih)

/-- On an attaining split, the canonical occupied split caps the reference.
In particular the strict wide case cannot occur on such a split. -/
theorem attaining_price (row : InputN C P v F g n) (ih : IH P)
    (att : hmax F + 1 = hmax P)
    (widths : (gapOf v / 2^n < bit (hmax g) ∧ bit (hmax g) ≤ gapOf v) ∨
      (bit (hmax g) = gapOf v / 2^n ∧ 1 ≤ n)) :
    hmax F = hmax (ref P v n) := by
  have fr : IsFusible (ref P v n) := membership row.lim.1 row.iv ih
  obtain ⟨leg,eq⟩ := Theorem6.window_fusion (v := v) (q := P) (n := n)
    (by simpa [Theorem6.edge,S,add_sub_cancel_left] using row.iv.2.2.2.2.1)
    (by simpa [Theorem6.edge,S,add_sub_cancel_left] using row.iv.2.2.2.2.2)
  have cap := (Splits.fuse_lb (Splits.sj_fus row.iv.1 (n+1)).1 fr leg eq.symm).2.2
  refine le_antisymm ?_ (by omega)
  rcases widths with ⟨lt,bound⟩ | ⟨same,pos⟩
  · exact (wide_price row ih lt bound).le
  · exact equal_price row ih same pos

/-- The requested weak price, in the caller's operand order. -/
theorem rollback_price (row : InputN C P v F g n) (ih : IH P)
    (att : hmax F + 1 = hmax P)
    (widths : (gapOf v / 2^n < bit (hmax g) ∧ bit (hmax g) ≤ gapOf v) ∨
      (bit (hmax g) = gapOf v / 2^n ∧ 1 ≤ n)) :
    hmax F ≤ hmax (ref P v n) :=
  (attaining_price row ih att widths).le

theorem loss_widths (row : InputN C P v F g n) (ih : IH P)
    (att : hmax F + 1 = hmax P) (loss : hmax (ref P v n) < hmax F)
    (cap : bit (hmax g) ≤ gapOf v) :
    bit (hmax g) < gapOf v / 2^n ∨ (n = 0 ∧ bit (hmax g) = gapOf v) := by
  rcases lt_trichotomy (bit (hmax g)) (gapOf v / 2^n) with lt | eq | gt
  · exact Or.inl lt
  · by_cases zero : n = 0
    · exact Or.inr ⟨zero,by simpa [zero] using eq⟩
    exact absurd (rollback_price row ih att (.inr ⟨eq,by omega⟩)) loss.not_ge
  exact absurd (rollback_price row ih att (.inl ⟨gt,cap⟩)) loss.not_ge

/-- Swap the attaining tie without imposing an order on the two operands. -/
theorem reversed_price (row : InputN C P v F g n) (ih : IH P)
    (att : hmax F + 1 = hmax P) (tie : hmax g = hmax F)
    (widths : (gapOf v / 2^n < bit (hmax g) ∧ bit (hmax g) ≤ gapOf v) ∨
      (bit (hmax g) = gapOf v / 2^n ∧ 1 ≤ n)) :
    hmax g ≤ hmax (ref P v n) := by
  have swap := attaining_swap row att ((attaining_succ_iff row att).mpr tie)
  rw [tie] at widths
  exact rollback_price swap ih (by omega) widths

theorem reversed_strict (row : InputN C P v F g n) (ih : IH P)
    (att : hmax F + 1 = hmax P) (tie : hmax g = hmax F)
    (lt : gapOf v / 2^n < bit (hmax g)) (cap : bit (hmax g) ≤ gapOf v) :
    hmax g < hmax (ref P v n) := by
  have swap := attaining_swap row att ((attaining_succ_iff row att).mpr tie)
  rw [tie] at lt cap
  exact wide_price swap ih lt cap

/-! Same-window interior. This part uses the ordinary floor of the
reference in u-units. -/

/-- Complement the floor to get the deficit prefix. When 4 does not
divide the floor, the prefix cannot end in 11. -/
theorem floor_credit {H : ℕ} {r : ℚ} (fr : IsFusible r) (rt : r < (C:ℚ)+1)
    (two : 2 ≤ H) (res : ¬ (4:ℤ) ∣ ⌊r / bit H⌋) :
    PrefixCredit C (r-bit H) r (max H (hmax r))
      (if (2:ℤ) ∣ ⌊r / bit H⌋ then 0 else 1) := by
  let b : ℤ := ⌊r / bit H⌋
  let N : ℤ := ((C:ℤ)+1)*2^H
  have val : (N:ℚ) = ((C:ℚ)+1)*2^H := by dsimp [N]; push_cast; rfl
  have div : (4:ℤ) ∣ N := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le two
    refine ⟨((C:ℤ)+1)*2^j,?_⟩
    dsimp [N]; rw [hj,pow_add]; ring
  have unit : r / bit H = r*2^H := by unfold bit; rw [div_div_eq_mul_div,div_one]
  have lower : (b:ℚ) ≤ r*2^H := by rw [← unit]; exact Int.floor_le _
  have upper : r*2^H < (b:ℚ)+1 := by rw [← unit]; exact Int.lt_floor_add_one _
  have bn : b < N := by
    have h : (b:ℚ) < N := by
      rw [val]; exact lower.trans_lt (mul_lt_mul_of_pos_right rt (by positivity))
    exact_mod_cast h
  obtain ⟨M,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ N-b-1 by omega)
  have cast : (N:ℚ)-b-1 = M := by exact_mod_cast hm
  have lo : (M:ℚ) < ((C:ℚ)+1-r)*2^H := by rw [sub_mul]; linarith
  have hi : ((C:ℚ)+1-r)*2^H ≤ M+1 := by rw [sub_mul]; linarith
  change ¬ (4:ℤ) ∣ b at res
  have ok : M % 4 ≠ 3 := by omega
  have credit := deficit_credit fr lo hi ok
  have parity : (if M % 2 = 0 then 1 else 0 : ℕ) = (if (2:ℤ) ∣ b then 0 else 1) := by
    split <;> split <;> omega
  rw [parity] at credit
  exact credit

/-- The same-window branch. Equality in the room test lands at
the closed bottom. Odd floors give strict credit, 2 mod 4 gives weak. -/
theorem interior_price (row : InputN C P v F g n) (ih : IH P)
    (narrow : bit (hmax g) < gapOf v / 2^n)
    (room : bit (hmax g) ≤ ref P v n - (v+1-gapOf v / 2^n))
    (res : ¬ (4:ℤ) ∣ ⌊ref P v n / bit (hmax g)⌋) :
    hmax F + (if (2:ℤ) ∣ ⌊ref P v n / bit (hmax g)⌋ then 0 else 1) ≤
      hmax (ref P v n) := by
  have up := bit_pos (hmax g)
  have rt := ((window_iff row.iv.1 P n).mp row.iv).2
  obtain ⟨fy,ht⟩ := visit row ih n (y := ref P v n - bit (hmax g))
    (by ring) (by linarith) (by linarith)
  have small := div_le_self (gapOf_pos v).le (show (1:ℚ) ≤ 2^n from one_le_pow₀ (by norm_num))
  have two : 2 ≤ hmax g := by
    by_contra! bad
    exact (narrow.trans_le small).not_ge (bit_le (show hmax g ≤ hmax v+1 by omega))
  obtain ⟨cr,top⟩ := partner_band row row.iv
  have fr : IsFusible (ref P v n) := membership row.lim.1 row.iv ih
  exact pay_credit row ih fy ht (by linarith) (sub_lt_self _ up)
    (floor_credit fr top two res)

theorem interior_weak (row : InputN C P v F g n) (ih : IH P)
    (narrow : bit (hmax g) < gapOf v / 2^n)
    (room : bit (hmax g) ≤ ref P v n - (v+1-gapOf v / 2^n))
    (res : ¬ (4:ℤ) ∣ ⌊ref P v n / bit (hmax g)⌋) :
    hmax F ≤ hmax (ref P v n) :=
  (Nat.le_add_right _ _).trans (interior_price row ih narrow room res)

/-- Residual widths under the cap, including the same-window extension. -/
theorem loss_filter (row : InputN C P v F g n) (ih : IH P)
    (att : hmax F + 1 = hmax P) (loss : hmax (ref P v n) < hmax F)
    (cap : bit (hmax g) ≤ gapOf v) :
    (n = 0 ∧ bit (hmax g) = gapOf v) ∨
    (bit (hmax g) < gapOf v / 2^n ∧
      (ref P v n - (v+1-gapOf v / 2^n) < bit (hmax g) ∨
        (4:ℤ) ∣ ⌊ref P v n / bit (hmax g)⌋)) := by
  rcases loss_widths row ih att loss cap with lt | bottom
  · refine Or.inr ⟨lt,?_⟩
    rcases lt_or_ge (ref P v n - (v+1-gapOf v / 2^n)) (bit (hmax g)) with edge | room
    · exact Or.inl edge
    exact Or.inr (Classical.byContradiction fun res => loss.not_ge (interior_weak row ih lt room res))
  · exact Or.inl bottom

end
end FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.earlier_mate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.ref_value
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.window_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.predecessor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.equal_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.wide_index
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.wide_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.shifted_count
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.deficit_credit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.wide_credit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.partner_band
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.pay_credit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.wide_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.attaining_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.rollback_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.loss_widths
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.reversed_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.reversed_strict
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.floor_credit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.interior_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.interior_weak
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PredecessorRollback.loss_filter
