-- `Integration`: the integration module, with the slots LowerFirst, MiddleR and EqualLiftN.
module

public import Fusible.Gain2
public import Fusible.Stage2
public import Fusible.JointWalk
public import Fusible.Individual
public import Fusible.Left
public import Fusible.Gain
public import Fusible.Big
public import Fusible.Walk6
public import Fusible.PositiveImports
public import Fusible.MarkGain
public import Fusible.Counts
public import Fusible.StageTransfer
public import Fusible.PredecessorRollback
public import Fusible.Floor
public import Fusible.Distance
public import Fusible.CoarseMate
public import Fusible.BottomTransport
public import Fusible.Translate

@[expose] public section

/-! Conditional composition on the named constants. The open propositions are
transparent types of ordinary arguments. No additional selection is made. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Integration
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Theorem6.GridCredit
open BigRows (Big LowStage)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {C n D l K H : ℕ} {P v F g X V θ r : ℚ}

-- Express the low bit by odd factorization.
def width (v : ℚ) (n : ℕ) := gapOf v / 2^n
def offset (P v : ℚ) (n : ℕ) := ref P v n - (v+1-width v n)
def tail (P v g : ℚ) (n : ℕ) :=
  offset P v n - bit (hmax g) * ⌊offset P v n / bit (hmax g)⌋
def up (x w : ℚ) : ℚ := w * ⌈x/w⌉
def Surv (P v g : ℚ) (n D : ℕ) : Prop :=
  let u := bit (hmax g)
  let d := width v n
  let f := offset P v n
  let b := ⌊ref P v n / u⌋₊
  let good := ¬ ⌊bit D / u⌋₊ ∣ (⌊g / u⌋₊ + 1)
  u ≤ gapOf v ∧ u ≤ d ∧
    ((u < d ∧ u ≤ f ∧ 4 ∣ b ∧
      (∃ k a : ℕ, b = 2^k * (2*a+1) ∧ bit D = u * 2^k) ∧ good) ∨
     (u < d ∧ f < u ∧ 1 ≤ n ∧ bit D = 2*d ∧ good) ∨
     (n = 0 ∧ f < u ∧ bit D = 4*gapOf v))

def Missing (g : ℚ) (D : ℕ) := ¬ IsFusible (g - bit D + bit (hmax g))

/-- The antecedent before the two Big tests, including strict loss in Failed.
The universally quantified depth test is about the same upper point throughout. -/
structure BaseRow (C : ℕ) (P v F g : ℚ) (n D l : ℕ) (X V : ℚ) : Prop where
  failed : Failed C P v F g n
  lim : Limit F
  short : hmax g < hmax F
  surv : Surv P v g n D
  missing : Missing g D
  start : D ≤ l
  deep : l+6 ≤ hmax g
  cap : hmax g ≤ 2*l+2
  high : Z v ≤ X
  grid : EnxLimit.Grid X l
  occupied : IsFusible X
  height : hmax X + 1 = hmax g
  succ : g = S X
  exactU : ExactOmega (X + bit l)
  belowU : X + bit l < P
  depths : ∀ E, LeastGrid (X + bit l) E →
    hmax g + 1 = hmax (X + bit l) + 2*(l-E) ∧ (InfiniteLeftRank X ↔ E = l)
  half : InfiniteLeftRank X → D < l
  mid : ¬ InfiniteLeftRank (X + bit (l+1))
  gridV : EnxLimit.Grid V l
  belowV : V < P
  infiniteV : InfiniteLeftRank V
  arm : F = V - bit (hmax g) + tail P v g n
  initialF : InfiniteLeftRank (up F (bit D))
  initialG : InfiniteLeftRank (up g (bit D))
  gap : ∀ x, ref P v n - 1 < x → x ≤ ref P v n - 1 + bit (hmax g) → ¬ IsFusible x

structure Normal (C : ℕ) (P v F g : ℚ) (n D l : ℕ) (X V : ℚ) : Prop
    extends BaseRow C P v F g n D l X V where
  joint : Big (up F (max (bit D) (width v n))) ∨ Big (up g (max (bit D) (width v n)))
  individual : l ≤ 5*(hmax v+1+n)-12 → Big V ∧ Big (ref P v n - tail P v g n)

def Coarse : Prop := ∀ {C n : ℕ} {P v F g : ℚ}, InputN C P v F g n → IH P →
  gapOf v < bit (hmax g) → hmax F ≤ hmax (ref P v n)

def Filtered (P v g : ℚ) (n : ℕ) : Prop :=
  (n = 0 ∧ bit (hmax g) = gapOf v) ∨
  (bit (hmax g) < width v n ∧
    (offset P v n < bit (hmax g) ∨ (4:ℤ) ∣ ⌊ref P v n / bit (hmax g)⌋))

def SelectWidth : Prop := ∀ {C n : ℕ} {P v F g : ℚ}, Minimal C P v F g n →
  Filtered P v g n → ∃ D, Surv P v g n D ∧ Missing g D

/-- Initial roofs specialized to the exact input of LeftRows. -/
def FirstRoof : Prop := ∀ {C n D : ℕ} {P v F g : ℚ}, Minimal C P v F g n →
  Surv P v g n D → Missing g D → LeftRows.InitialRoofs v g D

theorem up_initial (h : LeftRows.InitialRoofs v g D) :
    up g (bit D) = (⌊g * 2^D⌋ : ℚ) / 2^D + bit D := by
  obtain ⟨a,_,odd,_,_,eq⟩ := h.odd
  have step : 0 < (a:ℚ)/2^(hmax g) := by
    have : 0 < a := by omega
    positivity
  have lt : (⌊g * 2^D⌋ : ℚ) < g * 2^D :=
    (div_lt_iff₀ (by positivity : (0:ℚ) < 2^D)).mp (by linarith)
  have ceil : ⌈g * 2^D⌉ = ⌊g * 2^D⌋ + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith, (Int.lt_floor_add_one _).le⟩
  unfold up
  rw [show g / bit D = g * 2^D by unfold bit; field_simp, ceil]
  push_cast
  unfold bit
  ring

theorem initial (coarse : Coarse) (selectWidth : SelectWidth) (firstRoof : FirstRoof)
    (m : Minimal C P v F g n) :
    ∃ D, Surv P v g n D ∧ Missing g D ∧ InfiniteLeftRank (up g (bit D)) := by
  have f := m.failed
  have cap := le_of_not_gt fun h => f.loss.not_ge (coarse f.row f.ih h)
  have filter := PredecessorRollback.loss_filter f.row f.ih f.att f.loss cap
  obtain ⟨D, s, miss⟩ := selectWidth m filter
  have roofs := firstRoof m s miss
  refine ⟨D, s, miss, ?_⟩
  rw [up_initial roofs]
  exact LeftRows.initial_successor_roof_infinite m roofs miss

/-- The last move in a tie. Orient A as the moving arm, B as the other.
No new minimum is required in the swapped orientation. -/
def TieMove : Prop := ∀ {C n D : ℕ} {P v F g : ℚ}, Failed C P v F g n →
  IsSucc F → hmax g = hmax F → F ≤ g → ¬ PriceCertificate C (ref P v n) g →
  OutsideRightCell g (ref P v n) → InputN C P v g F n →
  Surv P v g n D → Missing g D → InfiniteLeftRank (up g (bit D)) →
  ∃ (A B V X : ℚ) (E k a a' i : ℕ), ((A = F ∧ B = g) ∨ (A = g ∧ B = F)) ∧
    2 < V ∧ V < P ∧ ExactOmega V ∧ LeastGrid V E ∧ E ≤ k ∧
    a % 2 = 1 ∧ 3 ≤ a ∧ a + a' = 2^(hmax g-k) ∧
    2 ≤ X ∧ IsFusible X ∧ EnxLimit.Grid X k ∧ X + bit k ≤ P ∧
    ¬ HasLeftRank i (X + bit k) ∧ B = X + (a:ℚ)/2^(hmax g) ∧
    A = V - (a:ℚ)/2^(hmax g)

theorem no_tie (move : TieMove) (f : Failed C P v F g n)
    (sf : IsSucc F) (eq : hmax g = hmax F) (ord : F ≤ g)
    (cert : ¬ PriceCertificate C (ref P v n) g) (out : OutsideRightCell g (ref P v n))
    (s : Surv P v g n D) (miss : Missing g D) (inf : InfiniteLeftRank (up g (bit D))) :
    False := by
  obtain ⟨A,B,V,X,E,k,a,b,i,orientation,v2,vp,rank,grid,ek,odd,large,comp,
    x2,fx,gx,top,fin,hb,ha⟩ :=
    move f sf eq ord cert out (attaining_swap f.row f.att sf) s miss inf
  have sp := f.row.split
  have data : IsFusible A ∧ IsFusible B ∧ hmax B = hmax g ∧ hmax A + 1 = hmax P ∧
      A+B = 2*P-1 := by
    rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨sp.left, sp.right, rfl, f.att, by linarith [sp.value]⟩
    · exact ⟨sp.right, sp.left, eq.symm, by rw [eq]; exact f.att,
        by linarith [sp.value]⟩
  have bp : B < P := by
    rcases orientation with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> linarith [sp.value, (abs_lt.mp sp.valid).1,
      (abs_lt.mp sp.valid).2]
  exact CountRows.calc1_transition (N := hmax g) (T := 0) f.ih v2 vp rank grid ek
    odd large comp x2 fx gx top fin hb data.2.1 data.2.2.1 bp (.inl ⟨rfl,rfl⟩)
    (by simpa using ha) data.1 data.2.2.2.1 data.2.2.2.2

/-- Last scale before the midpoint becomes finite.
a and b are the two complementary numerators, before minimization. -/
structure Last (P v F g : ℚ) (n D l : ℕ) (X V : ℚ) (a b : ℕ) : Prop where
  start : D ≤ l
  finer : l < hmax g
  odd : a % 2 = 1
  odd' : b % 2 = 1
  comp : a+b = 2^(hmax g-l)
  lower : 2^(hmax g-l-1) < b
  right : g = X + (a:ℚ)/2^(hmax g)
  deficit : g = X + bit l - (b:ℚ)/2^(hmax g)
  left : F = V - (a:ℚ)/2^(hmax g) + tail P v g n
  high : Z v ≤ X
  occupied : IsFusible X
  grid : EnxLimit.Grid X l
  exactU : ExactOmega (X + bit l)
  belowU : X + bit l < P
  mid : ¬ InfiniteLeftRank (X + bit (l+1))
  gridV : EnxLimit.Grid V l
  belowV : V < P
  infiniteV : InfiniteLeftRank V

/-- If both roofs become finite, take their last transition at depth k.
The disjunction records which side moved. The tail is the original one. -/
def Transition (P v F g : ℚ) (n D : ℕ) : Prop :=
  ∃ (U Y : ℚ) (E k a b T N i : ℕ), D ≤ k ∧ k < hmax g ∧
    2 < U ∧ U < P ∧ ExactOmega U ∧ LeastGrid U E ∧ E ≤ k ∧
    a % 2 = 1 ∧ a + b = 2^(hmax g-k) ∧
    2 ≤ Y ∧ IsFusible Y ∧ EnxLimit.Grid Y k ∧ Y + bit k ≤ P ∧
    ¬ HasLeftRank i (Y + bit k) ∧
    ((T = 0 ∧ N = hmax g) ∨ (T % 2 = 1 ∧ hmax g < N ∧ T < 2^(N-hmax g))) ∧
    tail P v g n = (T:ℚ)/2^N ∧
    ((3 ≤ a ∧ g = Y + (a:ℚ)/2^(hmax g) ∧ F = U - (a:ℚ)/2^(hmax g) + tail P v g n) ∨
     (a < 2^(hmax g-k-1) ∧ g = U - (b:ℚ)/2^(hmax g) ∧
       F = Y + bit k - (a:ℚ)/2^(hmax g) + tail P v g n))

theorem no_transition (f : Failed C P v F g n) (move : Transition P v F g n D) : False := by
  obtain ⟨U,Y,E,k,a,b,T,N,i,_,_,u2,up,rank,grid,ek,odd,comp,y2,fy,gy,top,fin,
    digit,eq,side⟩ := move
  have sp := f.row.split
  have sum : F+g = 2*P-1 := by linarith [sp.value]
  rw [eq] at side
  rcases side with ⟨large,hg,hf⟩ | ⟨small,hg,hf⟩
  · exact CountRows.calc1_transition f.ih u2 up rank grid ek odd large comp y2 fy gy
      top fin hg sp.right rfl (by linarith [sp.value,(abs_lt.mp sp.valid).1])
      digit hf sp.left f.att sum
  · exact CountRows.calc2_impossible f.ih u2 up rank grid ek odd comp small hg sp.right
      rfl y2 fy gy top fin digit hf sp.left (by linarith [sp.value,(abs_lt.mp sp.valid).2])
      f.att sum

def LastMove : Prop := ∀ {C n D : ℕ} {P v F g : ℚ}, Failed C P v F g n →
  Limit F → hmax g < hmax F → Surv P v g n D → Missing g D →
  InfiniteLeftRank (up g (bit D)) →
  Transition P v F g n D ∨
  InfiniteLeftRank (up F (bit D)) ∧ ∃ l X V a b, Last P v F g n D l X V a b

def UpperPrice : Prop := ∀ {P U : ℚ} {E : ℕ}, IH P → 2 < U → U < P →
  ExactOmega U → LeastGrid U E → E+7 ≤ hmax U ∧ hmax U ≤ 2*E+3

def CompetingCredit : Prop := ∀ {C n D l a b : ℕ} {P v F g X V : ℚ},
  Failed C P v F g n → Last P v F g n D l X V a b → hmax X + 1 = l + pc b →
  let y := V - bit (hmax X+1)
  let x := V - (a:ℚ)/2^(hmax g)
  ∃ N : ℕ, 2 ≤ N ∧ (N:ℚ) ≤ x ∧ (N:ℚ) ≤ y ∧ x < N+1 ∧ y < N+1 ∧
    PrefixCredit N x y (hmax g) 0

theorem tail_bounds (P v g : ℚ) (n : ℕ) :
    0 ≤ tail P v g n ∧ tail P v g n < bit (hmax g) := by
  have pos := bit_pos (hmax g)
  have lo := (le_div_iff₀ pos).mp (Int.floor_le (offset P v n / bit (hmax g)))
  have hi := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one (offset P v n / bit (hmax g)))
  unfold tail
  constructor <;> linarith

theorem tail_grid (f : Failed C P v F g n) :
    ∃ b, hmax g ≤ b ∧ EnxLimit.Grid (tail P v g n) b := by
  let b := max (hmax g) (max (hmax (ref P v n)) (hmax v+1+n))
  have hg : hmax g ≤ b := le_max_left _ _
  have hr : hmax (ref P v n) ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hv : hmax v+1+n ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have fr : IsFusible (ref P v n) := membership f.row.lim.1 f.row.iv f.ih
  have w : width v n = bit (hmax v+1+n) := by
    unfold width gapOf; rw [div_div, ← pow_add]
  refine ⟨b, hg, gSub (gSub (Splits.gridF fr hr) (gSub
    (gAdd (Splits.gridF f.row.iv.1 (by omega : hmax v ≤ b)) (gOne b)) ?_)) (gUp ?_ hg)⟩
  · rw [w]; exact gUp (grid_bit _) hv
  · exact ⟨⌊offset P v n / bit (hmax g)⌋, by unfold bit; ring⟩

/-- The credit is still an argument. Occupancy, the extended price comparison
and the call on the original minimum are checked here. -/
theorem minimize (credit : CompetingCredit) (m : Minimal C P v F g n)
    (short : hmax g < hmax F) {a b : ℕ} (z : Last P v F g n D l X V a b)
    (hx : hmax X + 1 = l + pc b) (deep : l+6 ≤ hmax X+1) :
    hmax X + 1 = hmax g ∧ a = 1 := by
  have f := m.failed
  have sum : F + g = 2*P-1 := by linarith [f.row.split.value]
  have weight := complementary_odd_numerator_weight z.odd z.comp
  have pa := pc_pos a (by have := z.odd; omega)
  have cap : hmax X+1 ≤ hmax g := by have := z.finer; omega
  let x := V - (a:ℚ)/2^(hmax g)
  let y := V - bit (hmax X+1)
  let t := tail P v g n
  obtain ⟨N,n2,nx,ny,xt,yt,c⟩ := credit f z hx
  obtain ⟨k,hk,gt⟩ := tail_grid f
  obtain ⟨t0,tu⟩ := tail_bounds P v g n
  have fp : F < P := by linarith [f.row.split.value, (abs_lt.mp f.row.split.valid).2]
  have eq : F = x+t := z.left
  have fx : IsFusible (x+t) := eq ▸ f.row.split.left
  have fy : IsFusible (y+t) := by
    rcases t0.eq_or_lt with zero | pos
    · have gv := gUp z.gridV (by omega : l ≤ hmax X+1)
      simpa [t, y, ← zero] using StageTransfer.infinite_sub_tick z.infiniteV gv
    exact StageTransfer.competing_arm_occupied f.ih n2 nx ny xt yt c hk gt pos tu fx
      (eq ▸ fp)
  have sx : S X = X + bit (hmax X+1) := rfl
  have sxg : S X ≤ g := by
    by_contra! bad
    have xa : X < g := by
      have pos : 0 < (a:ℚ)/2^(hmax g) := by
        have : 0 < a := by have := z.odd; omega
        positivity
      linarith [z.right]
    exact (succ_eq z.occupied).2 _ f.row.split.right ⟨xa,bad⟩
  have plus : y+t+S X = 2*P-1 := by
    unfold y t; linarith [z.left, z.right,sx]
  have le : F ≤ y+t := by linarith
  have yp : y+t < P := by linarith [z.high, parent_lt f.row, sx, bit_pos (hmax X+1)]
  have cmp : hmax F ≤ hmax (y+t) := by
    rcases le.eq_or_lt with same | lt
    · rw [same]
    have sp : F + gapOf F < P := lt_of_le_of_lt
      (le_of_not_gt fun h => (succ_eq f.row.split.left).2 _ fy ⟨lt,h⟩) yp
    have full := prefix_credit_common_suffix c xt yt hk gt t0 tu
    have top : y+t < (N:ℚ)+1 := by
      have gy := gUp z.gridV z.finer.le
      have gy' := gSub gy (gUp (grid_bit _) cap)
      have G : EnxLimit.Grid (N:ℚ) (hmax g) := by
        refine ⟨(N:ℤ) * 2^(hmax g), ?_⟩
        push_cast; field_simp
      have step := gStep gy' (gAdd G (gOne _)) yt
      change y + bit (hmax g) ≤ _ at step
      unfold t; linarith
    rw [eq] at sp ⊢
    exact prefix_height_credit f.ih (by omega) fx fy
      (nx.trans (le_add_of_nonneg_right t0)) (ny.trans (le_add_of_nonneg_right t0))
      (lt_trans (eq ▸ lt) top) top sp full
  have sh : hmax (S X) = hmax X+1 := hmax_succ z.occupied
  have he := replacement_height_of_sum m fy (show IsSucc (S X) from ⟨X,z.occupied,rfl⟩)
    ⟨f.row.high.1.trans le, z.high.trans (le_add_of_nonneg_right (gapOf_pos X).le)⟩
    plus cmp (sh.le.trans cap) short
  have odd := pc_odd_pred z.odd
  refine ⟨by omega, ?_⟩
  by_contra bad
  have pcPred := pc_pos (a-1) (by have := z.odd; omega)
  have := z.finer
  omega

def HalfRollback : Prop := ∀ {C n D l : ℕ} {P v F g X : ℚ}, Failed C P v F g n →
  Surv P v g n D → D ≤ l → l+6 ≤ hmax g → Z v ≤ X → EnxLimit.Grid X l →
  g = S X → hmax X + 1 = hmax g → InfiniteLeftRank X →
  ¬ InfiniteLeftRank (X + bit (l+1)) → D < l

def Gap : Prop := ∀ {C n : ℕ} {P v F g : ℚ}, Failed C P v F g n →
  hmax v + 1 + n ≤ hmax g → ∀ x, ref P v n - 1 < x →
  x ≤ ref P v n - 1 + bit (hmax g) → ¬ IsFusible x

theorem width_eq (v : ℚ) (n : ℕ) : width v n = bit (hmax v+1+n) := by
  unfold width gapOf; rw [div_div, ← pow_add]


/-- The carry depth refers to the local reference, including
when it is different from the reference of the attaining split. -/
def LocalWidth (v r : ℚ) (n D H : ℕ) : Prop :=
  let f := r - (v+1-width v n)
  0 ≤ f ∧ f < width v n ∧ EnxLimit.Grid f H ∧
  ((0 < f ∧ hmax v+1+n < D ∧ LeastGrid r D ∧ 4 ∣ ⌊r / bit H⌋₊) ∨
   (f = 0 ∧ 1 ≤ n ∧ D+1 = hmax v+1+n) ∨
   (f = 0 ∧ n = 0 ∧ D+2 = hmax v+1+n))

def AlignWidth : Prop := ∀ {C n D l : ℕ} {P v F g : ℚ}, Failed C P v F g n →
  Surv P v g n D → D ≤ l → l+6 ≤ hmax g →
  LocalWidth v (ref P v n - tail P v g n) n D (hmax g)

theorem wide (w : LocalWidth v r n D H) (start : D ≤ l) (deep : l+6 ≤ H) :
    hmax v+1+n+4 ≤ H := by
  rcases w.2.2.2 with ⟨_,lt,_⟩ | ⟨_,_,eq⟩ | ⟨_,_,eq⟩ <;> omega

theorem scale (upperPrice : UpperPrice) (credit : CompetingCredit)
    (m : Minimal C P v F g n) (short : hmax g < hmax F) {a b : ℕ}
    (z : Last P v F g n D l X V a b) :
    l+6 ≤ hmax g ∧ hmax g ≤ 2*l+2 ∧ hmax X+1 = hmax g ∧ a = 1 ∧
    ∀ e, LeastGrid (X+bit l) e →
      hmax g+1 = hmax (X+bit l) + 2*(l-e) ∧ (InfiniteLeftRank X ↔ e = l) := by
  have f := m.failed
  have x2 : 2 < X := by
    have h := z.high; unfold Z at h; linarith [f.row.band,gapOf_pos v]
  have u2 : 2 < X+bit l := by linarith [bit_pos l]
  obtain ⟨E, ge⟩ := least_exists (z.exactU.1 0)
  have el : E ≤ l := le_of_not_gt fun lt => ge.2 l lt (gAdd z.grid (grid_bit _))
  have small : b < 2^(hmax g-l) := by have comp := z.comp; have := z.odd; omega
  have midP : X+bit (l+1) ≤ P := by linarith [z.belowU, bit_lt (show l < l+1 by omega)]
  obtain ⟨i,fin⟩ := not_forall.mp z.mid
  obtain ⟨hu,hx⟩ := CountRows.last_scale_weights f.ih u2 z.belowU z.exactU ge el
    z.odd' z.lower small z.deficit f.row.split.right rfl rfl x2.le z.occupied z.grid midP fin
  obtain ⟨bot,top⟩ := upperPrice f.ih u2 z.belowU z.exactU ge
  obtain ⟨same,one⟩ := minimize credit m short z hx (by omega)
  refine ⟨by omega, by omega, same, one, ?_⟩
  intro e g'
  have eq : e = E := le_antisymm (le_of_not_gt fun lt => g'.2 _ lt ge.1)
    (le_of_not_gt fun lt => ge.2 _ lt g'.1)
  subst e
  refine ⟨by omega, ?_⟩
  constructor
  · intro inf
    by_contra ne
    obtain ⟨p,_,no,_⟩ := earlier_exact_omega_finer_tick_rank f.ih u2 z.belowU z.exactU ge
      (show E < l by omega)
    rw [add_sub_cancel_right] at no
    exact no (inf _)
  · intro eq
    have rank := infinite_rank_previous_tick z.exactU.1 ge u2
    rw [eq, add_sub_cancel_right] at rank
    exact rank

-- Local data, deliberately independent of attainment and of 2*P-1.
structure Local (P v X V r : ℚ) (n D l H : ℕ) : Prop where
  ih : IH P
  fv : IsFusible v
  band : 2 < v
  cut : v+1 ≤ P
  widthOK : LocalWidth v r n D H
  start : D ≤ l
  deep : l+6 ≤ H
  gridX : EnxLimit.Grid X l
  gridV : EnxLimit.Grid V l
  fx : IsFusible X
  exactU : ExactOmega (X + bit l)
  infiniteV : InfiniteLeftRank V
  belowU : X+bit l < P
  belowV : V < P
  price : ∀ E, LeastGrid (X + bit l) E → H+1 = hmax (X + bit l) + 2*(l-E)
  fr : IsFusible r
  below : r < P
  left : IsFusible (V-bit H)
  right : IsFusible (X+bit H)
  highX : Z v ≤ X
  highF : Z v ≤ V-bit H
  sum : X+V = Z v - width v n + r

theorem arms (z : BaseRow C P v F g n D l X V) : g = X + bit (hmax g) := by
  rw [← z.height]; exact z.succ

theorem floor_high (z : BaseRow C P v F g n D l X V) (h : hmax v ≤ hmax g) :
    Z v ≤ V - bit (hmax g) := by
  have gz : EnxLimit.Grid (Z v) (hmax g) := by
    unfold Z; rw [two_gapOf]
    exact gAdd (Splits.gridF z.failed.row.iv.1 h) (gUp (grid_bit _) h)
  have gv := gUp z.gridV (by have := z.deep; omega : l ≤ hmax g)
  exact grid_le (gSub gv (grid_bit _)) gz
    (by linarith [z.failed.row.high.1,z.arm,(tail_bounds P v g n).2])

theorem local_data (align : AlignWidth) (z : Normal C P v F g n D l X V)
    (hr : IsFusible (ref P v n - tail P v g n)) :
    Local P v X V (ref P v n - tail P v g n) n D l (hmax g) := by
  have f := z.failed
  have w := align f z.surv z.start z.deep
  have h := wide w z.start z.deep
  have cut : v+1 ≤ P := by
    have small := div_le_self (gapOf_pos v).le
      (show (1:ℚ) ≤ 2^n from one_le_pow₀ (by norm_num))
    linarith [(window_bounds f.row).1]
  have rp : ref P v n < P := (descent_value f.row.iv).2.2.2.2
  refine ⟨f.ih, f.row.iv.1, f.row.band, cut, w, z.start, z.deep, z.grid, z.gridV,
    z.occupied, z.exactU, z.infiniteV, z.belowU, z.belowV, fun e ge => (z.depths e ge).1,
    hr, by linarith [(tail_bounds P v g n).1],
    StageTransfer.infinite_sub_tick z.infiniteV (gUp z.gridV (by have := z.deep; omega)),
    (arms z.toBaseRow) ▸ f.row.split.right, z.high, floor_high z.toBaseRow (by omega), ?_⟩
  unfold Z width
  linarith [ref_eq P v n, f.row.split.value,z.arm,arms z.toBaseRow]

theorem positive_tail (align : AlignWidth) (z : BaseRow C P v F g n D l X V)
    (pos : 0 < tail P v g n) :
    ∃ K, Tail C P v F g n (tail P v g n) X V K := by
  have f := z.failed
  have w := align f z.surv z.start z.deep
  have h := wide w z.start z.deep
  have small := (tail_bounds P v g n).2
  have gv := gUp z.gridV (by have := z.deep; omega : l ≤ hmax g)
  have gf := gSub gv (grid_bit _)
  have gr : EnxLimit.Grid (ref P v n - tail P v g n) (hmax g) := by
    have wb := width_eq v n
    have base := gSub (gAdd (Splits.gridF f.row.iv.1 (by omega : hmax v ≤ hmax g))
      (gOne _)) (gUp (grid_bit (hmax v+1+n)) (by omega : hmax v+1+n ≤ hmax g))
    rw [← wb] at base
    have offsetGrid : EnxLimit.Grid (ref P v n - tail P v g n - (v+1-width v n)) (hmax g) := w.2.2.1
    simpa using gAdd offsetGrid base
  obtain ⟨e,ge⟩ := least_exists f.row.split.left
  have gt : EnxLimit.Grid (tail P v g n) (max e (hmax g)) := by
    have g' := gSub (gUp ge.1 (le_max_left e (hmax g))) (gUp gf (le_max_right e _))
    rw [z.arm,add_sub_cancel_left] at g'
    exact g'
  have less : hmax g < e := by
    by_contra! le
    rw [max_eq_right le] at gt
    exact small.not_ge (bit_le_of_grid gt pos)
  rw [max_eq_left less.le] at gt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have deep : hmax g ≤ k := by omega
  have nt : ¬ EnxLimit.Grid (tail P v g n) k := by
    intro g'
    apply ge.2 k (by omega)
    rw [z.arm]; exact gAdd (gUp gf deep) g'
  have rg := gAdd (gUp gr less.le) gt
  rw [sub_add_cancel] at rg
  refine ⟨k, f, pos, small, gt, nt, deep, ge.1, ge.2 k (by omega), rg, ?_, h,
    z.occupied,z.high,arms z,z.infiniteV,gv,z.arm,floor_high z (by omega)⟩
  intro g'
  exact nt (by simpa using gSub g' (gUp gr deep))

/-- One real exit at the projection for the cores of V and U (the latter
has stage one). s is the threshold time of (10), distinct from p. -/
def Exit (V r : ℚ) (l H : ℕ) : Prop :=
  ∃ (α a N : ℚ) (p i j s d k δA δB : ℕ),
    StrictLag V p α i ∧ Limit a ∧ 1 ≤ a ∧ a ≤ α ∧ α = S^[j] a ∧
    a < N ∧ InfiniteLeftRank N ∧ (∀ z, a < z → InfiniteLeftRank z → N ≤ z) ∧
    T^[s] a < 2 ∧ (∀ t < s, 2 ≤ T^[t] a) ∧
    CellTrace 2 r d (cellR ((a+N)/2) k) ∧
    let K := hmax ((a+N)/2) + 1 + k
    let M := l + 1 - p - (if i = 0 then 0 else 1)
    δA + δB ≤ 1 ∧ M+1 ≤ K+δA ∧ s+(H-l)+j ≤ K+1+δB ∧ l ≤ d+K+1

def Walk : Prop := ∀ {P v X V r : ℚ} {n D l H : ℕ}, Local P v X V r n D l H → Exit V r l H

theorem bind_visit (data : Local P v X V r n D l H) (one : ExactOmega V)
    (visit : Exit V r l H) :
    ∃ d k, CellTrace 2 r d (cellR (3/2) k) ∧
      H-l ≤ hmax (3/2)+1+k+2 ∧ l ≤ d+(hmax (3/2)+1+k)+1 := by
  obtain ⟨α,a,N,p,i,j,s,d,k,δA,δB,lag,_,lo,le,_,_,inf,first,_,_,trace,loss,_,b,t⟩ := visit
  have exactOne : ExactOrderedOmegaDerivative omegaBaseOne V := by
    refine ⟨(orderedOmegaDerivative_one_iff _).mpr one.1, ?_⟩
    intro h
    obtain ⟨fv,near⟩ := (orderedOmegaDerivative_succ_iff _ _).mp h
    apply one.2
    refine ⟨fv,?_⟩
    intro z lt
    obtain ⟨y,zy,yv,hy⟩ := near z lt
    exact ⟨y,zy,yv,hy.infinite⟩
  have α1 : α = 1 := (lag_stage lag data.ih data.belowV.le omegaBaseOne).mp exactOne
  have a1 : a = 1 := by linarith
  have two : InfiniteLeftRank 2 := by
    rw [← one_add_one_eq_two]
    exact add_one_every_left_rank R2.one_fus le_rfl
  have n2 := le_antisymm (first 2 (by linarith) two) (infinite_left_rank_ge_two inf)
  have y : (a+N)/2 = 3/2 := by linarith
  rw [y] at trace b t
  exact ⟨d,k,trace,by omega,t⟩

/-- End the actual trace by departing from base one exactly once. -/
theorem gate {d k : ℕ} (trace : CellTrace 2 r d (cellR (3/2) k)) :
    ∃ t J, DropC 2 r t (Dp 2 J) ∧ d+(hmax (3/2)+1+k) ≤ t ∧
      2*(hmax (3/2)+1+k)+1 ≤ J := by
  obtain ⟨s,m,path,clock,grade⟩ := MarkGain.one_walk k 0 (gOne _)
  have endStep := CellItinerary.to_drop (C := 2) (by decide) (CellItinerary.gate m)
  rw [show (↑(2:ℕ):ℚ)-1 = 1 by norm_num] at endStep
  have path' : CellTrace 2 (cellR (3/2) k) s (cellR 1 m) := by
    simpa [one_add_one_eq_two] using path
  refine ⟨_,_,(trace.append path').drop endStep, by omega, ?_⟩
  simpa using grade

def Reverse : Prop := ∀ {P X V : ℚ} {l H E e : ℕ}, IH P →
  2 < X+bit l → X+bit l < P → ExactOmega (X+bit l) → LeastGrid (X+bit l) E → E ≤ l →
  2 < V → V < P → ExactOmega V → LeastGrid V e → e ≤ l → l+6 ≤ H →
  X+V = 2*P-1 → hmax (V-bit H)+1 = hmax P →
  H+1 = hmax (X+bit l)+2*(l-E) → hmax (V-bit H)+1 ≤ l+3*(H-l)

/-- Higher-stage exit. Ask for the visits and budgets of (9), not a price. -/
def HigherVisit : Prop := ∀ {P v X V r : ℚ} {n D l H : ℕ},
  Local P v X V r n D l H → Exit V r l H → ¬ ExactOmega V →
  ∃ (a y : ℚ) (p i s k B : ℕ), StrictLag (V-bit H) p a i ∧ IsFusible y ∧
    CellTrace 2 r s (cellR y k) ∧
    ((a < y ∧ B = hmax y+1+k) ∨ (a = y ∧ LeastGrid (cellR y k) B)) ∧
    H-p ≤ B ∧ H ≤ s+B

theorem zero_tail (align : AlignWidth) (walk : Walk) (rev : Reverse) (higher : HigherVisit)
    (z : Normal C P v F g n D l X V) (zero : tail P v g n = 0) : False := by
  have f := z.failed
  have fr : IsFusible (ref P v n) := membership f.row.lim.1 f.row.iv f.ih
  have data := local_data align z (by rwa [zero, sub_zero])
  rw [zero, sub_zero] at data
  have exit := walk data
  have eq : F = V - bit (hmax g) := by simpa [zero] using z.arm
  have deep := z.deep
  have att := f.att
  have loss := f.loss
  by_cases one : ExactOmega V
  · obtain ⟨d,k,trace,b,t⟩ := bind_visit data one exit
    obtain ⟨s,J,drop,clock,grade⟩ := gate trace
    have price := (priceC (by norm_num) drop f.ih fr data.below).2
    rw [StoppedSync.gate_price] at price
    obtain ⟨E,ge⟩ := least_exists (z.exactU.1 0)
    obtain ⟨e,gv⟩ := least_exists (one.1 0)
    have el : E ≤ l := le_of_not_gt fun lt => ge.2 _ lt (gAdd z.grid (grid_bit _))
    have vl : e ≤ l := le_of_not_gt fun lt => gv.2 _ lt z.gridV
    have hi := z.high
    have lo := data.highF
    unfold Z at hi lo
    have sum : X+V = 2*P-1 := by linarith [f.row.split.value,arms z.toBaseRow]
    rw [eq] at att loss
    have cap := rev f.ih (by linarith [f.row.band,gapOf_pos v,bit_pos l]) z.belowU
      z.exactU ge el (by linarith [f.row.band,gapOf_pos v,bit_pos (hmax g)])
      z.belowV one gv vl deep sum att (data.price _ ge)
    omega
  · obtain ⟨a,y,p,i,s,k,B,lag,fy,visit,atVisit,enough,time⟩ := higher data exit one
    rw [← eq] at lag
    have gf : EnxLimit.Grid F (hmax g) := by
      rw [eq]; exact gSub (gUp z.gridV (by omega)) (grid_bit _)
    have depth : LeastGrid F (hmax g) :=
      ⟨gf, fun j lt gj => f.offGrid (gUp gj (by omega))⟩
    exact loss.not_ge (StoppedSync.replacement_row f.row f.ih depth lag.1 lag.2.1 fy
      lag.2.2 visit atVisit enough time)

theorem strict_parent (h : Tail C P v F g n θ X V K) :
    Theorem6.edge v n < P ∧ P < Theorem6.edge v (n+1) := by
  have lb := h.base_le_R
  rw [ref_eq] at lb
  unfold Theorem6.edge Theorem6.S
  constructor <;> linarith [h.pos,(window_bounds h.failed.row).2]

theorem transfer_rank (h : Tail C P v F g n θ X V K) (i : ℕ) (rank : HasLeftRank i F) :
    HasLeftRank i (ref P v n) := by
  have sp := h.failed.row.split
  obtain ⟨lo,hi⟩ := strict_parent h
  apply rank_push_reference h.failed.row.iv.1 h.failed.ih i lo hi le_rfl
  have parent := rank.fuse (show HasLeftRank 0 g from sp.right) sp.valid
  rwa [Nat.add_zero, sp.value] at parent

theorem order_bases (h : Tail C P v F g n θ X V K) {a b : ℚ} {p q i k : ℕ}
    (lf : StrictLag F p a i) (lr : StrictLag (ref P v n) q b k) : a ≤ b := by
  let A : OmegaBase := ⟨a,lf.1,lf.2.1⟩
  let B : OmegaBase := ⟨b,lr.1,lr.2.1⟩
  have first := (lag_stage lf h.failed.ih (h.F_lt_ref.trans h.ref_lt).le A).mpr rfl
  have second := (lag_stage lr h.failed.ih h.ref_lt.le B).mpr rfl
  obtain ⟨lo,hi⟩ := strict_parent h
  have stage : OrderedOmegaDerivative A (ref P v n) :=
    StageTransfer.stage_transfer_window (m := 0) h.failed.ih h.failed.row.iv.1 lo hi le_rfl
      first.1 h.failed.row.split.right h.failed.row.split
  by_contra! lt
  exact second.2 (stage.mono (le_of_not_gt fun bad => (succ_eq lr.1).2 _ lf.1 ⟨lt,bad⟩))

theorem value_bound {x : ℚ} {d : ℕ} (h : FusH x d) : 2*x ≤ d := by
  induction h with
  | zero => norm_num
  | fuse a b i j _ _ _ ha hb =>
    have ia := le_max_left (i:ℚ) (j:ℚ)
    have jb := le_max_right (i:ℚ) (j:ℚ)
    push_cast; linarith

-- JointData at the one normalized pair. Keep each missing input separate.
-- StrictF/StrictG are no longer binders (the chosen route on roof = P); the
-- definitions stay only because RoofPersistence (downstream) still names them.
def StrictF : Prop := ∀ {C n D l : ℕ} {P v F g X V : ℚ},
  BaseRow C P v F g n D l X V →
  Joint.roofAt F (min D (hmax v+1+n)) < P

def StrictG : Prop := ∀ {C n D l : ℕ} {P v F g X V : ℚ},
  BaseRow C P v F g n D l X V →
  Joint.roofAt g (min D (hmax v+1+n)) < P

/-- (`upper`, `parent`): the weak roof bound the argument proves.
Its type is exactly that of `RoofPersistence.weak`, which discharges it in IntegrationFinal. -/
def RoofWeak : Prop := ∀ {C n D l : ℕ} {P v F g X V : ℚ},
  BaseRow C P v F g n D l X V →
  Joint.roofAt F (min D (hmax v+1+n)) ≤ v + 1 ∧
  Joint.roofAt g (min D (hmax v+1+n)) ≤ v + 1 ∧ v + 1 ≤ P

def PersistF : Prop := ∀ {C n D l : ℕ} {P v F g X V : ℚ},
  BaseRow C P v F g n D l X V →
  ∀ k, min D (hmax v+1+n) ≤ k → k ≤ hmax g-1 → InfiniteLeftRank (Joint.roofAt F k)

def PersistG : Prop := ∀ {C n D l : ℕ} {P v F g X V : ℚ},
  BaseRow C P v F g n D l X V →
  ∀ k, min D (hmax v+1+n) ≤ k → k ≤ l → InfiniteLeftRank (Joint.roofAt g k)

def Weight : Prop := ∀ {C n D l : ℕ} {P v F g X V : ℚ},
  BaseRow C P v F g n D l X V →
  Joint.wt (Joint.roofAt g l - g) l (hmax g) ≤ l+2

def LowZero : Prop := ∀ {C n D l : ℕ} {P v F g X V : ℚ},
  BaseRow C P v F g n D l X V →
  ∀ k, min D (hmax v+1+n) ≤ k → k < hmax v+1+n → Joint.dig (F+g) (k+1) = 0

def EvenFloor : Prop := ∀ {C n D l : ℕ} {P v F g X V : ℚ},
  BaseRow C P v F g n D l X V →
  EnxLimit.Grid (ref P v n - tail P v g n) (hmax g-1)

theorem up_joint {x : ℚ} {k : ℕ} (off : ¬ EnxLimit.Grid x k) :
    up x (bit k) = Joint.roofAt x k := by
  have lt := Joint.gridFloor_lt off
  unfold gridFloor at lt
  rw [div_lt_iff₀ (by positivity : (0:ℚ) < 2^k)] at lt
  have ceil : ⌈x * 2^k⌉ = ⌊x * 2^k⌋ + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    exact ⟨by linarith, (Int.lt_floor_add_one _).le⟩
  unfold up Joint.roofAt gridFloor
  rw [show x / bit k = x * 2^k by unfold bit; field_simp, ceil]
  push_cast
  unfold bit
  ring

theorem off_g (z : BaseRow C P v F g n D l X V) : ¬ EnxLimit.Grid g (hmax g-1) := by
  have deep := z.deep
  have pred : hmax g-1+1 = hmax g := by omega
  intro gg
  have diff := gSub gg (gUp z.grid (by omega : l ≤ hmax g-1))
  have e : g - X = bit (hmax g) := by linarith [arms z]
  rw [e] at diff
  apply Splits.not_grid_half (hmax g-1)
  rw [pred]; exact diff

theorem joint_data (sF : Joint.roofAt F (min D (hmax v+1+n)) < P)
    (sG : Joint.roofAt g (min D (hmax v+1+n)) < P) (pf : PersistF) (pg : PersistG)
    (wt : Weight) (low : LowZero) (even : EvenFloor)
    (z : BaseRow C P v F g n D l X V)
    (w : LocalWidth v (ref P v n - tail P v g n) n D (hmax g)) :
    Joint.JointData P F g (ref P v n) (Z v-width v n) (ref P v n-tail P v g n)
      (v+1-width v n) V (min D (hmax v+1+n)) (hmax v+1+n) l (hmax g-1) := by
  have f := z.failed
  have row := f.row
  have deep := z.deep
  have start := z.start
  have size := wide w start deep
  have pred : hmax g-1+1 = hmax g := by omega
  have gv := Splits.gridF row.iv.1 (by omega : hmax v ≤ hmax v+1+n)
  have gw : EnxLimit.Grid (width v n) (hmax v+1+n) := by rw [width_eq]; exact grid_bit _
  have gz : EnxLimit.Grid (Z v) (hmax v+1+n) := by
    unfold Z; rw [two_gapOf]
    exact gAdd gv (gUp (grid_bit _) (by omega))
  have hg := off_g z
  have lo : v+1-width v n ≤ ref P v n := base_le_ref row
  have hi : ref P v n < v+1 := by
    have wh := (window_bounds row).2
    rw [pow_succ, ← div_div] at wh
    rw [ref_eq]; linarith
  have tail0 := (tail_bounds P v g n).1
  have small := (tail_bounds P v g n).2
  have less := bit_lt (by omega : hmax g-1 < hmax g)
  have lowV := row.high.1
  have lowG := row.high.2
  unfold Z at lowV lowG
  have fr := membership row.lim.1 row.iv f.ih
  have rp : ref P v n < P := (descent_value row.iv).2.2.2.2
  refine ⟨min_le_right _ _, by omega, by omega, by omega, row.split.left,row.split.right,
    fr,by linarith [row.band,gapOf_pos v],by linarith [row.band,gapOf_pos v],rp,
    f.offGrid, by rw [pred]; exact Splits.gridF row.split.right le_rfl,hg,?_,
    gSub gz gw,gSub (gAdd gv (gOne _)) gw,lo,by rw [← width_eq]; linarith,?_,
    low z,even z,by linarith,by linarith,gUp z.gridV (by omega),
    by linarith [z.arm],by linarith [z.arm],sF,sG,pf z,pg z,?_,by rw [pred]; exact wt z⟩
  · unfold Z width; linarith [ref_eq P v n,row.split.value]
  · rw [width_eq]
    linarith [row.band, bit_le (Nat.zero_le (hmax v+1+n)),show bit 0 = 1 by norm_num [bit]]
  · have floor := Joint.gridFloor_eq (x := g) (gUp z.grid (by omega : l ≤ l+1))
      (by linarith [arms z,bit_pos (hmax g)])
      (by linarith [arms z,bit_lt (by omega : l+1 < hmax g)])
    unfold Joint.roofAt
    rw [floor]; exact z.mid

theorem big_rows (align : AlignWidth)
    (weak : RoofWeak) (pf : PersistF) (pg : PersistG)
    (wt : Weight) (low : LowZero) (even : EvenFloor)
    (z : BaseRow C P v F g n D l X V) : Normal C P v F g n D l X V := by
  have f := z.failed
  have w := align f z.surv z.start z.deep
  have size := wide w z.start z.deep
  have gain := Gain2.gain_input f.ih
  have deep := z.deep
  have cap := z.cap
  obtain ⟨t0,tu⟩ := tail_bounds P v g n
  have lo : 0 ≤ ref P v n - tail P v g n - (v+1-width v n) := w.1
  have hi : ref P v n - tail P v g n - (v+1-width v n) < width v n := w.2.1
  have sum : V+X = 2*P-1-tail P v g n := by
    linarith [f.row.split.value,arms z,z.arm]
  have sp : Split (P-tail P v g n/2) V X := by
    refine ⟨z.infiniteV 0,z.occupied,?_,by linarith⟩
    have vl := floor_high z (by omega)
    rw [abs_lt]
    constructor <;> linarith [parent_lt f.row,z.high,bit_pos (hmax g)]
  have edge : Theorem6.edge v n ≤ P-tail P v g n/2 := by
    rw [ref_eq] at lo
    unfold width at lo
    unfold Theorem6.edge Theorem6.S
    linarith
  have facts := Stage2.stageFacts_of_failed f t0 edge sp
  have walk : ∃ (N : ℕ) (pre roof : ℕ → ℚ) (one : ℕ → Prop),
      BigRows.IndividualWalk P (ref P v n-tail P v g n) (ref P v n)
        F V (hmax g) N pre roof one := by
    rcases t0.eq_or_lt with zero | pos
    · rw [← zero,sub_zero]
      exact ⟨_,_,_,_,Individual.walk_zero f (by omega) z.infiniteV (gUp z.gridV (by omega))
        (by simpa [← zero] using z.arm)⟩
    obtain ⟨K,h⟩ := positive_tail align z pos
    exact ⟨_,_,_,_,Individual.walk_pos h (PositiveImports.infinite_neighbors h).2⟩
  obtain ⟨N,pre,roof,one,walk⟩ := walk
  have occ := (walk.ref_occ _ le_rfl walk.HN).1
  rw [walk.ref_H] at occ
  have M : 6 ≤ hmax v+n+1 := by
    have hv : (4:ℚ) < hmax v := by linarith [f.row.band,value_bound (fusH_hmax f.row.iv.1)]
    have : 4 < hmax v := by exact_mod_cast hv
    omega
  have wb : width v n = bit (hmax v+n+1) := by rw [width_eq,show hmax v+1+n = hmax v+n+1 by omega]
  have rp : ref P v n < P := (descent_value f.row.iv).2.2.2.2
  obtain ⟨price,power,extra⟩ := BigRows.seed (n := n) f.ih f.row.iv.1 f.row.band M
    (by linarith) occ (by linarith) (by linarith) (by linarith)
  refine ⟨z,?_,?_⟩
  · have widthMax : max (bit D) (width v n) = bit (min D (hmax v+1+n)) := by
      rw [width_eq]
      rcases le_total D (hmax v+1+n) with le | le
      · rw [min_eq_left le,max_eq_left (bit_le le)]
      · rw [min_eq_right le,max_eq_right (bit_le le)]
    have startle : min D (hmax v+1+n) ≤ hmax g-1 := by
      have := min_le_right D (hmax v+1+n); omega
    rw [widthMax, up_joint (fun h => f.offGrid (gUp h startle)),
      up_joint (fun h => off_g z (gUp h startle))]
    -- the chosen route (roof = P): split on the initial roofs before JointData.
    -- A roof equal to P is the translate v+1, Big at stage v > 2 without pricing
    obtain ⟨wF,wG,vP⟩ := weak z
    have translate : Big (v+1) := ⟨Stage2.omegaBaseThreeHalves, rfl,
      orderedOmegaDerivative_translate _ f.row.iv.1
        (by show (3/2:ℚ) ≤ v; linarith [f.row.band])⟩
    by_cases eF : Joint.roofAt F (min D (hmax v+1+n)) = P
    · left; rw [show Joint.roofAt F (min D (hmax v+1+n)) = v+1 by linarith]; exact translate
    by_cases eG : Joint.roofAt g (min D (hmax v+1+n)) = P
    · right; rw [show Joint.roofAt g (min D (hmax v+1+n)) = v+1 by linarith]; exact translate
    have data := joint_data (lt_of_le_of_ne (wF.trans vP) eF) (lt_of_le_of_ne (wG.trans vP) eG)
      pf pg wt low even z w
    have start : 2^(6*min D (hmax v+1+n)+1) ≤ hmax (v+1-width v n) := by
      rw [wb]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
        6*min D (hmax v+1+n)+1 ≤ 6*(hmax v+n+1)+1)).trans (extra.trans power)
    exact Joint.joint_big gain data facts.split (by
      intro i j lowV
      rw [show hmax g-1+1 = hmax g by omega]
      exact BigRows.individual_of_failed f gain walk lowV) start
  · intro guard
    exact BigRows.individual_big gain walk facts f.loss M (by omega) (by omega) cap
      (Individual.least_le z.gridV) (power.trans price)

/-- One erasure at a translate, or a direct index step.
In both cases the new path has a real lead at the old base. -/
theorem tick_lead {b : ℚ} {k e : ℕ} (fb : IsFusible b) (b1 : 1 ≤ b)
    (g : LeastGrid (cellR b k) e) (ep : 0 < e) :
    ∃ (a : ℚ) (i d m : ℕ), IsFusible a ∧ 1 ≤ a ∧ cellR b k - bit e = cellR a i ∧
      CellTrace 2 (cellR b k) d (cellR a (i+m)) ∧ 1 ≤ m := by
  cases k with
  | succ k =>
    have p := positive_depth fb k
    have eq : e = hmax b+1+k+1 := by
      exact le_antisymm (le_of_not_gt fun h => g.2 _ h p.1)
        (le_of_not_gt fun h => p.2 _ h g.1)
    refine ⟨b,k,0,1,fb,b1,?_,.nil _,le_rfl⟩
    rw [eq,ReferenceBit.cell_width,add_sub_cancel_right]
  | zero =>
    have gb := translate_depth.mp g
    have strict : 1 < b := lt_of_le_of_ne b1 fun eq => gb.2 0 ep (eq ▸ gOne 0)
    have lo : 1 ≤ b-bit e := by
      have cmp : 1 + bit e ≤ b := gStep (gOne _) gb.1 strict
      linarith
    have cap : e ≤ hmax b := le_of_not_gt fun lt => gb.2 _ lt (Splits.gridF fb le_rfl)
    obtain ⟨d,m,fa,w,_,gain,_⟩ := counted_cell_erasure fb (by linarith) 0 e gb.1
      (by omega) (fun _ => gb.2)
    refine ⟨b-bit e,0,d,m,fa,lo,?_,?_,by omega⟩
    · rw [show cellR b 0 = b+1 from Theorem6.edge_zero b,
        show cellR (b-bit e) 0 = b-bit e+1 from Theorem6.edge_zero _]
      ring
    · rw [Nat.zero_add]; exact w.lower (by linarith)

def Lead (y y' : ℚ) : Prop :=
  ∀ (a z : ℚ) (i k d L : ℕ), IsFusible a → 1 ≤ a → IsFusible z → 1 ≤ z →
    y' = cellR a i → StoppedSync.Counted z k a i d L →
    ∃ t j, CellTrace 2 y t (cellR z j) ∧ d+L ≤ t ∧ k+1 ≤ j

theorem last_tick {b : ℚ} {k e : ℕ} (ih : IH P) (fb : IsFusible b) (b1 : 1 ≤ b)
    (g : LeastGrid (cellR b k) e) (ep : 0 < e)
    (fy : IsFusible (cellR b k)) (yp : cellR b k < P)
    (old : IsFusible (cellR b k - bit e)) :
    hmax (cellR b k - bit e)+2 ≤ hmax (cellR b k) ∧ Lead (cellR b k) (cellR b k - bit e) := by
  obtain ⟨a,i,d,m,fa,a1,eq,w,mp⟩ := tick_lead fb b1 g ep
  rw [eq] at old ⊢
  obtain ⟨new,np,price⟩ := CellTrace.price_below ih fy yp (w.lower (by norm_num))
  constructor
  · obtain ⟨s,J,L,it⟩ := counted_itinerary (C := 2) (by decide) fa (by norm_num; exact a1) i
    have gain := StoppedSync.cell_height_gain ih it m old (by rw [← eq]; linarith [bit_pos e]) new np
    have two : 2 ≤ m*(L+2) := by
      simpa using Nat.mul_le_mul mp (show 2 ≤ L+2 by omega)
    omega
  · intro A z I k' s L fA _ _ _ same count
    obtain ⟨rfl,rfl⟩ := ReferenceBit.cell_unique fa fA same
    obtain ⟨t,j,path,clock,lead⟩ := StoppedSync.counted_stopped_sync count m
    have : L ≤ m*L := by simpa using Nat.mul_le_mul_right L mp
    exact ⟨d+t,j,w.append path,by omega,by omega⟩

/-- The two inequalities (15) refer to the shifted cells of these very
strict lags. The comparisons still have to be proved in each range. -/
structure Comparison (P F r a b : ℚ) (N p q i k : ℕ) : Prop where
  ih : IH P
  f2 : 2 < F
  fr : F < r
  positive : q < N
  fp : F < P
  rp : r < P
  gf : LeastGrid F N
  gr : LeastGrid r N
  lf : StrictLag F p a i
  lr : StrictLag r q b k
  order : a ≤ b
  time : p < q
  lead : Lead (cellR b k) (cellR b k - bit (N-q))
  first : hmax (cellR a i - bit (N-p)) + p ≤ hmax (cellR b k - bit (N-q)) + q
  second : hmax (cellR b k) + hmax (cellR a i - bit (N-p)) <
    hmax (cellR a i) + hmax (cellR b k - bit (N-q))
  /-- Strict failure (F2): / close some sub-cases by payment (9) against it. -/
  fail : hmax r < hmax F

def Different : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → a < b

def High : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → a < b → 7/4 ≤ a → False

def Low : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → a < b → a < 3/2 → False

/-- Earlier hypothesis, no longer used: kept because `LMiddle` opens it by name. -/
def Middle : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → a < b → 3/2 ≤ a → a < 7/4 → False

/-- Middle slot with `IsFusible r` (`LMiddle`: payment (9) prices r; the caller has
`h.ref_fusible`). Weaker than `Middle`. -/
def MiddleR : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → IsFusible r → a < b → 3/2 ≤ a → a < 7/4 → False

theorem infinite_case (different : Different) (high : High) (low : Low) (middle : MiddleR)
    (h : Tail C P v F g n θ X V K) {d : Descent F K} {e : Descent (ref P v n) K}
    (wf : InteriorPrefix F d.p d.e) (wr : InteriorPrefix (ref P v n) e.p e.e)
    (c : Common P v F g n θ X V K d e) (inf : InfiniteLeftRank (ref P v n)) : False := by
  obtain ⟨b,k,be,lr⟩ := descent_lag e wr inf
  have gr := least_of_exact h.rgrid h.rexact
  have gf := least_of_exact h.Fgrid h.Fexact
  obtain ⟨qt,gy⟩ := lr.2.2.grid gr
  have yp := CellTrace.price_below h.failed.ih h.ref_fusible h.ref_lt lr.2.2.to_trace
  have old := (CellTrace.price_below h.failed.ih c.lower.2
    (by linarith [h.ref_lt,bit_pos (K+1)]) e.shift).1
  have ej : e.j = K+1-e.p := by have := e.depth; omega
  rw [be,ej] at old
  obtain ⟨cost,lead⟩ := last_tick h.failed.ih lr.1 lr.2.1 gy
    (by rw [← ej]; exact e.jpos) yp.1 yp.2.1 old
  have pr := c.priceR
  rw [be,ej] at pr
  have floors := c.thirteen.1
  have loss := h.failed.loss
  by_cases fi : InfiniteLeftRank F
  · obtain ⟨a,i,ae,lf⟩ := descent_lag d wf fi
    have ab := order_bases h lf lr
    have late : d.p < e.p := by
      by_contra! le
      rcases ab.eq_or_lt with same | lt
      · exact loss.not_ge (replacement h.failed.row h.failed.ih gf lf lr.1 (trace_two lr.2.2)
          (.inr ⟨same,gy⟩) (by omega) (by omega))
      · have bound : K+1-e.p ≤ hmax b+1+k :=
          le_of_not_gt fun bad => gy.2 _ bad (ReferenceBit.cell_grid lr.1 k)
        exact loss.not_ge (replacement h.failed.row h.failed.ih gf lf lr.1 (trace_two lr.2.2)
          (.inl ⟨lt,rfl⟩) (by omega) (by omega))
    have pf := c.priceF
    rw [ae,show d.j = K+1-d.p by have := d.depth; omega] at pf
    have cmp : Comparison P F (ref P v n) a b (K+1) d.p e.p i k :=
      ⟨h.failed.ih,tail_lower h,h.F_lt_ref,by have := e.jpos; omega,
       h.F_lt_ref.trans h.ref_lt,h.ref_lt,gf,gr,lf,lr,ab,late,lead,by omega,by omega,loss⟩
    have strict := different cmp
    rcases lt_or_ge a (3/2) with al | al
    · exact low cmp strict al
    rcases lt_or_ge a (7/4) with au | au
    · exact middle cmp h.ref_fusible strict al au
    exact high cmp strict au
  · have hf := (c.fourteen fi).2.2.2.1
    omega

/-- Paired conclusions at the original full points. The word and q of (17)
are at the very endpoint and lag returned by StrictChartConsumer. -/
structure Anchors (F r V : ℚ) (P : ℚ) (H K : ℕ)
    (d : Descent F K) (e : Descent r K) : Prop where
  short : e.p+2 ≤ d.p
  word : ∃ w, e.e = Theorem6.Point 1 w ∧ Theorem6.Digits w ∧ 2 ≤ w.length ∧
    w.headI+1 = d.j+w.length ∧ Theorem6.endBit w + e.p = K+1
  tie : hmax (F-bit (K+1)) = hmax (r-bit (K+1)) ∧
    hmax (r-bit (K+1))+2 = hmax F ∧ hmax r+1 = hmax F
  exactA : ExactOmega (F+bit (K+1))
  ga : EnxLimit.Grid (F+bit (K+1)) K
  lower : V-bit H < F+bit (K+1)
  upper : F+bit (K+1) ≤ V
  roof : IsFusible (r+bit (K+1))
  below : r+bit (K+1) < P
  finite : ¬ InfiniteLeftRank (r+bit (K+1))

theorem upper_grid {x : ℚ} (grid : EnxLimit.Grid x (K+1)) (off : ¬ EnxLimit.Grid x K) :
    EnxLimit.Grid (x+bit (K+1)) K := by
  rw [show x+bit (K+1) = x-bit (K+1) + bit K by linarith [bit_succ K]]
  exact gAdd (grid_drop grid off) (grid_bit _)

set_option maxHeartbeats 1200000 in
theorem anchors (h : Tail C P v F g n θ X V K) {d : Descent F K} {e : Descent (ref P v n) K}
    (wf : InteriorPrefix F d.p d.e) (wr : InteriorPrefix (ref P v n) e.p e.e)
    (c : Common P v F g n θ X V K d e) (fin : ¬ InfiniteLeftRank (ref P v n)) :
    Anchors F (ref P v n) V P (hmax g) K d e := by
  have nf : ¬ InfiniteLeftRank F := fun inf => fin (fun i => transfer_rank h i (inf i))
  obtain ⟨_,endF,_,_,rank,no⟩ := c.fourteen nf
  have rr := transfer_rank h _ rank
  have f2 := tail_lower h
  have r2 : 15/8 ≤ ref P v n := by linarith [h.F_lt_ref]
  have ih := h.failed.ih
  obtain ⟨j,p,q,y,w,ij,_,df,price,floors,shift,tie,miss,dr,ye,digits,size,head,bits,_,late,_⟩ :=
    PriceLaws.finite_reference_price ih (by linarith : 15/8 ≤ F) h.Fgrid h.Fexact rank no
      (c.upper.2.1.trans h.ref_lt.le) c.upper.2.2 r2 h.ref_lt h.rgrid h.rexact fin rr
      ⟨c.thirteen.1,c.thirteen.2.1,h.failed.loss⟩
  have small : y < 2 := by
    have pos := Theorem6.value_pos (w := w) (by intro hw; simp [hw] at size)
    rw [ye]; unfold Theorem6.Point; push_cast; linarith
  obtain ⟨pf,_⟩ := stop_unique wf (descends_iff.mp df)
    (.inl (by rw [endF]; linarith [bit_pos d.j])) (.inl (sub_lt_self _ (bit_pos j)))
  obtain ⟨qr,endpoint⟩ := stop_unique wr (descends_iff.mp dr)
    (.inl (e.stop.resolve_left (mt e.pure_iff.mp fin)).2) (.inl small)
  have rp : ref P v n + bit (K+1) < P := by
    have hd : bit (K+1) < bit (hmax v+1+n+1) :=
      bit_lt (by have deep := h.deep; have := h.wide; omega)
    rw [bit_succ (hmax v+1+n), ← width_eq] at hd
    have le : width v n ≤ gapOf v :=
      div_le_self (gapOf_pos v).le (one_le_pow₀ (by norm_num))
    unfold width at hd le
    have top := (strict_parent h).2
    unfold Theorem6.edge Theorem6.S at top
    have e2 : gapOf v / 2^(n+1) = gapOf v / 2^n / 2 := by rw [pow_succ, div_div]
    rw [ref_eq]; linarith [gapOf_pos v]
  have ga := upper_grid h.Fgrid h.Fexact
  refine ⟨by omega, ⟨w,endpoint.trans ye,digits,size,by omega,by omega⟩, ⟨floors,shift,tie⟩,
    ⟨c.upper.2.2,?_⟩,ga,by linarith [h.FV,h.pos,bit_pos (K+1)],?_,?_,rp,?_⟩
  · intro acc
    have prev := (infinite_accumulation_iff_previous_half_tick
      (by linarith [bit_pos (K+1)]) c.upper.1 ga).mp acc
    rw [add_sub_cancel_right] at prev
    exact nf prev
  · have le : F + bit (K+1) ≤ V := gStep h.Fgrid
      (gUp h.Vgrid (by have := h.deep; omega)) (by linarith [h.FV,h.small])
    exact le
  · apply Shape.rounded h.ref_fusible (upper_grid h.rgrid h.rexact)
    · linarith [bit_pos (K+1)]
    · change ref P v n + bit (K+1) - bit K < ref P v n
      linarith [bit_succ K,bit_pos (K+1)]
    · change ref P v n < ref P v n + bit (K+1) + bit K
      linarith [bit_pos K,bit_pos (K+1)]
  · intro inf
    have bad := (finite_rank_of_infinite_exact_right_anchor ih _ r2 _ h.rgrid h.rexact
      rr miss rp.le inf).1
    omega

/-- pending. All clauses apply to one actual drop, including departure
from one. No existence beyond the original cutoff. -/
def Distance : Prop := ∀ {P x : ℚ}, IH P → InfiniteLeftRank x → 2 ≤ x → x < P →
  ∃ D d J, DropC 2 x d (Dp 2 J) ∧ PullBack.NextInfinite P x D ∧
    PullBack.DistanceProfile x D d J

theorem reuse (walk : Walk) (distance : Distance) (data : Local P v X V r n D l H)
    (one : ExactOmega V) (inf : InfiniteLeftRank r) (grid : EnxLimit.Grid r H)
    (below : r + bit H < P) : InfiniteLeftRank (r + bit H) := by
  obtain ⟨d,k,trace,prec,time⟩ := bind_visit data one (walk data)
  obtain ⟨s,J,drop,clock,grade⟩ := gate trace
  obtain ⟨E,t,I,path,next,profile⟩ :=
    distance data.ih inf (infinite_left_rank_ge_two inf) data.below
  obtain ⟨eq,same⟩ := dropC_unique drop path
  have prices := congrArg hmax same
  rw [StoppedSync.gate_price,StoppedSync.gate_price] at prices
  have bound : H+2 ≤ E := by have deep := data.deep; have := profile.dist; omega
  have tiny := bit_lt (show H < E by omega)
  exact infinite_rank_round_up_unconditional (next.reach (by linarith)) (gAdd grid (grid_bit _))
    (by linarith) (by linarith [bit_pos E])

/-- Weak floor-one synchronization from the actual counted cut-two theorem.
The endpoint test matters even when d = 0. -/
theorem sync : PullBack.StoppedSync := by
  intro a y n e i d fa _ fy y1 w
  have end2 : 2 ≤ cellR y i := by linarith [(ReferenceBit.cell_bounds y i).1]
  obtain ⟨L,path⟩ := StoppedSync.count_trace fa fy y1 (PullBack.trace_floor w end2)
  obtain ⟨D,j,tr,clock,lead⟩ := StoppedSync.counted_stopped_sync path e
  exact ⟨D,j,tr.lower (by norm_num),by omega,lead⟩

/-- Proper truncation at column k, including zero. -/
def Proper (θ ξ : ℚ) (H k : ℕ) : Prop :=
  H ≤ k ∧ EnxLimit.Grid ξ k ∧ 0 ≤ ξ ∧ ξ < θ ∧ θ < ξ + bit k

def StageOrder (x y : ℚ) := ∀ b : OmegaBase, OrderedOmegaDerivative b x → OrderedOmegaDerivative b y

-- At a lower edge, the infinity transfer alone does not give ordered stages.
def PrefixStage : Prop := ∀ {C n K : ℕ} {P v F g θ X V : ℚ},
  Tail C P v F g n θ X V K → ref P v n-θ = v+1-width v n →
  InfiniteLeftRank (V-bit (hmax g)) → StageOrder (V-bit (hmax g)) (ref P v n-θ)

theorem prefix_order (edge : PrefixStage) (h : Tail C P v F g n θ X V K)
    {ξ : ℚ} {k : ℕ} (cut : Proper θ ξ (hmax g) k)
    (inf : InfiniteLeftRank (V-bit (hmax g)+ξ)) :
    StageOrder (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) := by
  obtain ⟨hk,gξ,pos,lt,room⟩ := cut
  have base := h.base_le_R
  have row := h.failed.row
  rcases (base.trans (le_add_of_nonneg_right pos)).eq_or_lt with eq | strict
  · have zero : ξ = 0 := by linarith
    rw [zero,add_zero] at inf
    rw [zero,add_zero,add_zero]
    exact edge h (by unfold width; linarith) inf
  let Q := P-(θ-ξ)/2
  have qp : Q < P := by unfold Q; linarith
  have lo : Theorem6.edge v n < Q := by
    rw [ref_eq] at strict
    unfold Theorem6.edge Theorem6.S Q
    linarith
  have hi : Q < Theorem6.edge v (n+1) := qp.trans (strict_parent h).2
  have sp : Split Q (V-bit (hmax g)+ξ) g := by
    refine ⟨inf 0,row.split.right,?_,?_⟩
    · have bound := parent_lt row
      rw [abs_lt]
      constructor <;> linarith [h.FV,row.split.value,h.VL,row.high.2]
    · unfold Q; linarith [h.FV,row.split.value]
  have eq : ref P v n-θ+ξ = ref Q v n := by rw [ref_eq,ref_eq]; unfold Q; ring
  rw [eq]
  intro b stage
  exact StageTransfer.stage_transfer_window (m := 0) h.failed.ih row.iv.1 lo hi qp.le
    stage row.split.right sp

/-- Meeting and first-source visits are separate, as required by
PullBack.pullback_early_meeting. Indices at the same base compare precisions. -/
def Early (x y : ℚ) : Prop :=
  ∃ (a : ℚ) (i j s t : ℕ), IsFusible a ∧ 1 ≤ a ∧ CellTrace 1 x s (cellR a i) ∧
    CellTrace 1 y t (cellR a j) ∧ i < j ∧ t+j < s+i

def Meet : Prop := ∀ {P x y : ℚ} {Dx dx Jx Dy dy Jy : ℕ}, IH P →
  InfiniteLeftRank x → InfiniteLeftRank y → x < y → y < P → StageOrder x y →
  DropC 2 x dx (Dp 2 Jx) → PullBack.DistanceProfile x Dx dx Jx →
  DropC 2 y dy (Dp 2 Jy) → PullBack.DistanceProfile y Dy dy Jy →
  Dy < Dx → Jx < Jy → Early x y

def VisitA (x y : ℚ) : Prop :=
  ∃ (a : ℚ) (i m p t : ℕ), StrictLag x p a i ∧ CellTrace 1 y t (cellR a (i+m)) ∧
    0 < m ∧ t+(i+m) < p+i

def VisitB (V R : ℚ) (H : ℕ) : Prop :=
  ∃ (Z a : ℚ) (p i s k : ℕ) (b : OmegaBase), StrictLag (V-bit H) p a i ∧
    Limit Z ∧ b.val = Z ∧ OrderedOmegaDerivative b V ∧
    CellTrace 1 R s (cellR Z k) ∧ H-p < hmax Z+1+k ∧ s+1+(hmax Z+1+k) < H

def PriorVisit : Prop := ∀ {P x y z : ℚ} {i j s t : ℕ}, IH P →
  InfiniteLeftRank x → x < y → y < P → StageOrder x y → IsFusible z → 1 ≤ z →
  CellTrace 1 x s (cellR z i) → CellTrace 1 y t (cellR z j) → i < j →
  ∃ (a : ℚ) (k m p q : ℕ), StrictLag x p a k ∧ CellTrace 1 y q (cellR a (k+m)) ∧
    0 < m ∧ p ≤ s

theorem first_meeting (prior : PriorVisit) {x y : ℚ} (ih : IH P)
    (inf : InfiniteLeftRank x) (lt : x < y) (below : y < P) (order : StageOrder x y)
    (early : Early x y) : VisitA x y := by
  obtain ⟨z,i,j,s,t,fz,z1,wx,wy,ij,budget⟩ := early
  obtain ⟨a,k,m,p,q,lag,visit,pos,ps⟩ := prior ih inf lt below order fz z1 wx wy ij
  have pb := PullBack.pullback_early_meeting sync lag.1 lag.2.1 fz z1
    lag.2.2.to_trace visit wx wy ps budget
  exact ⟨a,k,m,p,q,lag,visit,pos,pb.2.2.2⟩

/- Both sides of (18) use e = ν(A), only after A < V. -/
set_option maxHeartbeats 1200000 in
theorem prefix_meeting (distance : Distance) (stage : PrefixStage) (meet : Meet)
    (h : Tail C P v F g n θ X V K) {d : Descent F K} {q : Descent (ref P v n) K}
    (c : Common P v F g n θ X V K d q) (a : Anchors F (ref P v n) V P (hmax g) K d q)
    (lt : F+bit (K+1) < V) :
    ∃ ξ k, Proper θ ξ (hmax g) k ∧ InfiniteLeftRank (V-bit (hmax g)+ξ) ∧
      Early (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) := by
  let A := F+bit (K+1)
  obtain ⟨e,ga⟩ := least_exists (a.exactA.1 0)
  have ek : e ≤ K := le_of_not_gt fun bad => ga.2 _ bad a.ga
  have he : hmax g < e := by
    by_contra! bad
    have step : F+bit (K+1)+bit (hmax g) ≤ V := gStep (gUp ga.1 bad) h.Vgrid lt
    linarith [a.lower]
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  subst e
  have left := grid_drop ga.1 (ga.2 k (by omega))
  let ξ := θ + bit (K+1) - bit (k+1)
  let x := V-bit (hmax g)+ξ
  let y := ref P v n-θ+ξ
  have xx : x = A-bit (k+1) := by unfold x A ξ; linarith [h.FV]
  have yy : y+bit (k+1) = ref P v n + bit (K+1) := by unfold y ξ; ring
  have base := gSub h.Vgrid (grid_bit _)
  have gx : EnxLimit.Grid x k := by rw [xx]; exact left
  have Hk : hmax g ≤ k := by omega
  have grid : EnxLimit.Grid ξ k := by
    have sub := gSub gx (gUp base Hk)
    unfold x at sub; rwa [add_sub_cancel_left] at sub
  have fit : V-bit (hmax g)+bit (k+1) ≤ A := gStep (gUp base he.le) ga.1 a.lower
  have proper : Proper θ ξ (hmax g) k := by
    refine ⟨Hk,grid,?_,?_,?_⟩
    · unfold x at xx; linarith
    · unfold ξ; linarith [bit_lt (show k+1 < K+1 by omega)]
    · unfold ξ; linarith [bit_succ k,bit_pos (K+1),bit_pos k]
  have a2 : 2 < A := by unfold A; linarith [tail_lower h, bit_pos (K+1)]
  have ix : InfiniteLeftRank x := xx.symm ▸ infinite_rank_previous_tick a.exactA.1 ga a2
  have st : StageOrder x y := prefix_order stage h proper ix
  have iy := (st omegaBaseOne ((orderedOmegaDerivative_one_iff x).mpr ix)).infinite
  have xy : x < y := by unfold x y; linarith [h.FV,h.F_lt_ref]
  have below : y+bit (k+1) < P := by rw [yy]; exact a.below
  have yp : y < P := by linarith [bit_pos (k+1)]
  have empty : ∀ w, x < w → w < x+bit (k+1) → ¬ InfiniteLeftRank w := by
    rw [xx,sub_add_cancel]; exact fun _ => exact_omega_open_left_cell_empty a.exactA ga
  have upper : InfiniteLeftRank (x+bit (k+1)) := by rw [xx,sub_add_cancel]; exact a.exactA.1
  have gy : EnxLimit.Grid (y+bit (k+1)) (k+1) := by
    have gridY := gAdd (gUp h.R_grid Hk) grid
    exact gAdd (gUp gridY (by omega)) (grid_bit _)
  have fin : ¬ InfiniteLeftRank (y+bit (k+1)) := by rw [yy]; exact a.finite
  obtain ⟨Dx,dx,Jx,wx,nx,px⟩ := distance h.failed.ih ix (infinite_left_rank_ge_two ix) (xy.trans yp)
  obtain ⟨Dy,dy,Jy,wy,ny,py⟩ := distance h.failed.ih iy (infinite_left_rank_ge_two iy) yp
  have xb : x + bit (k+1) < P := by linarith
  have price := (c.truncation ξ k Hk grid proper.2.2.1 proper.2.2.2.1 proper.2.2.2.2).2.2
  have J := PullBack.early_meeting_precision nx px ny py price upper xb empty gy below fin
  have ex := PullBack.distance_eq_of_empty_cell nx upper xb empty
  have ey := PullBack.distance_lt_of_finite_roof ny gy below fin
  exact ⟨ξ,k,proper,ix,meet h.failed.ih ix iy xy yp st wx px wy py (by omega) J⟩

structure Cut (P V R θ ξ Z a ρ δ : ℚ) (H k p q j : ℕ) : Prop where
  ih : IH P
  below : R+ξ < P
  aligned : EnxLimit.Grid (R+(ξ-δ)) (p+j)
  stage : ∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b (R+(ξ-δ))
  old : Proper θ ξ H k
  pos : 0 < ξ
  source : StrictLag (V-bit H+ξ) p a 0
  target : InteriorPrefix (R+ξ) q (a+1+ρ)
  order : q < p
  lim : Limit Z
  grid : EnxLimit.Grid Z j
  small : Z-a < bit j
  wide : 2*ρ < Z-a
  rise : 0 < ρ
  top : Z+1 ≤ R+ξ
  delta : δ = bit p*(bit j-(Z-a))
  cases : (p+j < k ∧ Proper θ (ξ-δ) H (p+j) ∧ InfiniteLeftRank (V-bit H+(ξ-δ)) ∧
      ∃ i, j = hmax Z+1+i ∧ CellTrace 1 (V-bit H+(ξ-δ)) (p-1) (cellR Z i)) ∨
    (p+j = H ∧ ξ = δ ∧ (∃ A i, StrictLag (V-bit H) p A i) ∧
      ∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b V)

def MakeCut : Prop := ∀ {C n K k l D : ℕ} {P v F g θ X V ξ : ℚ},
  Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = tail P v g n →
  Proper θ ξ (hmax g) k → 0 < ξ → InfiniteLeftRank (V-bit (hmax g)+ξ) →
  VisitA (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) →
  ∃ Z a ρ δ p q j, Cut P V (ref P v n-θ) θ ξ Z a ρ δ (hmax g) k p q j

/-- Earlier hypothesis, no longer used by `shorten`: kept because `CutPull`'s `lower_proved`
targets it. Quantifies over every qualifying chart; see `LowerFirst`. -/
def Lower : Prop := ∀ {P V R θ ξ Z a ρ δ : ℚ} {H k p q j t : ℕ},
  Cut P V R θ ξ Z a ρ δ H k p q j →
  ∀ e : StrictRankEdge (T^[t+1] (R+ξ)) (T^[t] (R+ξ)),
  let w := T^[t+1] (R+ξ) - 1
  t+1 ≤ q → Z ≤ e.base → a+ρ ≤ w → w < Z →
  bit (t+1)*(e.base-w) < bit (t+1+e.scale) →
  bit q*(Z-a-ρ) ≤ bit (t+1)*(e.base-w) → bit p*(Z-a) < bit q*(Z-a-ρ) →
  t+1+e.scale < p+j ∧ bit (t+1)*(w-(e.base-bit e.scale)) ≤ δ ∧
    CellTrace 1 (R+(ξ-δ)) t (cellR e.base e.idx)

/-- `LowerFirst` asks for the conclusion at some chart satisfying the crossing bounds. `Lower` requires it at every such chart. -/
def LowerFirst : Prop := ∀ {P V R θ ξ Z a ρ δ : ℚ} {H k p q j : ℕ},
  Cut P V R θ ξ Z a ρ δ H k p q j →
  ∃ (t : ℕ) (e : StrictRankEdge (T^[t+1] (R+ξ)) (T^[t] (R+ξ))),
    t+1 ≤ q ∧ Z ≤ e.base ∧ a+ρ ≤ T^[t+1] (R+ξ) - 1 ∧ T^[t+1] (R+ξ) - 1 < Z ∧
    bit (t+1)*(e.base-(T^[t+1] (R+ξ) - 1)) < bit (t+1+e.scale) ∧
    bit q*(Z-a-ρ) ≤ bit (t+1)*(e.base-(T^[t+1] (R+ξ) - 1)) ∧ bit p*(Z-a) < bit q*(Z-a-ρ) ∧
    t+1+e.scale < p+j ∧ bit (t+1)*((T^[t+1] (R+ξ) - 1)-(e.base-bit e.scale)) ≤ δ ∧
    CellTrace 1 (R+(ξ-δ)) t (cellR e.base e.idx)

theorem shorten (lower : LowerFirst)
    {R ξ Z a ρ δ : ℚ} {k p q j : ℕ} (u : Cut P V R θ ξ Z a ρ δ H k p q j) :
    VisitB V R H ∨ ∃ ξ' k', k' < k ∧ Proper θ ξ' H k' ∧ InfiniteLeftRank (V-bit H+ξ') ∧
      Early (V-bit H+ξ') (R+ξ') := by
  obtain ⟨t,e,tq,zb,lo,hi,b1,b2,b3,lt,eq,tr⟩ := lower u
  obtain ⟨lead,same⟩ := Walk6.crossing_visits_Z e zb lo hi u.rise (tq.trans_lt u.order) u.grid u.small
    (eq.trans_eq u.delta)
  unfold StrictRankEdge.scale at lt lead
  rw [same] at lt lead tr
  rcases u.cases with ⟨sm,good,inf,i,prec,walk⟩ | ⟨cut,zero,⟨A,i,lag⟩,b,hb,stage⟩
  · have early := PullBack.case_one_meeting (p := p) (t := t+1) (j := j)
      (M := hmax Z+1+e.idx) (Nat.succ_pos _) lt
    have z1 : 1 ≤ Z := by linarith [u.source.2.1,u.wide,u.rise]
    exact .inr ⟨ξ-δ,p+j,sm,good,inf,Z,i,e.idx,p-1,t,u.lim.1,z1,walk,tr,by omega,by omega⟩
  · subst zero
    rw [sub_self,add_zero] at tr
    exact .inl ⟨Z,A,p,i,t,e.idx,b,lag,u.lim,hb,stage,tr,by omega,by omega⟩

theorem pull (prior : PriorVisit) (stage : PrefixStage) (makeCut : MakeCut)
    (lower : LowerFirst)
    (z : Normal C P v F g n D l X V) (h : Tail C P v F g n θ X V K)
    (eq : θ = tail P v g n) (k : ℕ) (ξ : ℚ) (proper : Proper θ ξ (hmax g) k)
    (inf : InfiniteLeftRank (V-bit (hmax g)+ξ)) (early : Early (V-bit (hmax g)+ξ) (ref P v n-θ+ξ)) :
    VisitA (V-bit (hmax g)) (ref P v n-θ) ∨ VisitB V (ref P v n-θ) (hmax g) := by
  induction k using Nat.strong_induction_on generalizing ξ with
  | h k rec =>
    have st := prefix_order stage h proper inf
    have first := first_meeting prior h.failed.ih inf
      (by linarith [h.FV,h.F_lt_ref] : V-bit (hmax g)+ξ < ref P v n-θ+ξ)
      (by linarith [h.ref_lt,proper.2.2.2.1]) st early
    rcases proper.2.2.1.eq_or_lt with zero | pos
    · rw [← zero,add_zero,add_zero] at first
      exact .inl first
    obtain ⟨Z,a,ρ,δ,p,q,j,u⟩ := makeCut z h eq proper pos inf first
    rcases shorten lower u with b | ⟨η,k',lt,next,rank,visit⟩
    · exact .inr b
    exact rec k' lt η next rank visit

/-- P has been reset, and Z is the *maximal* stage of V. -/
structure Fixed (P v X V R Z : ℚ) (n l H p : ℕ) : Prop where
  ih : IH P
  fv : IsFusible v
  band : 2 < v
  cap : v+1 ≤ P
  deep : l+6 ≤ H
  high : v+2*gapOf v ≤ X
  upper : X+bit l < P
  exactU : ExactOmega (X+bit l)
  below : R < P
  baseR : v+1-width v n ≤ R
  top : R < v+1
  major : 1 < Z
  price : ∀ E, LeastGrid (X+bit l) E → H+1 = hmax (X+bit l)+2*(l-E)
  stage : ∃ b : OmegaBase, b.val = Z ∧ ExactOrderedOmegaDerivative b V
  lag : ∃ a i, StrictLag (V-bit H) p a i

/-- Separate precision and time tests on the same Y trace (22). -/
structure Column (X V R Z Y v b : ℚ) (n l H p L q k s i : ℕ) : Prop where
  length : L ≤ l
  gu : EnxLimit.Grid (X+bit l) L
  gv : EnxLimit.Grid V L
  sum : X+bit l+V = (v+2*gapOf v-width v n)+Y+bit L
  lower : v+1-width v n ≤ Y
  upper : Y ≤ R
  order : V < Y
  inf : InfiniteLeftRank Y
  lag : StrictLag Y q b k
  walk : CellTrace 2 (cellR b k) s (cellR Z i)
  prec : L+(H-l)+1 ≤ hmax Z+1+i+p
  time : q+s+(hmax Z+1+i)+2 ≤ L+(H-l)

def BoundVisit : Prop := ∀ {C n K l D : ℕ} {P v F g θ X V : ℚ},
  Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = tail P v g n →
  ¬ InfiniteLeftRank (ref P v n) → F+bit (K+1) < V →
  let R := ref P v n-θ
  VisitA (V-bit (hmax g)) R ∨ VisitB V R (hmax g) →
  ∃ (Z b : ℚ) (p q k s i : ℕ), (∃ a j, StrictLag (V-bit (hmax g)) p a j) ∧
    1 < Z ∧ (∃ B : OmegaBase, B.val = Z ∧ ExactOrderedOmegaDerivative B V) ∧
    StrictLag R q b k ∧ CellTrace 2 (cellR b k) s (cellR Z i) ∧
    hmax g+1 ≤ hmax Z+1+i+p ∧ q+s+(hmax Z+1+i)+2 ≤ hmax g

def PureMatch : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  q = 0 → p ≤ s+1

/-- The list, columns and per-move walk estimates, not just
the numerical induction of PullBack.count_24. -/
def RoofSteps : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i d : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z Y v b n l H p L q k s i →
  0 < q → LeastGrid Y d → d ≤ L →
  ∃ (ms : List PullBack.RoofMove) (c : ℕ),
    d+ms.length = L ∧ PullBack.colAfter c ms + p = L ∧
    (d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z) →
      hmax b+1+k+ms.count .succMove ≤ s+c)

theorem compare_column (pureMatch : PureMatch) (steps : RoofSteps)
    {R Z Y b : ℚ} {p L q k s i : ℕ} (f : Fixed P v X V R Z n l H p)
    (u : Column X V R Z Y v b n l H p L q k s i) :
    0 < q ∧ LeastGrid Y L ∧ Limit Z ∧ ∃ j, b = S^[j] Z := by
  have h23 := PullBack.count_23 u.prec u.time
  have pos : 0 < q := Nat.pos_of_ne_zero fun zero =>
    PullBack.pure_start_excluded h23 zero (pureMatch f u zero)
  obtain ⟨d,g⟩ := least_exists (u.inf 0)
  have bound : d ≤ q+(hmax b+1+k) := by
    obtain ⟨le,grid⟩ := u.lag.2.2.grid g
    have : d-q ≤ hmax b+1+k := le_of_not_gt fun lt =>
      grid.2 _ lt (ReferenceBit.cell_grid u.lag.1 k)
    omega
  have dl : d ≤ L := by
    let M := hmax v+1+n
    have gv : EnxLimit.Grid v M := Splits.gridF f.fv (by unfold M; omega)
    have gm : EnxLimit.Grid (2*gapOf v) M := by
      rw [two_gapOf]; exact gUp (grid_bit _) (by unfold M; omega)
    have gw : EnxLimit.Grid (width v n) M := by rw [width_eq]; exact grid_bit _
    have c := gSub (gAdd gv gm) gw
    have eq : Y = X+bit l+V-(v+2*gapOf v-width v n)-bit L := by linarith [u.sum]
    rcases le_or_gt M L with ml | ml
    · apply le_of_not_gt
      intro lt
      apply g.2 L lt
      rw [eq]
      exact gSub (gSub (gAdd u.gu u.gv) (gUp c ml)) (grid_bit _)
    have gy : EnxLimit.Grid Y M := by
      rw [eq]
      exact gSub (gSub (gUp (gAdd u.gu u.gv) ml.le) c) (gUp (grid_bit _) ml.le)
    have top : Y < v+1 := u.upper.trans_lt f.top
    have step : Y+bit M ≤ v+1 := gStep gy (gAdd gv (gOne _)) top
    have wb : width v n = bit (hmax v+n+1) := by rw [width_eq,show hmax v+1+n = hmax v+n+1 by omega]
    have bot : Y = v+1-bit (hmax v+n+1) := by
      change Y+bit (hmax v+1+n) ≤ v+1 at step
      rw [← width_eq] at step
      linarith [u.lower]
    have occ : IsFusible (base Y) := (base_spec (by linarith [infinite_left_rank_ge_two u.inf] : 1 ≤ Y)).1
    have head : Y = cellR (base Y) (idx Y) := by
      rw [bot]; exact (StageTransfer.bottom_reference_pure f.fv (by linarith [f.band]) n).1
    have one : 1 ≤ base Y := by
      rw [bot]; exact le_trans (by norm_num) (StageTransfer.bottom_reference_base_ge_two f.fv f.band n)
    have start : StrictLag Y 0 (base Y) (idx Y) :=
      ⟨occ,one,by rw [← head]; exact .nil _⟩
    exact (pos.ne' (lag_unique u.lag start).1).elim
  obtain ⟨ms,c,len,last,cost⟩ := steps f u pos g dl
  have h24 := (PullBack.count_24 ms len last bound h23).2.2
  have good : ¬ (d < L ∨ ¬ (Limit Z ∧ ∃ j, b = S^[j] Z)) :=
    fun bad => PullBack.comparison_count_contradiction h24 (cost bad)
  have eq := le_antisymm dl (le_of_not_gt fun bad => good (.inl bad))
  exact ⟨pos,eq ▸ g,Classical.byContradiction fun bad => good (.inr bad)⟩

/-- The first comparison is at R. The extra data are available
only to this caller. -/
def Rigid : Prop := ∀ {C n D l p q k s i : ℕ} {P v F g X V R Z b : ℚ},
  Normal C P v F g n D l X V → R = ref P v n - tail P v g n →
  Fixed P v X V R Z n l (hmax g) p → Column X V R Z R v b n l (hmax g) p l q k s i →
  0 < q → LeastGrid R l → Limit Z → (∃ j, b = S^[j] Z) →
  D = l ∧ s+2 = hmax g-l ∧ b = S^[s] Z ∧ q+(hmax b+1+k) = l ∧
    0 < k ∧ hmax Z+1+i = hmax b+1+k ∧ R+bit l < v+1

/-- EqualLift with the row `Normal` and `R = ref − tail` (`Shifts`: the split
uses both; they are in scope at `twice`). -/
def EqualLiftN : Prop := ∀ {C D : ℕ} {P v F g X V R Z b : ℚ} {n l p q k s i E : ℕ},
  Normal C P v F g n D l X V → R = ref P v n - tail P v g n →
  Fixed P v X V R Z n l (hmax g) p → Column X V R Z R v b n l (hmax g) p l q k s i →
  0 < q → LeastGrid R l → Limit Z → b = S^[s] Z → R+bit l < v+1 →
  LeastGrid (X+bit l) E → LeastGrid V E →
  ∃ A : OmegaBase, A.val = Z ∧ OrderedOmegaDerivative (omegaBaseSucc^[s+1] A) R

def Shift : Prop := ∀ {P v X V R Z b : ℚ} {n l H p q k s i E e : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z R v b n l H p l q k s i →
  0 < q → LeastGrid R l → Limit Z → b = S^[s] Z → R+bit l < v+1 →
  LeastGrid (X+bit l) E → LeastGrid V e → E < l → e ≠ E →
  let J := max E e
  let Y := R + bit l - bit J
  J < l ∧ v+1-width v n ≤ Y ∧ Y ≤ R ∧ V < Y ∧ LeastGrid (R+bit l) J ∧
    ∃ d, d < J ∧ EnxLimit.Grid Y d

def NewTrace : Prop := ∀ {P v X V R Z b : ℚ} {n l H p q k s i J : ℕ},
  Fixed P v X V R Z n l H p → Column X V R Z R v b n l H p l q k s i →
  0 < q → LeastGrid R l → b = S^[s] Z → q+(hmax b+1+k) = l → 0 < k →
  LeastGrid (R+bit l) J → J < l →
  let Y := R + bit l - bit J
  V < Y → InfiniteLeftRank Y ∧ ∃ (b' : ℚ) (q' k' s' i' : ℕ),
    StrictLag Y q' b' k' ∧ CellTrace 2 (cellR b' k') s' (cellR Z i') ∧
    q'+s' = q+s ∧ q+(hmax Z+1+i') = J

theorem succ_val (A : OmegaBase) (s : ℕ) :
    (omegaBaseSucc^[s] A).val = S^[s] A.val := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg S ih

set_option maxHeartbeats 1000000 in
theorem twice (pureMatch : PureMatch) (steps : RoofSteps) (rigid : Rigid)
    (equalLift : EqualLiftN) (shift : Shift) (newTrace : NewTrace)
    (z : Normal C P v F g n D l X V) {R Z b : ℚ} {p q k s i : ℕ}
    (eq : R = ref P v n - tail P v g n)
    (f : Fixed P v X V R Z n l (hmax g) p)
    (u : Column X V R Z R v b n l (hmax g) p l q k s i) : False := by
  obtain ⟨pos,gr,lim,run⟩ := compare_column pureMatch steps f u
  obtain ⟨same,clock,bs,depth,kp,prec,top⟩ := rigid z eq f u pos gr lim run
  obtain ⟨E,gu⟩ := least_exists (z.exactU.1 0)
  obtain ⟨e,gv⟩ := least_exists (z.infiniteV 0)
  have el : E < l := by
    have le := le_of_not_gt fun lt => gu.2 l lt u.gu
    exact lt_of_le_of_ne le fun h => (z.half ((z.depths E gu).2.mpr h)).ne same
  by_cases aligned : e = E
  · subst e
    obtain ⟨A,az,high⟩ := equalLift z eq f u pos gr lim bs top gu gv
    have exactB := (lag_stage u.lag f.ih f.below.le (omegaBaseSucc^[s] A)).mpr
      (by rw [succ_val,az,bs])
    rw [Function.iterate_succ_apply'] at high
    exact exactB.2 high
  let J := max E e
  let Y := R+bit l-bit J
  obtain ⟨jl,lo,hi,vy,gb,d,dj,gy⟩ := shift f u pos gr lim bs top gu gv el aligned
  obtain ⟨iy,b',q',k',s',i',first,walk,t,total⟩ :=
    newTrace f u pos gr bs depth kp gb jl vy
  have col : Column X V R Z Y v b' n l (hmax g) p J q' k' s' i' := by
    have a := u.prec
    have c := u.time
    have deep := z.deep
    refine ⟨jl.le,gUp gu.1 (le_max_left _ _),gUp gv.1 (le_max_right _ _),
      ?_,lo,hi,vy,iy,first,walk,?_,?_⟩
    · unfold Y; linarith [u.sum]
    · unfold J; omega
    · unfold J; omega
  exact (compare_column pureMatch steps f col).2.1.2 _ dj gy

theorem normalize (move : LastMove) (upperPrice : UpperPrice) (credit : CompetingCredit)
    (half : HalfRollback) (gap : Gap) (align : AlignWidth)
    (weak : RoofWeak) (pf : PersistF) (pg : PersistG)
    (wt : Weight) (low : LowZero) (even : EvenFloor)
    (m : Minimal C P v F g n) (lim : Limit F) (short : hmax g < hmax F)
    (s : Surv P v g n D) (miss : Missing g D) (inf : InfiniteLeftRank (up g (bit D))) :
    ∃ l X V, Normal C P v F g n D l X V := by
  rcases move m.failed lim short s miss inf with both | ⟨f₀,l,X,V,a,b,z⟩
  · exact (no_transition m.failed both).elim
  obtain ⟨deep,cap,hx,one,depths⟩ := scale upperPrice credit m short z
  subst a
  have w := align m.failed s z.start deep
  have bound := wide w z.start deep
  have succ : g = S X := by
    change g = X + bit (hmax X+1)
    rw [hx]
    simpa [bit] using z.right
  refine ⟨l,X,V,big_rows align weak pf pg wt low even ?_⟩
  refine ⟨m.failed,lim,short,s,miss,z.start,deep,cap,z.high,z.grid,z.occupied,hx,
    succ,z.exactU,z.belowU,depths,?_,z.mid,z.gridV,z.belowV,z.infiniteV,?_,f₀,inf,?_⟩
  · exact fun rank => half m.failed s z.start deep z.high z.grid succ hx rank z.mid
  · simpa [bit] using z.left
  · exact gap m.failed (by omega)

set_option maxHeartbeats 1000000 in
theorem finite_case (align : AlignWidth) (walk : Walk) (distance : Distance)
    (stage : PrefixStage) (meet : Meet) (prior : PriorVisit)
    (makeCut : MakeCut) (lower : LowerFirst)
    (boundVisit : BoundVisit) (pureMatch : PureMatch) (steps : RoofSteps)
    (rigid : Rigid) (equalLift : EqualLiftN) (shift : Shift) (newTrace : NewTrace)
    (z : Normal C P v F g n D l X V) (h : Tail C P v F g n θ X V K)
    (eq : θ = tail P v g n) {d : Descent F K} {e : Descent (ref P v n) K}
    (wf : InteriorPrefix F d.p d.e) (wr : InteriorPrefix (ref P v n) e.p e.e)
    (c : Common P v F g n θ X V K d e) (fin : ¬ InfiniteLeftRank (ref P v n)) :
    False := by
  have a := anchors h wf wr c fin
  have localR := local_data align z (by rw [← eq]; exact c.stage.1)
  rw [← eq] at localR
  have lt : F+bit (K+1) < V := by
    refine lt_of_le_of_ne a.upper ?_
    intro same
    have roof : ref P v n - θ + bit (hmax g) = ref P v n + bit (K+1) := by
      linarith [h.FV]
    have one : ExactOmega V := same ▸ a.exactA
    have bad := reuse walk distance localR one c.stage.2.1 h.R_grid (by rw [roof]; exact a.below)
    rw [roof] at bad
    exact a.finite bad
  obtain ⟨ξ,k,proper,inf,early⟩ := prefix_meeting distance stage meet h c a lt
  have visits := pull prior stage makeCut lower z h eq k ξ proper inf early
  obtain ⟨Z,b,p,q,k',s,i,lag,major,profile,first,tr,prec,time⟩ := boundVisit z h eq fin lt visits
  have lo := localR.widthOK.1
  have hi := localR.widthOK.2.1
  have fixed : Fixed P v X V (ref P v n-θ) Z n l (hmax g) p :=
    ⟨localR.ih,localR.fv,localR.band,localR.cut,z.deep,z.high,z.belowU,z.exactU,
      localR.below,by linarith,by linarith,major,localR.price,profile,lag⟩
  have deep := z.deep
  have col : Column X V (ref P v n-θ) Z (ref P v n-θ) v b n l (hmax g) p l q k' s i := by
    refine ⟨le_rfl,gAdd z.grid (grid_bit _),z.gridV,?_,fixed.baseR,le_rfl,?_,
      c.stage.2.1,first,tr,by omega,by omega⟩
    · linarith [localR.sum]
    · have wd : 0 < width v n := by rw [width_eq]; apply bit_pos
      linarith [localR.sum,z.high]
  exact twice pureMatch steps rigid equalLift shift newTrace z (by rw [eq]) fixed col

/-- CoarseMate.coarse_price has exactly the type of
the Coarse slot: the original row, IH P and the strict coarse inequality. -/
theorem coarse_proved : Coarse := by
  intro C n P v F g row ih coarse
  exact FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.coarse_price row ih coarse

/-- `Distance` discharges the Distance slot: one actual drop
with NextInfinite and DistanceProfile at D = d+J. -/
theorem distance_proved : Distance := by
  intro P x ih inf x2 xP
  obtain ⟨_,_,_,d,J,_,_,_,_,_,_,_,_,_,_,drop,next,profile⟩ :=
    FusibleNumber.TheoremC.HeightBridge.EB.Distance.next_infinite_distance ih inf x2 xP
  exact ⟨d+J,d,J,drop,next,profile⟩

/-- `Floor`'s `Normal.R_grid` (R even on grid H) discharges EvenFloor.
Floor's row depth M ≤ D+2 is read off the width row cases that AlignWidth supplies. -/
theorem even_floor (align : AlignWidth) : EvenFloor := by
  intro C n D l P v F g X V z
  have w := align z.failed z.surv z.start z.deep
  have depth : hmax v + 1 + n ≤ D + 2 := by
    rcases w.2.2.2 with ⟨_,lt,_⟩ | ⟨_,_,eq⟩ | ⟨_,_,eq⟩ <;> omega
  have t := tail_bounds P v g n
  exact (FusibleNumber.TheoremC.HeightBridge.EB.Floor.Normal.mk z.failed t.1 t.2 depth
    z.start z.deep z.occupied z.high z.grid (arms z) z.infiniteV z.gridV z.arm).R_grid

/-! `CoarseMate.Surv` and Integration's `Surv`.

  CoarseMate.Surv v r g n D := Width v r n (hmax g) D ∧
      ((n = 0 ∧ r-(v+1-gapOf v / 2^n) < bit (hmax g)) ∨ ¬ 2^(hmax g-D) ∣ ⌊g / bit (hmax g)⌋₊ + 1)
    Width carry case: (4:ℤ) ∣ ⌊r/u⌋ ∧ ∃ a : ℤ, ⌊r/u⌋ = (2*a+1)*2^(H-D) (integer floor)
  Integration.Surv P v g n D, carry case: 4 ∣ ⌊r/u⌋₊ ∧ ∃ k a : ℕ, ⌊r/u⌋₊ = 2^k*(2*a+1) ∧ bit D = u*2^k
    and good := ¬ ⌊bit D / u⌋₊ ∣ ⌊g/u⌋₊ + 1 (natural floor)

On a window row r ≥ v+1-d > 0, so both floors agree (`Int.floor_toNat`), a ≥ 0, k = H-D and
⌊bit D/u⌋₊ = 2^(H-D). Width also carries D+2 ≤ H, M ≤ D+2, bit D < d and bit D ≤ f, which
Integration's Surv does not: the implication goes one way only. -/

theorem bit_inj {i j : ℕ} (h : bit i = bit j) : i = j := by
  rcases lt_trichotomy i j with lt | eq | lt
  · exact absurd h (bit_lt lt).ne'
  · exact eq
  · exact absurd h (bit_lt lt).ne

theorem bit_scale {k H : ℕ} (hk : k ≤ H) : bit k = bit H * 2^(H-k) := by
  have e : (2:ℚ)^k * 2^(H-k) = 2^H := by rw [← pow_add, Nat.add_sub_cancel' hk]
  unfold bit
  rw [← e]
  field_simp

theorem floor_cast {x : ℚ} (hx : 0 ≤ x) : ((⌊x⌋₊ : ℕ) : ℤ) = ⌊x⌋ := by
  rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)]

theorem ref_window (row : InputN C P v F g n) :
    v+1-width v n ≤ ref P v n ∧ ref P v n < v+1 :=
  (PredecessorRollback.window_iff row.iv.1 P n).mp row.iv

theorem ref_pos (row : InputN C P v F g n) : 0 < ref P v n := by
  have small : width v n ≤ 1 := by
    have a : width v n ≤ gapOf v := div_le_self (gapOf_pos v).le (one_le_pow₀ (by norm_num))
    have b : gapOf v ≤ 1 := by
      unfold gapOf; exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    linarith
  linarith [(ref_window row).1, row.band]

/-- The Surv bridge: the Surv at the attaining reference implies Integration's Surv. -/
theorem surv_of_coarse (row : InputN C P v F g n)
    (s : CoarseMate.Surv v (ref P v n) g n D) : Surv P v g n D := by
  dsimp only [CoarseMate.Surv, CoarseMate.Width] at s
  obtain ⟨⟨cap, ud, dh, -, cases⟩, res⟩ := s
  have rpos := ref_pos row
  have floorD : ⌊bit D / bit (hmax g)⌋₊ = 2^(hmax g-D) := by
    rw [bit_scale (show D ≤ hmax g by omega), mul_div_cancel_left₀ _ (bit_pos _).ne']
    exact_mod_cast Nat.floor_natCast (2^(hmax g-D))
  dsimp only [Surv]
  refine ⟨cap, ud, ?_⟩
  rcases cases with ⟨lt, room, four, ⟨a, odd⟩, -, -⟩ | ⟨lt, flt, n1, bD⟩ | ⟨n0, flt, bD⟩
  · have hb := floor_cast (div_nonneg rpos.le (bit_pos (hmax g)).le)
    have a0 : 0 ≤ a := by
      by_contra h
      push Not at h
      have : (2*a+1)*2^(hmax g-D) < 0 := mul_neg_of_neg_of_pos (by omega) (by positivity)
      have := Int.natCast_nonneg ⌊ref P v n / bit (hmax g)⌋₊
      linarith
    refine .inl ⟨lt, room, ?_, ⟨hmax g-D, a.toNat, ?_, bit_scale (by omega)⟩, ?_⟩
    · have : ((4:ℕ):ℤ) ∣ ((⌊ref P v n / bit (hmax g)⌋₊ : ℕ) : ℤ) := by
        rw [hb]; exact_mod_cast four
      exact Int.natCast_dvd_natCast.mp this
    · have : ((⌊ref P v n / bit (hmax g)⌋₊ : ℕ) : ℤ) =
          ((2^(hmax g-D)*(2*a.toNat+1) : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg a0, hb, odd]; ring
      exact_mod_cast this
    · rw [floorD]
      rcases res with ⟨-, edge⟩ | good
      · exact absurd edge (not_lt.mpr room)
      · exact good
  · refine .inr (.inl ⟨lt, flt, n1, bD, ?_⟩)
    rw [floorD]
    rcases res with ⟨n0, -⟩ | good
    · omega
    · exact good
  · exact .inr (.inr ⟨n0, flt, bD⟩)

/-- `CoarseMate.minimal_width` discharges SelectWidth through `surv_of_coarse`;
`Missing` is the same definition verbatim, and the Filtered input is not needed. -/
theorem selectWidth_proved : SelectWidth := by
  intro C n P v F g m _
  obtain ⟨D, s, miss, -⟩ := FusibleNumber.TheoremC.HeightBridge.EB.CoarseMate.minimal_width m
  exact ⟨D, surv_of_coarse m.failed.row s, miss⟩

theorem least_odd (a : ℤ) (D : ℕ) : LeastGrid (((2*a+1 : ℤ) : ℚ) / 2^D) D := by
  refine ⟨⟨2*a+1, rfl⟩, fun j hj ⟨U, hU⟩ => ?_⟩
  rw [div_eq_div_iff (by positivity) (by positivity)] at hU
  have h2 : (2*a+1)*2^j = U*2^(D-j)*2^j := by
    have e : (2:ℤ)^(D-j) * 2^j = 2^D := by rw [← pow_add, Nat.sub_add_cancel hj.le]
    rw [mul_assoc, e]; exact_mod_cast hU
  have h3 := mul_right_cancel₀ (pow_ne_zero j (two_ne_zero : (2:ℤ) ≠ 0)) h2
  obtain ⟨t, ht⟩ : ∃ t, D - j = t + 1 := ⟨D-j-1, by omega⟩
  rw [ht, pow_succ] at h3
  have : (2:ℤ) ∣ 2*a+1 := ⟨U*2^t, by rw [h3]; ring⟩
  omega

theorem grid_gap {x : ℚ} {M : ℕ} (gx : EnxLimit.Grid x M) (pos : 0 < x) (lt : x < bit M) :
    False := by
  obtain ⟨U, hU⟩ := gx
  rw [hU] at pos lt
  unfold bit at lt
  have h0 : (0:ℚ) < U := (div_pos_iff_of_pos_right (by positivity)).mp pos
  have h1 : (U:ℚ) < 1 := (div_lt_div_iff_of_pos_right (by positivity)).mp lt
  have : (0:ℤ) < U := by exact_mod_cast h0
  have : U < (1:ℤ) := by exact_mod_cast h1
  omega

/-- AlignWidth (at the u-rounded local reference) from Integration's own Surv and the
window bounds of the attaining row. The rounded reference is c + u⌊f/u⌋ with c = v+1-d on grid
M ≤ H, hence equals u⌊r/u⌋; in carry its least grid is D by the odd factor, and D > M by
spacing (c and the rounded reference would both lie on grid M, 0 < f' < bit M). -/
theorem align_proved : AlignWidth := by
  intro C n D l P v F g fl s _ _
  have row := fl.row
  obtain ⟨lo, hi⟩ := ref_window row
  have rpos := ref_pos row
  have upos : 0 < bit (hmax g) := bit_pos (hmax g)
  have wd : width v n = bit (hmax v+1+n) := width_eq v n
  dsimp only [Surv] at s
  obtain ⟨cap, ud, cases⟩ := s
  have MH : hmax v+1+n ≤ hmax g :=
    le_of_not_gt fun bad => (bit_lt bad).not_ge (wd ▸ ud)
  have cgrid : EnxLimit.Grid (v+1-width v n) (hmax v+1+n) := by
    rw [wd]
    exact gSub (gAdd (Splits.gridF row.iv.1 (by omega)) (gOne _)) (grid_bit _)
  obtain ⟨Cc, hc⟩ := gUp cgrid MH
  have tb := tail_bounds P v g n
  have off : offset P v n = ref P v n - (v+1-width v n) := rfl
  have rr : ref P v n - tail P v g n =
      (v+1-width v n) + bit (hmax g) * ⌊offset P v n / bit (hmax g)⌋ := by
    unfold tail; rw [off]; ring
  have cu : (v+1-width v n) / bit (hmax g) = Cc := by
    rw [hc]; unfold bit; field_simp
  have fu : offset P v n / bit (hmax g) = ref P v n / bit (hmax g) - Cc := by
    rw [off, sub_div, cu]
  have rb : ref P v n - tail P v g n = bit (hmax g) * ⌊ref P v n / bit (hmax g)⌋ := by
    rw [rr, fu, Int.floor_sub_intCast]
    push_cast
    have : bit (hmax g) * (Cc:ℚ) = v+1-width v n := by
      rw [← cu]; field_simp [upos.ne']
    linarith
  have fgrid : EnxLimit.Grid (ref P v n - tail P v g n - (v+1-width v n)) (hmax g) :=
    ⟨⌊offset P v n / bit (hmax g)⌋, by rw [rr]; unfold bit; ring⟩
  have fnn : 0 ≤ offset P v n / bit (hmax g) := div_nonneg (by rw [off]; linarith) upos.le
  have f0 : 0 ≤ ref P v n - tail P v g n - (v+1-width v n) := by
    rw [rr, add_sub_cancel_left]
    exact mul_nonneg upos.le (by exact_mod_cast Int.floor_nonneg.mpr fnn)
  have fd : ref P v n - tail P v g n - (v+1-width v n) < width v n := by
    linarith [tb.1]
  dsimp only [LocalWidth]
  refine ⟨f0, fd, fgrid, ?_⟩
  have zero_of_flt : offset P v n < bit (hmax g) →
      ref P v n - tail P v g n - (v+1-width v n) = 0 := by
    intro flt
    rw [rr, add_sub_cancel_left]
    have : ⌊offset P v n / bit (hmax g)⌋ = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨by simpa using fnn, ?_⟩
      rw [div_lt_iff₀ upos]; push_cast; linarith
    rw [this]; simp
  rcases cases with ⟨lt, room, four, ⟨k, a, hb, bD⟩, -⟩ | ⟨lt, flt, n1, bD, -⟩ | ⟨n0, flt, bD⟩
  · have hb' := floor_cast (div_nonneg rpos.le upos.le)
    have rk : ref P v n - tail P v g n = (((2*(a:ℤ)+1 : ℤ) : ℚ) / 2^D) := by
      rw [rb, ← hb', hb]
      push_cast
      calc _ = (bit (hmax g) * 2^k) * (2*(a:ℚ)+1) := by ring
        _ = _ := by rw [← bD]; unfold bit; ring
    have least : LeastGrid (ref P v n - tail P v g n) D := by rw [rk]; exact least_odd a D
    refine .inl ⟨by linarith [tb.2], ?_, least, ?_⟩
    · by_contra hDM
      push Not at hDM
      have gM := gSub (gUp least.1 hDM) cgrid
      exact grid_gap gM (by linarith [tb.2]) (by rw [← wd]; exact fd)
    · rw [rb, mul_div_cancel_left₀ _ upos.ne', ← hb', Int.cast_natCast, Nat.floor_natCast]
      exact four
  · refine .inr (.inl ⟨zero_of_flt flt, n1, bit_inj ?_⟩)
    rw [bit_succ, bD, wd]; ring
  · refine .inr (.inr ⟨zero_of_flt flt, n0, bit_inj ?_⟩)
    subst n0
    rw [show D+2 = (D+1)+1 by omega, bit_succ, bit_succ, bD]
    unfold gapOf bit; ring

-- Outer composition. All hypotheses are explicit, in the same order.
theorem no_minimal
    (hFirstRoof : FirstRoof)
    (hTieMove : TieMove) (hLastMove : LastMove) (hUpperPrice : UpperPrice)
    (hCompetingCredit : CompetingCredit) (hHalfRollback : HalfRollback) (hGap : Gap)
    (hWalk : Walk) (hReverse : Reverse) (hHigherVisit : HigherVisit)
    (hRoofWeak : RoofWeak) (hPersistF : PersistF) (hPersistG : PersistG)
    (hWeight : Weight) (hLowZero : LowZero) (hDifferent : Different)
    (hHigh : High) (hLow : Low) (hMiddleR : MiddleR)
    (hPrefixStage : PrefixStage) (hMeet : Meet) (hPriorVisit : PriorVisit) (hMakeCut : MakeCut)
    (hLowerFirst : LowerFirst) (hBoundVisit : BoundVisit) (hPureMatch : PureMatch)
    (hRoofSteps : RoofSteps) (hRigid : Rigid) (hEqualLiftN : EqualLiftN) (hShift : Shift)
    (hNewTrace : NewTrace) :
    ∀ C P v F g n, ¬ MinimalFailure.Minimal C P v F g n := by
  intro C P v F g n m
  obtain ⟨D,s,miss,inf⟩ := initial coarse_proved selectWidth_proved hFirstRoof m
  rcases m.failed.branch with ⟨lim,short⟩ | ⟨sf,eq,ord,cert,out⟩
  · obtain ⟨l,X,V,z⟩ := normalize hLastMove hUpperPrice hCompetingCredit hHalfRollback hGap
      align_proved hRoofWeak hPersistF hPersistG hWeight hLowZero (even_floor align_proved)
      m lim short s miss inf
    rcases (tail_bounds P v g n).1.eq_or_lt with zero | pos
    · exact zero_tail align_proved hWalk hReverse hHigherVisit z zero.symm
    obtain ⟨K,h⟩ := positive_tail align_proved z.toBaseRow pos
    obtain ⟨d,e,wf,wr,c⟩ := PositiveImports.positive h
    by_cases ir : InfiniteLeftRank (ref P v n)
    · exact infinite_case hDifferent hHigh hLow hMiddleR h wf wr c ir
    exact finite_case align_proved hWalk distance_proved hPrefixStage hMeet hPriorVisit
      hMakeCut hLowerFirst hBoundVisit hPureMatch hRoofSteps hRigid
      hEqualLiftN hShift hNewTrace z h rfl wf wr c ir
  · exact no_tie hTieMove m.failed sf eq ord cert out s miss inf

theorem partner
    (hFirstRoof : FirstRoof)
    (hTieMove : TieMove) (hLastMove : LastMove) (hUpperPrice : UpperPrice)
    (hCompetingCredit : CompetingCredit) (hHalfRollback : HalfRollback) (hGap : Gap)
    (hWalk : Walk) (hReverse : Reverse) (hHigherVisit : HigherVisit)
    (hRoofWeak : RoofWeak) (hPersistF : PersistF) (hPersistG : PersistG)
    (hWeight : Weight) (hLowZero : LowZero) (hDifferent : Different)
    (hHigh : High) (hLow : Low) (hMiddleR : MiddleR)
    (hPrefixStage : PrefixStage) (hMeet : Meet) (hPriorVisit : PriorVisit) (hMakeCut : MakeCut)
    (hLowerFirst : LowerFirst) (hBoundVisit : BoundVisit) (hPureMatch : PureMatch)
    (hRoofSteps : RoofSteps) (hRigid : Rigid) (hEqualLiftN : EqualLiftN) (hShift : Shift)
    (hNewTrace : NewTrace) :
    PartnerMembership :=
  MinimalFailure.partner_of_no_minimal (no_minimal
    hFirstRoof hTieMove hLastMove hUpperPrice hCompetingCredit
    hHalfRollback hGap hWalk hReverse hHigherVisit hRoofWeak hPersistF
    hPersistG hWeight hLowZero hDifferent hHigh hLow hMiddleR hPrefixStage
    hMeet hPriorVisit hMakeCut hLowerFirst hBoundVisit hPureMatch hRoofSteps hRigid hEqualLiftN
    hShift hNewTrace)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Integration

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.up_initial
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.initial
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.no_tie
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.no_transition
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.tail_bounds
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.tail_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.minimize
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.width_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.wide
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.scale
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.arms
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.floor_high
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.local_data
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.positive_tail
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.bind_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.gate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.zero_tail
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.strict_parent
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.transfer_rank
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.order_bases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.value_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.up_joint
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.joint_data
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.big_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.tick_lead
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.last_tick
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.infinite_case
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.upper_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.anchors
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.reuse
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.sync
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.prefix_order
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.first_meeting
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.prefix_meeting
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.shorten
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.pull
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.compare_column
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.succ_val
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.twice
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.normalize
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.finite_case
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.coarse_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.distance_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.even_floor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.bit_inj
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.bit_scale
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.floor_cast
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.ref_window
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.ref_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.surv_of_coarse
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.selectWidth_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.least_odd
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.grid_gap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.align_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.no_minimal
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Integration.partner
