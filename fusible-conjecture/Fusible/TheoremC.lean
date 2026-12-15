module
public import Fusible.DepthMon
public import Fusible.CShape

@[expose] public section
namespace FusibleNumber.TheoremC
open GapA2 Cell
noncomputable section
open Classical

structure Split (q a b : ℚ) : Prop where
  left : IsFusible a
  right : IsFusible b
  valid : |a-b| < 1
  value : (a+b+1)/2 = q

theorem Split.swap {q a b : ℚ} (s : Split q a b) : Split q b a :=
  ⟨s.right,s.left, by simpa only [abs_sub_comm b a] using s.valid,
    by simpa only [add_comm b a] using s.value⟩
theorem Split.operand {q a b f : ℚ} (s : Split q a b) (hf : f=a ∨ f=b) : IsFusible f ∧ f<q := by
  rcases hf with rfl | rfl
  · exact ⟨s.left,s.value ▸ fuse_gt_left s.valid⟩
  · exact ⟨s.right,s.value ▸ fuse_gt_right s.valid⟩

def W (q : ℚ) := ∀ a b, Split q a b → max (depth a) (depth b) ≤ depth q
def Below (q : ℚ) := ∀ v, IsFusible v → v<q → Good v ∧ W v

theorem Below.good {q : ℚ} (ih : Below q) : IH q := fun v hv hlt => (ih v hv hlt).1

def width (q : ℚ) := gapOf (base q) / 2^(idx q)
def z (q : ℚ) := base q + 2*gapOf (base q)
def deficit (q : ℚ) := base q + 1 - T q
def Internal (q : ℚ) := deficit q < width q ∧ ∃ i < depth (T q), Bottom (orbit i (T q))
def Endpoint (q : ℚ) := Bottom q ∨ Internal q
def Power (g : ℚ) := ∃ k : ℤ, g = (2 : ℚ)^k
def Grid (q a b : ℚ) := ∃ g, Power g ∧ deficit q ≤ g ∧ g ≤ width q ∧
    ∃ m : ℤ, a = m*g ∨ b = m*g

def SameLead (A D : ℚ) := ∃ g : ℚ, Power g ∧ g ≤ A ∧ A < 2*g ∧ g ≤ D ∧ D < 2*g

def Screen (q a b : ℚ) := Grid q a b ∨
  (width q < gapOf (base q) ∧ 2*width q ≤ gapOf (base b)) ∨
  (base q < 2 ∧ 0 < base q ∧ ¬ IsSucc (base q) ∧ Power (deficit q) ∧ a < 2 ∧
    SameLead (2-a) (2-(z q-width q)))

abbrev frame (q : ℚ) := Anchor.lastFrame (base q) (T q)

/-- `Pw` is the nonterminating binary test in threshold-count form. Scaling both
    deficits by the same dyadic power only translates its threshold index. -/
def FrameTest (closedBottom : Bool) (q f : ℚ) := ∃ i ≤ depth (T q),
  let ρ := orbit i (T q)
  let F := frame q i
  f = ρ ∨ (InW F ρ ∧ f < F+1 ∧
    (¬ IsSucc F ∨ (if closedBottom then F+1-2*gapOf F ≤ f else F+1-2*gapOf F < f)) ∧
    Pw (Edef F f) (Edef F ρ))

abbrev Pass := FrameTest false

def LESB : Prop := ∀ q, IsFusible q → Bottom q → W q

def H1 : Prop := ∀ q, IsFusible q → Below q → 9/4 ≤ q → Internal q →
  ∀ a b, Split q a b → a ≤ b → z q ≤ a → ¬ Grid q a b →
    ∀ f, (f=a ∨ f=b) → 2 ≤ f → ¬ Pass q f → depth f ≤ 1 + depth (T q)

def H2 : Prop := ∀ q, IsFusible q → Below q → 21/8 ≤ q → Endpoint q → (¬ Bottom q → W q) →
  ∀ a b, Split q a b → a ≤ b → z q ≤ a → ¬ Screen q a b →
    ∀ f, (f=a ∨ f=b) → ¬ Pass q f → weight (T q) ≤ weight f →
      (weight f : ℤ) - weight (T q) + 1 ≤ 1 + (depth (T q) : ℤ) - depth f

/-- Membership is established before any trajectory at the current parent is compared. -/
theorem reference {q : ℚ} (hq : IsFusible q) (ih : Below q) (h : 2 ≤ q) :
    IsFusible (T q) ∧ T q < q ∧ depth q = depth (T q) + 1 := by
  have h1 : 1 ≤ q := by linarith
  have hr : IsFusible (T q) := membership hq (strip_spec h1) ih.good
  have lt := T_lt h1
  exact ⟨hr,lt,depth_step h (smaller_orbit ih.good _ hr lt).1⟩

/-- Ordinary MON at the closed bottom, not the open-window corollary `monP`.
Used by the height exclusions of Steps 3 and 7. -/
theorem closedMon {q : ℚ} (ih : Below q) : ∀ F, IsFusible F → MonP.MainAt q F :=
  MonP.main ih.good

theorem frameBounds {q f : ℚ} (hq : IsFusible q) (ih : Below q) (h : 2 ≤ q)
    (hf : IsFusible f) (fl : f < q) {closed : Bool} (pass : FrameTest closed q f) : hmax f ≤ hmax (T q) ∧ depth f ≤ depth (T q) := by
  obtain ⟨hr,lt,_⟩ := reference hq ih h
  obtain ⟨i,hi,cert⟩ := pass
  obtain ⟨hρ,ρlt,ρd,ρh⟩ := orbit_bounds ih.good i hr lt hi
  have hF : IsFusible (frame q i) := by
    cases i with
    | zero => exact (base_spec (by linarith : 1 ≤ q)).1
    | succ j =>
      obtain ⟨_,_,ds,_⟩ := orbit_bounds ih.good j hr lt (by omega)
      have h2 : 2 ≤ orbit j (T q) := by
        by_contra! term
        rw [depth_low term] at ds; omega
      exact (base_spec (by linarith : 1 ≤ orbit j (T q))).1
  rcases cert with eq | ⟨hw,ft,adm,pw⟩
  · rw [eq]; exact ⟨Nat.le.intro ρh,Nat.le.intro ρd⟩
  · have ad : ¬ IsSucc (frame q i) ∨ frame q i+1-2*gapOf (frame q i) ≤ f := by
      rcases adm with ns|lo
      · exact Or.inl ns
      · apply Or.inr
        cases closed with
        | true => exact lo
        | false => exact le_of_lt lo
    have hh := closedMon ih _ hF f _ hf hρ hw ft ad fl ρlt pw
    have hd := DepthMon.main ih.good _ hF f _ hf hρ hw ft ad fl ρlt pw
    exact ⟨hh.trans (Nat.le.intro ρh),hd.trans (Nat.le.intro ρd)⟩

private theorem ladder_mono : StrictMono (Splits.sj 1) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [RunWords.sj_succ R2.one_fus]
  linarith [gapOf_pos (Splits.sj 1 i)]

/-- The image of a strip over the i+1-th run point has base the i-th point.
Thus depth is the same over its entire band, including the strip bottoms. -/
private theorem ladder_depth (i : ℕ) {v : ℚ} (hv : 2 ≤ v) (hb : base v = Splits.sj 1 i) :
    Reaches v ∧ depth v = i+1 := by
  induction i generalizing v with
  | zero =>
    have hw : InW (base v) (T v) := (descent_value (strip_spec (by linarith : 1 ≤ v))).2.2.2.1
    have ht := hw.2
    rw [hb,RunWords.sj_zero] at ht
    have ht' : T v < 2 := by linarith
    exact ⟨⟨1,ht'⟩, by rw [depth_step hv ⟨0,ht'⟩,depth_low ht']⟩
  | succ i rec =>
    let G := Splits.sj 1 i
    have hg := (Splits.sj_fus R2.one_fus i).1
    have he : base v = G + gapOf G := hb.trans (RunWords.sj_succ R2.one_fus i)
    have hh : gapOf G = 2 * gapOf (base v) := by
      change 1 / 2^(hmax G+1) = 2*(1 / 2^(hmax (base v)+1))
      rw [he, show hmax (G + gapOf G) = hmax G + 1 from hmax_succ hg, pow_succ (2:ℚ) (hmax G+1)]
      field_simp
    have hw : InW (base v) (T v) := (descent_value (strip_spec (by linarith : 1 ≤ v))).2.2.2.1
    have b := MonP.base_of_succ hg he hh (MonP.InW.wc hw)
    have g1 : 1 ≤ G := by simpa [G,RunWords.sj_zero] using ladder_mono.monotone (Nat.zero_le i)
    have t2 : 2 ≤ T v := by linarith [b.2.1]
    have b' := base_spec (by linarith : 1 ≤ T v)
    have eq : base (T v) = G := le_antisymm (b.2.2 _ b'.1 b'.2.1) (b'.2.2 _ b.1 b.2.1)
    obtain ⟨ht,hd⟩ := rec t2 eq
    have hnext := depth_step hv ht
    obtain ⟨k,hk⟩ := ht
    exact ⟨⟨k+1,hk⟩, by omega⟩

private theorem ladder_index {v : ℚ} (hv : 2 ≤ v) (h : v < 9/4) : ∃ i, base v = Splits.sj 1 i := by
  have b := base_spec (by linarith : 1 ≤ v)
  obtain ⟨i,he,_⟩ := run_char R2.one_fus b.1 (b.2.2 _ R2.one_fus (by linarith))
    (by rw [R2.hmax_one_eq]; norm_num; linarith [b.2.1])
  exact ⟨i,he⟩

theorem lowDepth {q : ℚ} (h : q < 9/4) : W q := by
  intro a b s
  have point : ∀ f, (f=a ∨ f=b) → depth f ≤ depth q := by
    intro f hf
    have lt := (s.operand hf).2
    by_cases term : f<2
    · simp [depth_low term]
    have f2 := le_of_not_gt term
    have q2 : 2 ≤ q := by linarith
    obtain ⟨i,hi⟩ := ladder_index f2 (lt.trans h)
    obtain ⟨j,hj⟩ := ladder_index q2 h
    have bf := base_spec (by linarith : 1 ≤ f)
    have bq := base_spec (by linarith : 1 ≤ q)
    have ble := bq.2.2 _ bf.1 (show base f ≤ q-1 by linarith [bf.2.1])
    rw [hi,hj] at ble
    rw [(ladder_depth i f2 hi).2,(ladder_depth j q2 hj).2]
    exact Nat.succ_le_succ (ladder_mono.le_iff_le.mp ble)
  exact max_le (point _ (Or.inl rfl)) (point _ (Or.inr rfl))

/-- Both the aligned and the reflected operand reach a closed-bottom frame. -/

theorem gridCertificate {q a b f : ℚ} (hq : IsFusible q) (ih : IH q) (h : 9/4 ≤ q)
    (s : Split q a b) (ab : a ≤ b) (high : z q ≤ a) (grid : Grid q a b)
    (hf : f=a ∨ f=b) : FrameTest true q f := by
  let x := base q
  let r := T q
  let n := idx q+1
  let K := hmax x+n
  have bs := base_spec (by linarith : 1 ≤ q)
  have iv := strip_spec (by linarith : 1 ≤ q)
  have hr : IsFusible r := membership hq iv ih
  have ru : r<q := T_lt (by linarith)
  have wr : InW x r := (descent_value iv).2.2.2.1
  have sum : a+b = Splits.sj x n+r := Splits.split_of_eq iv hr s.value
  have x1 : 1 ≤ x := bs.2.2 _ R2.one_fus (by linarith)
  have widthEq : width q = 1/2^K := by
    dsimp [width,gapOf,K,x,n]; rw [div_div,← pow_add]; ring_nf
  obtain ⟨g,⟨e,eg⟩,dg,gw,m,aligned⟩ := grid
  rw [widthEq] at gw
  have Kp : 1 ≤ K := by dsimp [K,n]; omega
  have ghalf := gw.trans (Splits.inv_pow_le_half Kp)
  have en : e ≤ 0 := by
    by_contra! epos
    have p := one_le_zpow₀ (by norm_num : (1:ℚ) ≤ 2) epos.le
    linarith
  let k := (-e).toNat
  have ek : e = -(k:ℤ) := by dsimp [k]; omega
  have ge : g=1/2^k := by rw [eg,ek,zpow_neg,zpow_natCast,one_div]
  have Kk : K ≤ k := by
    by_contra! lt
    have pp : (2:ℚ)^k < 2^K := pow_lt_pow_right₀ (by norm_num) lt
    have := one_div_lt_one_div_of_lt (by positivity) pp
    linarith
  have cg : EnxLimit.Grid (Splits.sj x n) k := Splits.gridF (Splits.sj_fus bs.1 n).1 (by
    rw [(Splits.sj_fus bs.1 n).2]; exact Kk)
  have ca : Splits.sj x n < a := by
    rw [Splits.sj_c]; change x+2*gapOf x ≤ a at high
    linarith [show (0:ℚ)<1/2^(hmax x+n) by positivity]
  have fg : EnxLimit.Grid f k ∨ EnxLimit.Grid (r-f) k := by
    have ag : EnxLimit.Grid a k ∨ EnxLimit.Grid b k := by
      rw [ge,mul_one_div] at aligned
      exact aligned.imp (fun h => ⟨m,h⟩) (fun h => ⟨m,h⟩)
    rcases ag with ga|gb <;> rcases hf with rfl|rfl
    · exact Or.inl ga
    · right; rw [show r-f = a-Splits.sj x n by linarith]; exact EnxLimit.gSub ga cg
    · right; rw [show r-f = b-Splits.sj x n by linarith]; exact EnxLimit.gSub gb cg
    · exact Or.inl gb
  have top : f<x+1 := by rcases hf with rfl|rfl <;> linarith [wr.2]
  have dg' : x+1-r ≤ 1/2^k := ge ▸ dg
  exact GridProof.certificate ih bs.1 x1 hr ru wr top (show hmax x ≤ k by dsimp [K,n] at Kk; omega) dg' fg

/-- Step 5: the word certificate at the limit anchor `x-H`. -/
theorem limitRunFrame {q a b : ℚ} (hq : IsFusible q) (ih : Below q) (h : 9/4 ≤ q)
    (s : Split q a b) (j : ℕ) (ha : a = Splits.sj (base q) j)
    (ns : ¬ IsSucc (base q))
    (low : b < base q+1-1/2^(hmax (base q)+(idx q+1))) : Pass q b := by
  let x := base q
  let n := idx q+1
  let k := hmax x+n
  let r := T q
  let Y := x-1/2^k
  have bs := base_spec (by linarith : 1 ≤ q)
  have iv := strip_spec (by linarith : 1 ≤ q)
  obtain ⟨hr,ru,_⟩ := reference hq ih (by linarith)
  have wr : InW x r := (descent_value iv).2.2.2.1
  have setg : Splits.Setting x n r := (Splits.setting_of_iniv iv hr).1
  have sum : a+b = Splits.sj x n+r := Splits.split_of_eq iv hr s.value
  have eqb := Splits.b_eq ha sum
  rw [← Splits.pw_add,← Splits.pw_add] at eqb
  have hn : 1 ≤ n := Nat.succ_pos _
  have half : IsFusible (1/2:ℚ) := by convert (one_sub (n := 1)) using 1; norm_num
  have one25 : IsFusible (5/4:ℚ) := by convert IsFusible.fuse 1 (1/2) R2.one_fus half (by norm_num) using 1; norm_num
  have xlo : 5/4 ≤ x := bs.2.2 _ one25 (by linarith)
  have gx := Splits.gridF bs.1 (show hmax x ≤ k by dsimp [k]; omega)
  have tick := EnxLimit.gStep (EnxLimit.gOne k) gx (show 1<x by linarith)
  have Y1 : 1 ≤ Y := by dsimp only [Y]; linarith
  have yf : IsFusible Y := EnxLimit.limit_sub_grid bs.1 (by linarith) ns gx
  obtain ⟨i,t,A,c,hi,hA,cs⟩ := Anchor.reach bs.1 ns (Splits.gridF bs.1 (show hmax x ≤ k by dsimp [k];omega))
    yf (show 0<Y by linarith) setg.hrlo wr
  obtain ⟨_,id,rt,fy⟩ := Anchor.prefixInfo c ih.good bs.1 hr ru Y1
  have win := (c.exact ih.good bs.1 hr wr ru).2.2.1
  change InW Y t at win
  have bt : b < Y+1 := by dsimp only [Y,k,n,x]; linarith
  have pos : 0 < Y+1-b := by linarith
  have eq : Y+1-b+(2:ℚ)^(-((hmax x+j:ℕ):ℤ)) = x+1-r := by
    rw [zpow_neg,zpow_natCast,← one_div]; dsimp only [Y,k]; rw [eqb]; ring
  have pw := Anchor.word cs hi hA pos eq
  refine ⟨i,id,Or.inr ?_⟩
  change Anchor.lastFrame x r i = Y at fy
  change orbit i r = t at rt
  rw [show frame q i = Y from fy,show orbit i (T q) = t from rt]
  refine ⟨win,bt,?_,pw⟩
  by_cases nc : RunWords.CondC x n
  · obtain ⟨hg,hh⟩ := nc
    let G := x-2/2^k
    change hmax G+1=k at hh
    have eG : gapOf G=1/2^k := by rw [gapOf,hh]
    have eY : Y=G+gapOf G := by rw [eG]; dsimp [Y,G]; ring
    have hY : hmax Y=k := by rw [eY]; exact (hmax_succ hg).trans hh
    have gY := Splits.two_gap Y; rw [hY] at gY
    right; change Y+1-2*gapOf Y<b
    have lo := setg.hrlo
    have pp : (0:ℚ)<1/2^(hmax x+j) := by positivity
    dsimp only [Y,k] at *; linarith
  · exact Or.inl (Anchor.anchorLimit bs.1 (by linarith) ns hn nc).2

theorem internalRunDepth {q a b f : ℚ} (hq : IsFusible q) (ih : Below q)
    (h : 9/4 ≤ q) (_hit : Internal q) (s : Split q a b) (ab : a ≤ b) (hf : f=a ∨ f=b)
    (hn : 2 ≤ f) (run : a < z q) : depth f ≤ depth q := by
  let x := base q
  let n := idx q+1
  let r := T q
  have iv := strip_spec (show 1≤q by linarith)
  obtain ⟨hr,rl,ds⟩ := reference hq ih (by linarith)
  obtain ⟨hs,eq⟩ := Splits.setting_of_iniv iv hr
  change Splits.Setting x n r at hs
  change uOf x n r=q at eq
  have ih' : IH (uOf x n r) := eq ▸ ih.good
  have sum : a+b=Splits.sj x n+r := Splits.split_of_eq iv hr s.value
  obtain no|⟨j,jp,ha⟩ := Splits.split_cases hs s.left s.valid sum
  · exact False.elim ((not_le_of_gt run) no)
  have sum' := sum; rw [ha] at sum'
  have ax := Splits.split_a_gt hs s.valid sum
  have bs := base_spec (show 1≤q by linarith)
  have x1 : 1≤x := bs.2.2 _ R2.one_fus (by linarith)
  have wr : InW x r := (descent_value iv).2.2.2.1
  rcases hf with rfl|rfl
  · have al := (s.operand (Or.inl rfl)).2
    have cert : FrameTest true q x := GridProof.certificate ih.good hs.hx x1 hr rl wr (by linarith)
      (show hmax x ≤ hmax x+n by omega) (by linarith [hs.hrlo]) (Or.inl (Splits.gridF hs.hx (by omega)))
    have bd := (frameBounds hq ih (by linarith) hs.hx (by linarith) cert).2
    rw [ha,RunDepth.run ih.good hs.hx j (ha ▸ al)]; omega
  · have bl := (s.operand (Or.inr rfl)).2
    have swap : (∃ p, IsFusible p ∧ |p-T f|<1 ∧ r=(p+T f+1)/2) → depth f≤depth q := by
      rintro ⟨p,hp,v,e⟩
      have f1 : 1≤f := by linarith
      have tf := (ih.good f s.right bl _ _ _ (strip_spec f1)).1
      change IsFusible (T f) at tf
      have sp : Split r p (T f) := ⟨hp,tf,v,e.symm⟩
      have d := depth_step hn (smaller_orbit ih.good _ tf ((T_lt f1).trans bl)).1
      have := (ih r hr rl).2 p _ sp; change depth q=depth r+1 at ds; omega
    rcases lt_trichotomy j n with early|can|late
    · rcases eq_or_ne j 1 with e|e
      · subst j; exact swap (RunDepth.firstSwap hs ih' (by omega) s.right (by linarith))
      · have bd := RunDepth.early hs ih.good (by omega) early s.right bl rl sum' hn
        change depth q=depth r+1 at ds; omega
    · rw [can] at sum'; have e : f=r := by linarith
      rw [e]; change depth q=depth r+1 at ds; omega
    · by_cases inside : x+1-1/2^(hmax x+n)≤f
      · have bd := RunDepth.runJ hs ih' late s.right sum' inside
        change depth q=depth r+1 at ds; omega
      · by_cases succ : IsSucc x
        · exact swap (RunDepth.lateSwap hs succ ih' late s.right sum' (lt_of_not_ge inside))
        · have pass := limitRunFrame hq ih h s j ha succ (lt_of_not_ge inside)
          have bd := (frameBounds hq ih (by linarith) s.right bl pass).2; omega

private def Lower (q a b : ℚ) := ∃ w A B, Split w A B ∧ w < q ∧ depth w = depth q ∧
  max (depth a) (depth b) ≤ max (depth A) (depth B)

private theorem cleanRef {q : ℚ} (q2 : 2≤q) (strict : ¬Endpoint q) : Clean (T q) := by
  have iv := strip_spec (show 1≤q by linarith)
  have no : ¬Bottom q := fun b => strict (Or.inl b)
  have inside : edge (base q) (base q+gapOf (base q)) (idx q)<q :=
    lt_of_le_of_ne iv.2.2.2.2.1 (fun e => no ⟨_,_,_,iv,e.symm⟩)
  have d : deficit q < width q := by
    unfold deficit width T partner edge at *; rw [add_sub_cancel_left] at *; rw [sub_mul,one_div_mul_eq_div]; linarith
  exact fun i hi b => strict (Or.inr ⟨d,i,hi,b⟩)

open StrictProof in
private theorem lowerFiner {q a b : ℚ} (hq : IsFusible q) (ih : IH q) (q2 : 2≤q)
    (strict : ¬Endpoint q) (s : Split q a b) (hm : hmax b ≤ hmax a) : Lower q a b := by
  let k := hmax a
  let x := base q
  let y := x+gapOf x
  have iv := strip_spec (show 1≤q by linarith)
  have hr : IsFusible (T q) := membership hq iv ih
  have rl := T_lt (show 1≤q by linarith)
  have hd := depth_step q2 (smaller_orbit ih _ hr rl).1
  have cr := cleanRef q2 strict
  have nb : ¬Bottom q := fun hit => strict (Or.inl hit)
  have ca := operandsClean ih hq q2 nb cr s.left s.right s.valid s.value.symm
  have gf := Splits.gridF s.left le_rfl
  have gq : EnxLimit.Grid q (k+1) := s.value ▸ EnxLimit.gFuse gf (Splits.gridF s.right hm)
  obtain ⟨fine,w₂,gr,te⟩ := stripTick q2 nb gq
  simp only [Nat.add_sub_cancel] at gr te
  have hx := iv.1
  have hy : IsFusible y := iv.2.1
  have ky : hmax y=hmax x+1 := hmax_succ hx
  have yk : hmax y<k := by change hmax x+1+idx q+1<k+1 at fine; omega
  obtain ⟨setg,_⟩ := Splits.setting_of_iniv iv hr
  have sum := Splits.split_of_eq iv hr s.value
  have xa := Splits.split_a_gt setg s.valid sum
  have xb := Splits.split_a_gt setg s.swap.valid (Splits.split_of_eq iv hr s.swap.value)
  have ya : y≤a := le_of_not_gt (fun lt => (succ_eq hx).2 _ s.left ⟨xa,lt⟩)
  have yb : y≤b := le_of_not_gt (fun lt => (succ_eq hx).2 _ s.right ⟨xb,lt⟩)
  have ya' : y<a := lt_of_le_of_ne ya (fun eq => (ne_of_lt yk) (show hmax y=k from congrArg hmax eq))
  have newlo := EnxLimit.gStep (Splits.gridF hy yk.le) gf ya'
  change y+tick k≤a at newlo
  have top : q<y+1 := by
    have hi := iv.2.2.2.2.2; change q<y+1-(y-x)/2^(idx q+1) at hi
    have gp : 0<y-x := by dsimp [y]; linarith [gapOf_pos x]
    linarith [div_pos gp (show (0:ℚ)<2^(idx q+1) by positivity)]
  have aF : IsFusible (a-tick k) := (fusH_hmax s.left).sub (by omega : 0<k)
  have valid : |a-tick k-b|<1 := by rw [abs_lt]; constructor <;> linarith [s.value,pos k]
  have wv : (a-tick k+b+1)/2=q-tick (k+1) := by rw [half]; linarith [s.value]
  obtain ⟨tr,dd⟩ := stable ih _ rfl hr rl cr _ gr
  have wd := depth_step w₂ (te ▸ tr); rw [te] at wd
  have da := (stable ih _ rfl s.left (s.operand (Or.inl rfl)).2 ca _ gf).2
  refine ⟨_,_,_,⟨aF,s.right,valid,wv⟩,sub_lt_self _ (pos _),by omega,?_⟩
  change depth (a-tick k)=depth a at da; rw [da]

/-- Step 4 analytic input, with smaller Good ONLY. Limit lowering can directly
provide `Lower`. On the double-successor row the available displacement is
2^-h(child); the left edge is included. K=t+k is the cell grid exponent. -/
private theorem strictLoweringData {q a b : ℚ} (hq : IsFusible q) (ih : IH q) (h : 9/4 ≤ q)
    (strict : ¬ Endpoint q) (s : Split q a b) (_bad : depth q < max (depth a) (depth b)) :
    Lower q a b ∨ ∃ r₀ : ℚ, ∃ K : ℕ, r₀ < T q ∧ T q < r₀ + 1/2^K ∧
      EnxLimit.Grid r₀ K ∧ EnxLimit.Grid (a+b-T q) K ∧
      ((r₀ + 1/2^(hmax a) ≤ T q ∨ r₀ + 1/2^(hmax b) ≤ T q) → Lower q a b) := by
  left
  rcases le_total (hmax b) (hmax a) with ba|ab
  · exact lowerFiner hq ih (by linarith) strict s ba
  · obtain ⟨w,B,A,sw,lt,ds,keep⟩ := lowerFiner hq ih (by linarith) strict s.swap ab
    exact ⟨w,A,B,sw.swap,lt,ds,by simpa only [max_comm (depth a) (depth b),max_comm (depth A) (depth B)] using keep⟩

theorem strictPerturbation {q : ℚ} (hq : IsFusible q) (ih : Below q) (h : 9/4 ≤ q)
    (strict : ¬ Endpoint q) : W q := by
  intro a b s
  by_contra! bad
  have lower : Lower q a b := by
    rcases strictLoweringData hq ih.good h strict s bad with done | ⟨r₀,K,lo,hi,g0,gc,move⟩
    · exact done
    let M := max (max (hmax a) (hmax b)) K
    have ha : hmax a ≤ M := (le_max_left ..).trans (le_max_left ..)
    have hb : hmax b ≤ M := (le_max_right ..).trans (le_max_left ..)
    have hk : K ≤ M := le_max_right ..
    have gr := EnxLimit.gSub (EnxLimit.gAdd (Splits.gridF s.left ha) (Splits.gridF s.right hb)) (EnxLimit.gUp gc hk)
    rw [show a+b-(a+b-T q) = T q by ring] at gr
    have tick := EnxLimit.gStep (EnxLimit.gUp g0 hk) gr lo
    apply move
    by_cases ka : M = hmax a
    · exact Or.inl (ka ▸ tick)
    by_cases kb : M = hmax b
    · exact Or.inr (kb ▸ tick)
    have eq : M = K := by unfold M at *; omega
    rw [eq] at tick; linarith
  obtain ⟨w,A,B,sp,lt,eq,keep⟩ := lower
  have fw : IsFusible w := sp.value ▸ IsFusible.fuse A B sp.left sp.right sp.valid
  have := (ih w fw lt).2 A B sp
  omega

theorem weak {q : ℚ} (hq : IsFusible q) (ih : Below q) (lb : Bottom q → W q) (h1 : H1) : W q := by
  by_cases low : q < 9/4
  · exact lowDepth low
  have h := le_of_not_gt low
  by_cases bot : Bottom q
  · exact lb bot
  by_cases hit : Internal q
  · have hd := (reference hq ih (by linarith)).2.2
    have ordered : ∀ a b, Split q a b → a ≤ b → max (depth a) (depth b) ≤ depth q := by
      intro a b s ab
      have point : ∀ f, (f=a ∨ f=b) → depth f ≤ depth q := by
        intro f hf
        by_cases terminal : f < 2
        · simp [depth_low terminal]
        by_cases cov : a < z q ∨ Grid q a b ∨ Pass q f
        · by_cases run : a < z q
          · exact internalRunDepth hq ih h hit s ab hf (le_of_not_gt terminal) run
          obtain ⟨hF,fl⟩ := s.operand hf
          rcases cov.resolve_left run with grid|pass
          · have cert := gridCertificate hq ih.good h s ab (le_of_not_gt run) grid hf
            have := (frameBounds hq ih (by linarith) hF fl cert).2; omega
          · have := (frameBounds hq ih (by linarith) hF fl pass).2; omega
        push Not at cov
        have hb := h1 q hq ih h hit a b s ab cov.1 cov.2.1 f hf (le_of_not_gt terminal) cov.2.2
        omega
      exact max_le (point _ (Or.inl rfl)) (point _ (Or.inr rfl))
    intro a b s
    rcases le_total a b with ab|ba
    · exact ordered a b s ab
    · simpa [max_comm] using ordered b a s.swap ba
  · exact strictPerturbation hq ih h (not_or_intro bot hit)

open Splits (Setting sj) in
private theorem nonHighBounds {q a b : ℚ} (hq : IsFusible q) (ih : Below q) (h : 21/8 ≤ q)
    (s : Split q a b) (nh : a < z q) : hmax a ≤ hmax (T q) ∧ hmax b ≤ hmax (T q) := by
  have iv := strip_spec (by linarith : 1 ≤ q)
  have hr := (reference hq ih (by linarith)).1
  obtain ⟨hs,he⟩ := Splits.setting_of_iniv iv hr
  change uOf (base q) (idx q+1) (T q) = q at he
  change Setting (base q) (idx q+1) (T q) at hs
  have ih' : IH (uOf (base q) (idx q+1) (T q)) := by rw [he]; exact ih.good
  have sum : a+b = sj (base q) (idx q+1) + T q := Splits.split_of_eq iv hr s.value
  by_cases reg : IsSucc (base q) ∨ RunWords.CondC (base q) (idx q+1)
  · exact RunWords.nonHigh_closed hs ih' reg s.left s.right s.valid sum nh
  push Not at reg
  rcases Splits.split_cases hs s.left s.valid sum with high|⟨j,jp,ha⟩
  · exact False.elim ((not_le_of_gt nh) high)
  have sum' := sum; rw [ha] at sum'
  rcases lt_trichotomy j (idx q+1) with early|can|late
  · rw [ha]; exact Splits.classA hs ih' jp early s.right sum'
  · rw [can] at ha sum'; have br : b = T q := by change _ + b = _ + T q at sum'; linarith
    rw [ha,br]; exact ⟨Splits.can_height hs,le_rfl⟩
  · by_cases inside : base q+1-1/2^(hmax (base q)+(idx q+1)) ≤ b
    · rw [ha]; exact RunWords.runJ_closed hs ih' late s.right (ha ▸ s.valid) sum' inside
    by_cases bot : T q = base q+1-1/2^(hmax (base q)+(idx q+1))
    · have pos := (base_spec (by linarith : 1 ≤ q)).2.2 _ R2.one_fus (show (1:ℚ) ≤ q-1 by linarith)
      obtain ⟨hb,hl⟩ := Splits.theoremE hs bot (by linarith) reg.1 late s.right sum'
      rw [ha]; omega
    by_cases rs : IsSucc (T q)
    · exact Splits.succ_r_bound hs ih' rs bot s.left s.right s.valid sum
    have pass := limitRunFrame hq ih (by linarith) s j ha reg.1 (lt_of_not_ge inside)
    have hb := (frameBounds hq ih (by linarith) s.right (s.operand (Or.inr rfl)).2 pass).1
    have lesser := Splits.run_a_side hs (Or.inl rs) late s.right sum'
    rw [ha]; rcases lesser with hl|hl <;> exact ⟨by omega,hb⟩

open StrictProof in
private theorem edgeScreen {q a b : ℚ} (hq : IsFusible q) (ih : Below q) (h : 21/8≤q)
    (s : Split q a b) (ab : a≤b) (small : width q<gapOf (base q)) (large : 2*width q≤gapOf (base b)) :
    max (hmax a) (hmax b) ≤ hmax (T q) := by
  let x := base q
  let r := T q
  let E := hmax x+1
  let k := E+idx q
  let U := hmax (base b)+1
  let V := U+idx b+1
  have iv := strip_spec (show 1≤q by linarith)
  have hx : IsFusible x := iv.1
  obtain ⟨hr,rl,_⟩ := reference hq ih (by linarith)
  have b2 : 2≤b := by linarith [s.value]
  have we : width q=tick k := by dsimp [width,k,E,tick,gapOf,x]; rw [pow_add]; ring
  rw [we] at small large
  have eE : gapOf x=tick E := rfl
  change tick k<tick E at small
  change 2*tick k≤tick U at large
  have ant : StrictAnti tick := by intro i j lt; exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) lt)
  have Ek : E<k := lt_of_not_ge (fun v => (not_lt_of_ge (ant.antitone v)) small)
  have Uk : U<k := by by_contra! h; have := ant.antitone h; linarith [pos k]
  have x1 := (base_spec (show 1≤q by linarith)).2.2 _ R2.one_fus (show (1:ℚ)≤q-1 by linarith)
  have wr : InW x r := (descent_value iv).2.2.2.1
  have rs := (Splits.setting_of_iniv iv hr).1
  let d := x+1-r
  have dp : 0<d := by dsimp [d]; linarith [wr.2]
  have ke : hmax x+(idx q+1)=k := by dsimp [E,k]; omega
  have dh : d≤tick k := by have lo := rs.hrlo; change x+1-tick (hmax x+(idx q+1))≤r at lo; rw [ke] at lo; dsimp [d]; linarith
  have coords : q=x+1+gapOf x-(tick k+d)/2 := by
    have e := (Splits.setting_of_iniv iv hr).2
    change uOf x (idx q+1) r=q at e; unfold uOf at e; rw [ke] at e
    dsimp [d,tick]; linarith
  have edit := fun (J : ℕ) => ScreenProof.editUpper (J:=J) ih.good s.left s.right ab s.valid s.value b2
  by_cases fine : k≤V
  · let J := k-1
    have jk : J+1=k := by dsimp [J]; omega
    have jh := half J; rw [jk] at jh
    have hp := ant.antitone fine
    have Jlt : J<V := by omega
    obtain ⟨wf,wh⟩ := edit J (show U≤J by omega) Jlt
    let w := q-(tick J-tick V)/2
    change IsFusible w at wf
    change max (hmax a) (hmax b)+1≤hmax w at wh
    have lt : w<q := by dsimp [w]; linarith [ant Jlt]
    obtain ⟨tf,th⟩ := ScreenProof.smallerHeight ih.good hx wf lt (show E≤J by omega)
      (by dsimp only [w]; linarith [pos V]) (by dsimp only [w]; linarith)
    let v := r-tick k+tick V
    have ve : 2*w-1-(x+2*gapOf x-tick J)=v := by dsimp only [w,v,d] at *; linarith
    rw [ve] at tf th
    let j := V-hmax x
    have jv : hmax x+j=V := by dsimp only [j,k,E] at *; omega
    let c := Splits.sj x j
    have cf : IsFusible c := (Splits.sj_fus hx j).1
    have ce : c=x+2*gapOf x-tick V := by rw [show c=Splits.sj x j from rfl,Splits.sj_c,jv]; rfl
    have gp := gapOf_pos x
    have g1 : gapOf x≤1/2 := Splits.inv_pow_le_half (Nat.succ_pos _)
    have vv : |c-v|<1 := by rw [abs_lt,ce]; dsimp only [v,d] at *; rw [←eE] at small; constructor <;> linarith [pos V]
    have sp : Split q c v := ⟨cf,tf,vv,by rw [ce]; dsimp only [v,d] at *; linarith⟩
    have hb := (nonHighBounds hq ih h sp (by change c<x+2*gapOf x; linarith [pos V])).2
    change hmax v≤hmax r at hb; change _≤hmax r; omega
  · have vk := lt_of_not_ge fine
    have vpos : 0<V := by dsimp [V]; omega
    let J := V-1
    have jv : J+1=V := by dsimp [J]; omega
    have jh := half J; rw [jv] at jh
    have lt' : U≤J := by dsimp [J,V]; omega
    obtain ⟨wf,wh⟩ := edit J lt' (show J<V by omega)
    let w := q-tick V/2
    have wj : q-(tick J-tick V)/2=w := by dsimp only [w]; linarith
    change IsFusible (q-(tick J-tick V)/2) at wf
    change max (hmax a) (hmax b)+1≤hmax (q-(tick J-tick V)/2) at wh
    rw [wj] at wf wh
    have wl : w<q := by dsimp [w]; linarith [pos V]
    have h2 := ant.antitone (show V+1≤k by omega); rw [half] at h2
    by_cases mid : E≤V
    · obtain ⟨tf,th⟩ := ScreenProof.smallerHeight ih.good hx wf wl mid
        (by dsimp only [w]; linarith) (by dsimp only [w]; linarith [pos k])
      have eq : 2*w-1-(x+2*gapOf x-tick V)=r-tick k := by dsimp only [w,d] at *; linarith
      rw [eq] at tf th
      have cert : FrameTest true q (r-tick k) := GridProof.certificate ih.good hx x1 hr rl wr
        (by linarith [wr.2,pos k]) (show hmax x≤k by dsimp [k,E];omega) dh
        (Or.inr (by rw [sub_sub_cancel]; exact EnxLimit.gPow k k le_rfl))
      have bd := (frameBounds hq ih (by linarith) tf (by linarith [pos k]) cert).1
      change hmax (r-tick k)≤hmax r at bd; change _≤hmax r; omega
    · have ve := lt_of_not_ge mid
      have g := ant.antitone (show V+1≤E by omega); rw [half V] at g
      let L := tick (V+1)-tick E
      have hh := ScreenProof.coarse ih.good hx x1 hr rl wr wf wl (show hmax x≤k by dsimp [k,E];omega) dh
        (L:=L) (EnxLimit.gSub (EnxLimit.gPow _ _ (by omega)) (EnxLimit.gPow _ _ (by omega)))
        (by dsimp only [L]; rw [half V]; linarith) (by change w=x+1-L-(tick k+d)/2; dsimp only [w,L]; rw [half V,←eE]; linarith)
      change hmax w≤hmax r at hh; change _≤hmax r; omega

open StrictProof in
private theorem sameLeadScreen {q a b : ℚ} (hq : IsFusible q) (ih : Below q) (h : 21/8≤q)
    (s : Split q a b) (ab : a≤b) (high : z q≤a) (ng : ¬Grid q a b)
    (ns : ¬IsSucc (base q)) (pow : Power (deficit q)) (a2 : a<2)
    (lead : SameLead (2-a) (2-(z q-width q))) : max (hmax a) (hmax b)≤hmax (T q) := by
  let x := base q
  let n := idx q+1
  let k := hmax x+n
  let c := Splits.sj x n
  let r := T q
  have iv := strip_spec (show 1≤q by linarith)
  have hx : IsFusible x := iv.1
  have x1 : 1≤x := (base_spec (show 1≤q by linarith)).2.2 _ R2.one_fus (by linarith)
  obtain ⟨hr,rl,_⟩ := reference hq ih (by linarith)
  have ⟨cf,hc⟩ := Splits.sj_fus hx n
  change IsFusible c at cf; change hmax c=k at hc
  have we : width q=tick k := by dsimp [width,k,n,tick,gapOf,x]; rw [div_div,←pow_add]; ring_nf
  have ce : c=z q-width q := by rw [we]; exact Splits.sj_c x n
  have wp := pos k
  have sum : a+b=c+r := Splits.split_of_eq iv hr s.value
  have ca : c<a := by rw [we] at ce; linarith
  have c2 : c<2 := ca.trans a2
  have xp : x<c := by change x<Splits.sj x (idx q+1); rw [RunWords.sj_succ hx]; have := Splits.sj_eq x (idx q); have oo := Splits.div_pow_le (A:=(1:ℚ)/2^hmax x) (by positivity) (Nat.zero_le (idx q)); rw [pow_zero,div_one] at oo; linarith [gapOf_pos (Splits.sj x (idx q))]
  have cp : 0<c := by linarith
  have wr : InW x r := (descent_value iv).2.2.2.1
  have top : b<x+1 := by linarith [wr.2]
  have rs := (Splits.setting_of_iniv iv hr).1
  have dh : deficit q≤tick k := by change x+1-r≤tick k; linarith [show x+1-tick k≤r from rs.hrlo]
  obtain ⟨e,de⟩ := pow
  have kp : 1≤k := by dsimp [k,n]; omega
  have en : e≤0 := by by_contra! bad; have := one_le_zpow₀ (by norm_num : (1:ℚ)≤2) bad.le; linarith [show tick k≤1/2 from Splits.inv_pow_le_half kp]
  let D := (-e).toNat
  have eD : e=-(D:ℤ) := by dsimp [D]; omega
  rw [eD,zpow_neg,zpow_natCast,←one_div] at de
  change deficit q=tick D at de
  have kD : k≤D := by by_contra! lt; have := one_div_lt_one_div_of_lt (by positivity : (0:ℚ)<2^D) (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) lt); change tick k<tick D at this; linarith
  have off : ∀ f, (f=a ∨ f=b) → ¬EnxLimit.Grid f D := by
    rintro f hf ⟨m,eq⟩; apply ng
    refine ⟨tick D,⟨e,by rw [eD,zpow_neg,zpow_natCast,tick,one_div]⟩,de.le,by rwa [←de,we],m,?_⟩
    rcases hf with rfl|rfl <;> simp only [tick,mul_one_div] <;> first | exact Or.inl eq | exact Or.inr eq
  have twog : ∀ m, EnxLimit.Grid 2 m := fun m => by convert EnxLimit.gAdd (EnxLimit.gOne m) (EnxLimit.gOne m) using 1; norm_num
  have sub2 {v : ℚ} {m : ℕ} (g : EnxLimit.Grid (2-v) m) : EnxLimit.Grid v m := by convert EnxLimit.gSub (twog m) g using 1; ring
  obtain ⟨A,Na,oa,ra⟩ := UpperDigits.isDy_two_sub s.left (by linarith) a2
  obtain ⟨C,Nc,oc,rc⟩ := UpperDigits.isDy_two_sub cf cp c2
  have gA : EnxLimit.Grid (2-a) A := ⟨Na,by simpa using ra⟩
  have gC : EnxLimit.Grid (2-c) C := ⟨Nc,by simpa using rc⟩
  have DA : D<A := lt_of_not_ge (fun al => off a (Or.inl rfl) (EnxLimit.gUp (sub2 gA) al))
  have hbD : D<hmax b := lt_of_not_ge (fun al => off b (Or.inr rfl) (Splits.gridF s.right al))
  have Ck := ScreenProof.minGrid oc rc (EnxLimit.gSub (twog k) (Splits.gridF cf hc.le))
  have succ : IsSucc c := ⟨Splits.sj x (idx q),(Splits.sj_fus hx _).1,RunWords.sj_succ hx _⟩
  have Cke : C=k := by
    by_contra ne; have ns' := RunLow32.not_succ_of_grid (v:=c) (q:=k-1) (by omega) (EnxLimit.gUp (sub2 gC) (by omega)); exact ns' succ
  have dEq : x+1-r=tick D := de
  have rg : EnxLimit.Grid r D := by
    have gx := Splits.gridF hx (show hmax x≤D by dsimp [k] at kD; omega)
    convert EnxLimit.gSub (EnxLimit.gAdd gx (EnxLimit.gOne D)) (EnxLimit.gPow D D le_rfl) using 1
    change r=x+1-tick D; linarith
  have cg := Splits.gridF cf (hc.le.trans kD)
  have ag : EnxLimit.Grid a (hmax b) := by convert EnxLimit.gSub (EnxLimit.gUp (EnxLimit.gAdd cg rg) hbD.le) (Splits.gridF s.right le_rfl) using 1; linarith
  have Ah := ScreenProof.minGrid oa ra (EnxLimit.gSub (twog _) ag)
  rw [←ce] at lead
  obtain ⟨G,⟨l,el⟩,al,au,cl,cu⟩ := lead
  rw [ra,el] at al au; rw [rc,el] at cl cu
  have La := ScreenProof.lead (by omega : 0<Na) al au
  have Lc := ScreenProof.lead (by omega : 0<Nc) cl cu
  have multC : Nc≠1 := by
    rintro rfl; push_cast at rc
    have ht : c=2-1/2^C := by linarith
    have hh := lemmaH_pow C; rw [←ht] at hh; omega
  have multA : Na≠1 := by rintro rfl; simp at La; omega
  have eqc := lemmaH cf C Nc oc (by omega) rc
  have eqa := lemmaH s.left A Na oa (by omega) ra
  have admiss := ScreenProof.minGrid oa ra (EnxLimit.gSub (twog _) (Splits.gridF s.left le_rfl))
  have credit : GapA2.pc Na ≤ GapA2.pc Nc := by omega
  have res := ScreenProof.reserveOfSum ra rc (Cke.le.trans kD) credit top (by linarith : a+b=c+(x+1-tick D))
  have hb := ScreenProof.margin ih.good hx ns hr rl wr dEq _ b s.right (s.operand (Or.inr rfl)).2 top res
  change hmax b+(pc Nc-pc Na)≤hmax r at hb
  change _≤hmax r; omega

/-- The two optional, non-grid Step 7 height screens. -/
theorem offGridHeightScreens {q a b f : ℚ} (hq : IsFusible q) (ih : Below q) (h : 21/8 ≤ q)
    (s : Split q a b) (ab : a ≤ b) (hf : f=a ∨ f=b)
    (high : z q ≤ a) (_ep : Endpoint q) (ng : ¬ Grid q a b) (screen : Screen q a b) :
    hmax f ≤ hmax (T q) := by
  rcases screen with grid|⟨small,large⟩|lead
  · exact False.elim (ng grid)
  · have hb := edgeScreen hq ih h s ab small large
    rcases hf with rfl|rfl <;> omega
  · obtain ⟨_,_,ns,pow,a2,sl⟩ := lead
    have bd := sameLeadScreen hq ih h s ab high ng ns pow a2 sl
    rcases hf with rfl|rfl <;> omega

theorem heightExclusions {q a b f : ℚ} (hq : IsFusible q) (ih : Below q) (h : 21/8 ≤ q)
    (s : Split q a b) (ab : a ≤ b) (hf : f=a ∨ f=b)
    (covered : a < z q ∨ (Endpoint q ∧ (Screen q a b ∨ Pass q f))) : hmax f ≤ hmax (T q) := by
  obtain ⟨hF,lt⟩ := s.operand hf
  by_cases pass : Pass q f
  · exact (frameBounds hq ih (by linarith) hF lt pass).1
  by_cases nh : a < z q
  · have pair := nonHighBounds hq ih h s nh
    rcases hf with rfl|rfl
    · exact pair.1
    · exact pair.2
  have ep := covered.resolve_left nh
  by_cases grid : Grid q a b
  · have cert := gridCertificate hq ih.good (by linarith) s ab (le_of_not_gt nh) grid hf
    exact (frameBounds hq ih (by linarith) hF lt cert).1
  · exact offGridHeightScreens hq ih h s ab hf (le_of_not_gt nh) ep.1 grid (ep.2.resolve_right pass)

open StrictProof Shape in
private theorem tallPoint {q f g : ℚ} (hq : IsFusible q) (ih : Below q) (h : 21/8≤q)
    (strict : ¬Endpoint q) (split : Split q f g) (hf : z q≤f) (hg : z q≤g) (tall : hmax (T q)<hmax f) :
    ∃ L K N : ℕ, hmax f=hmax (T q)+1 ∧ depth f+L=depth (T q)+K ∧
      orbit (depth f) f=2-1/2^L ∧ 2-orbit (depth (T q)) (T q)=(N:ℚ)/2^K ∧
      N%2=1 ∧ 3≤N ∧ 2≤pc N := by
  let x := base q
  let n := idx q+1
  let k := hmax x+n
  let c := Splits.sj x n
  let r := T q
  have q2 : 2≤q := by linarith
  have iv := strip_spec (show 1≤q by linarith)
  obtain ⟨hr,rq,_⟩ := reference hq ih q2
  have hx : IsFusible x := iv.1
  have x1 : 1≤x := (base_spec (show 1≤q by linarith)).2.2 _ R2.one_fus (by linarith)
  have nb : ¬Bottom q := fun b => strict (Or.inl b)
  have cr := cleanRef q2 strict
  obtain ⟨rs,qexpr⟩ := Splits.setting_of_iniv iv hr
  change Splits.Setting x n r at rs; change uOf x n r=q at qexpr
  have sum : f+g=c+r := Splits.split_of_eq iv hr split.value
  have ce : c=x+2*gapOf x-tick k := Splits.sj_c _ _
  have cf := Splits.sj_fus hx n
  have rp := rs.rpos
  have dh := rs.hrlo
  change x+1-tick k≤r at dh
  have openQ : edge x (x+gapOf x) (idx q)<q := lt_of_le_of_ne iv.2.2.2.2.1 (fun e => nb ⟨_,_,_,iv,e.symm⟩)
  have wk : gapOf x/2^(idx q)=tick k := by dsimp [k,n,tick,gapOf];rw [div_div,←pow_add];ring_nf
  unfold edge at openQ; rw [add_sub_cancel_left,wk] at openQ
  have coord : q=(x+2*gapOf x-tick k+r+1)/2 := qexpr.symm
  have inside : x+1-tick k<r := by linarith
  obtain ⟨s,pR⟩ := prec hr
  obtain ⟨K,N,Pr⟩ := profile ih.good _ rfl hr rp rq cr pR
  change Profile r s K N at Pr
  have ks : k<s := by
    by_contra! hsk
    have gtop := EnxLimit.gAdd (Splits.gridF hx (show hmax x≤k by dsimp [k];omega)) (EnxLimit.gOne k)
    have step := EnxLimit.gStep (EnxLimit.gUp pR.grid hsk) gtop rs.hrhi
    change r+tick k≤x+1 at step; linarith
  have gridLo := EnxLimit.gSub (EnxLimit.gAdd (Splits.gridF hx (show hmax x≤s by dsimp [k] at ks;omega)) (EnxLimit.gOne s)) (EnxLimit.gPow k s ks.le)
  have room := EnxLimit.gStep gridLo pR.grid inside
  change x+1-tick k+tick s≤r at room
  have eqsum : EnxLimit.Grid (g+f) s := by
    rw [add_comm g f,sum];exact EnxLimit.gAdd (Splits.gridF cf.1 (by rw [cf.2];exact ks.le)) pR.grid
  have tk := Shape.anti ks
  have wg : tick k≤gapOf x := RunWords.H_le_gap x (Nat.succ_pos _)
  change x+2*gapOf x≤f at hf; change x+2*gapOf x≤g at hg
  have posf : tick s<f := by linarith [gapOf_pos x]
  have posg : tick s<g := by linarith [gapOf_pos x]
  have slack : |g-f|+2*tick s<1 := by cases abs_cases (g-f) with
    | inl h => rw [h.1];linarith [rs.hrhi]
    | inr h => rw [h.1];linarith [rs.hrhi]
  have pay : ∀ {A B δ : ℚ}, IsFusible A → IsFusible B → |A-B|<1 → A+B=f+g-δ →
      0<δ → δ≤tick s → IsFusible (r-δ) ∧ hmax A≤hmax (r-δ) := by
    intro A B δ af bf ok total posδ cap
    let w := q-δ/2
    have wv : w=(A+B+1)/2 := by dsimp [w];linarith [split.value]
    obtain ⟨wf,hh,_⟩ := Splits.fuse_lb af bf ok wv
    have lt : w<q := by dsimp [w];linarith
    obtain ⟨rr,he⟩ := ScreenProof.smallerHeight ih.good hx wf lt (show hmax x+1≤k by dsimp [k,n];omega)
      (by dsimp only [w]; linarith) (by dsimp only [w]; linarith [rs.hrhi])
    have eq : 2*w-1-(x+2*gapOf x-tick k)=r-δ := by dsimp only [w];linarith
    rw [eq] at rr he;exact ⟨rr,by omega⟩
  obtain ⟨Dg,pG⟩ := prec split.right
  have gs : Dg≤s := by
    by_contra! fine
    have flip : q=(g+f+1)/2 := split.swap.value.symm
    have gm := moveFine ih.good hq q2 nb cr split.left split.right flip eqsum pG fine posf posg slack
    have δp : 0<tick s-tick Dg := sub_pos.mpr (Shape.anti fine)
    have ok : |f-(g-(tick s-tick Dg))|<1 := by rw [abs_lt];constructor <;> linarith [le_abs_self (g-f),neg_le_abs (g-f),pos Dg,pos s]
    obtain ⟨rf,hb⟩ := pay split.left gm ok (by ring) δp (by linarith [pos Dg])
    have le := allOnes Pr hr fine rf; change hmax r<hmax f at tall; omega
  have fg : EnxLimit.Grid f s := by convert EnxLimit.gSub eqsum (EnxLimit.gUp pG.grid gs) using 1;ring
  obtain ⟨D,pF⟩ := prec split.left
  have ds := pF.least _ fg
  have cl := operandsClean ih.good hq q2 nb cr split.left split.right split.valid split.value.symm
  obtain ⟨L,A,Pf⟩ := profile ih.good _ rfl split.left (by linarith [pos s]) (split.operand (Or.inl rfl)).2 cl pF
  have er := baseHeight (v:=r) hr Pr
  have ef := baseHeight split.left Pf
  have budgetLe : budget L A≤budget K N := by
    by_contra! more
    let M := s+1
    have md : D<M := by dsimp [M];omega
    have ms : s<M := Nat.lt_succ_self _
    obtain ⟨test,hh⟩ := single Pf md
    have ff := test.mpr (by omega)
    have cap := (Shape.anti ms).le
    have ok : |f-tick M-g|<1 := by rw [abs_lt];constructor <;> linarith [le_abs_self (g-f),neg_le_abs (g-f),pos M,pos s]
    obtain ⟨rf,hb⟩ := pay ff split.right ok (by ring) (pos M) cap
    have a' := hh ff; have r' := (single Pr ms).2 rf;omega
  change hmax r<hmax f at tall
  have eqA : A=1 := by by_contra! ne; simp [bonus,ne] at ef;omega
  have one : bonus A=1 := by simp [bonus,eqA]
  have neN : N≠1 := by rintro rfl; simp [bonus] at er;omega
  have dep := Pf.den; have den := Pr.den
  have terminal := Pf.rep; rw [eqA,Nat.cast_one] at terminal
  have od := Pr.odd
  have hpc : 2≤pc N := by
    by_contra! l
    rcases pc_le_one N (by omega) with zero|⟨j,eq⟩
    · omega
    · cases j with
      | zero => simp_all
      | succ i => rw [eq,pow_succ] at od;omega
  have zero : bonus N=0 := by simp [bonus,neN]
  have eqh : hmax f=hmax r+1 := by omega
  have eqd : depth f+L=depth r+K := by omega
  exact ⟨L,K,N,eqh,eqd,by linarith,Pr.rep,od,by omega,hpc⟩

/-- denominator-grid reduction and loss of one exponent per strict step.
Only the selected child and reference have the common initial exponent. -/
theorem strictGridShape {q a b : ℚ} (hq : IsFusible q) (ih : Below q) (h : 21/8 ≤ q)
    (strict : ¬ Endpoint q) (s : Split q a b) (ab : a ≤ b) (high : z q ≤ a)
    (tall : hmax (T q) < max (hmax a) (hmax b)) :
    ∃ f L K N, (f=a ∨ f=b) ∧ hmax f = hmax (T q)+1 ∧ depth f + L = depth (T q) + K ∧
      orbit (depth f) f = 2 - 1/2^L ∧ 2 - orbit (depth (T q)) (T q) = (N : ℕ)/ (2 : ℚ)^K ∧
      N%2=1 ∧ 3 ≤ N ∧ 2 ≤ GapA2.pc N := by
  rcases lt_max_iff.mp tall with ta|tb
  · obtain ⟨L,K,N,data⟩ := tallPoint hq ih h strict s high (high.trans ab) ta
    exact ⟨a,L,K,N,Or.inl rfl,data⟩
  · obtain ⟨L,K,N,data⟩ := tallPoint hq ih h strict s.swap (high.trans ab) high tb
    exact ⟨b,L,K,N,Or.inr rfl,data⟩

/-- The strict-row two-step contradiction, by the actual single-bit and
multibit terminal height theorems, not a conversion from W into height. -/
theorem strictHeightExcess {q a b : ℚ} (hq : IsFusible q) (ih : Below q) (h : 21/8 ≤ q)
    (strict : ¬ Endpoint q) (s : Split q a b) (ab : a ≤ b) (high : z q ≤ a)
    (tall : hmax (T q) < max (hmax a) (hmax b)) : depth (T q)+2 ≤ max (depth a) (depth b) := by
  obtain ⟨f,L,K,N,hf,ex,den,ft,rt,odd,hN,hp⟩ := strictGridShape hq ih h strict s ab high tall
  obtain ⟨hF,fl⟩ := s.operand hf
  obtain ⟨hr,rl,_⟩ := reference hq ih (by linarith)
  have ef := (smaller_orbit ih.good f hF fl).2
  have er := (smaller_orbit ih.good _ hr rl).2
  have hfH : weight f = 2*L+2 := by rw [weight,ft,lemmaH_pow]
  have urF := (orbit_bounds ih.good (depth (T q)) hr rl le_rfl).1
  have hrH := lemmaH urF K N odd hN rt
  change weight (T q) + GapA2.pc N + Nat.log 2 N = 2*K+2 at hrH
  have lg : 0 < Nat.log 2 N := Nat.log_pos (by decide) (by omega)
  have d : depth (T q)+2 ≤ depth f := by omega
  rcases hf with rfl|rfl <;> omega

theorem heights {q : ℚ} (hq : IsFusible q) (ih : Below q) (h : 21/8 ≤ q) (w : W q) (h2 : H2) : Bound4 q := by
  obtain ⟨hr,hrlt,hd⟩ := reference hq ih (by linarith)
  have er := (smaller_orbit ih.good _ hr hrlt).2
  have ordered : ∀ a b, Split q a b → a ≤ b → hmax a ≤ hmax (T q) ∧ hmax b ≤ hmax (T q) := by
    intro a b s ab
    have wd := w a b s
    have point : ∀ f, (f=a ∨ f=b) → hmax f ≤ hmax (T q) := by
      intro f hf
      have excl := heightExclusions hq ih h s ab hf
      by_cases nh : a < z q
      · exact excl (Or.inl nh)
      have high := le_of_not_gt nh
      by_cases ep : Endpoint q
      · by_cases cov : Screen q a b ∨ Pass q f
        · exact excl (Or.inr ⟨ep,cov⟩)
        push Not at cov
        obtain ⟨hF,fl⟩ := s.operand hf
        have ef := (smaller_orbit ih.good f hF fl).2
        have df : depth f ≤ depth q := by rcases hf with rfl|rfl <;> omega
        by_cases heavy : weight (T q) ≤ weight f
        · have pay := h2 q hq ih h ep (fun _ => w) a b s ab high cov.1 f hf cov.2 heavy
          omega
        · omega
      · by_contra! bad
        have tall : hmax (T q) < max (hmax a) (hmax b) := by rcases hf with rfl|rfl <;> omega
        have := strictHeightExcess hq ih h ep s ab high tall
        omega
    exact ⟨point _ (Or.inl rfl),point _ (Or.inr rfl)⟩
  intro x y n iv _ a b ha hb hv hs
  rw [← T_eq iv]
  have s : Split q a b := ⟨ha,hb,hv,hs⟩
  rcases le_total a b with ab|ba
  · exact ordered a b s ab
  · exact (ordered b a s.swap ba).symm

/-- H2 is called with only the strict-smaller joint IH. No local W is available
here. On the lighter row the forward barrier is applied after the first step;
this also covers earlier run mates which start ABOVE the reference. -/
theorem bottomWeak {q : ℚ} (hq : IsFusible q) (ih : Below q) (h2 : H2) (bot : Bottom q) : W q := by
  by_cases low : q<9/4
  · exact lowDepth low
  obtain ⟨x,y,n,iv,qeq⟩ := bot
  have hy : y=x+gapOf x := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
  subst y
  have eq : T q=Barrier.cap x (hmax x+1+n) := by
    rw [T_eq iv,qeq]; unfold edge partner Barrier.cap gapOf; rw [add_sub_cancel_left,pow_add]; ring
  have bs := base_spec (show 1≤q by linarith)
  have bx := (Barrier.spec iv).1
  rw [bx] at bs
  have x1 := bs.2.2 _ R2.one_fus (show (1:ℚ)≤q-1 by linarith)
  obtain ⟨hr,rl,ds⟩ := reference hq ih (by linarith)
  have er := (smaller_orbit ih.good _ hr rl).2
  have ordered : ∀ a b, Split q a b → a≤b → max (depth a) (depth b) ≤ depth q := by
    intro a b s ab
    have point : ∀ f, (f=a ∨ f=b) → depth f ≤ depth q := by
      intro f hf
      obtain ⟨hF,fl⟩ := s.operand hf
      by_cases heavy : weight (T q) ≤ weight f
      · have ef := (smaller_orbit ih.good f hF fl).2
        suffices paid : hmax f ≤ hmax (T q) by omega
        by_cases cut : q<21/8
        · have hg := (UpperBands.conj_below_21_8 iv hq cut).2
          rw [← T_eq iv] at hg
          have ht := Splits.fuse_lb s.left s.right s.valid s.value.symm
          rcases hf with rfl|rfl <;> omega
        have bot : Bottom q := ⟨x,x+gapOf x,n,iv,qeq⟩
        have ep : Endpoint q := Or.inl bot
        by_cases nh : a<z q
        · exact heightExclusions hq ih (le_of_not_gt cut) s ab hf (Or.inl nh)
        by_cases cov : Screen q a b ∨ Pass q f
        · exact heightExclusions hq ih (le_of_not_gt cut) s ab hf (Or.inr ⟨ep,cov⟩)
        push Not at cov
        have := h2 q hq ih (le_of_not_gt cut) ep (fun nb => (nb bot).elim)
          a b s ab (le_of_not_gt nh) cov.1 f hf cov.2 heavy
        omega
      · by_cases term : f<2
        · simp [depth_low term]
        have f1 : 1≤f := by linarith
        have hTf := (ih.good f hF fl _ _ _ (strip_spec f1)).1
        change IsFusible (T f) at hTf
        have tl := T_lt f1
        have d := depth_step (le_of_not_gt term) (smaller_orbit ih.good _ hTf (tl.trans fl)).1
        have w : weight f=weight (T f) := by simp only [weight,d,orbit]
        have bf := base_spec f1
        have ble := bs.2.2 _ bf.1 (show base f ≤ q-1 by linarith [bf.2.1])
        have win := (descent_value (strip_spec f1)).2.2.2.1
        change InW (base f) (T f) at win
        have hh := (Barrier.lighter ih.good _ rfl hTf (tl.trans fl) iv.1 x1
          (show hmax x<hmax x+1+n by omega) (eq ▸ rl) (by linarith [win.2])
          (by rw [←eq,←w]; omega)).2
        rw [←eq] at hh; omega
    exact max_le (point _ (Or.inl rfl)) (point _ (Or.inr rfl))
  intro a b s
  rcases le_total a b with ab|ba
  · exact ordered a b s ab
  · simpa [max_comm] using ordered b a s.swap ba

theorem joint (h1 : H1) (h2 : H2) {q : ℚ} (hq : IsFusible q) : Good q ∧ W q := by
  suffices key : ∀ s : {z : ℚ // IsFusible z}, Good s.val ∧ W s.val from key ⟨q,hq⟩
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    have ih : Below s.val := fun v hv hl => rec ⟨v,hv⟩ hl
    have w := weak s.property ih (bottomWeak s.property ih h2) h1
    refine ⟨?_,w⟩
    by_cases low : s.val < 21/8
    · exact fun _ _ _ iv => UpperBands.conj_below_21_8 iv s.property low
    · exact good_of_bound s.property ih.good (heights s.property ih (le_of_not_gt low) w h2)

theorem conjecture_7_1 (h1 : H1) (h2 : H2) (x y q : ℚ) (n : ℕ)
    (hx : IsFusible x) (hy : IsFusible y) (lt : x<y) (gap : ∀ z, IsFusible z → z ∉ Set.Ioo x y)
    (hq : IsFusible q) (iv : q ∈ Set.Ico (edge x y n) (edge x y (n+1))) :
    IsFusible (2*q-1-x-(2-1/2^n)*(y-x)) :=
  ((joint h1 h2 hq).1 x y n ⟨hx,hy,lt,gap,iv⟩).1

#check joint
#check conjecture_7_1
#print axioms joint
#print axioms strictGridShape
#print axioms offGridHeightScreens
#print axioms strictLoweringData
#print axioms internalRunDepth
#print axioms Barrier.lighter
#print axioms bottomWeak
#print axioms smaller_orbit
#print axioms lowDepth
#print axioms DepthMon.main
#print axioms gridCertificate
#print axioms frameBounds
#print axioms nonHighBounds
#print axioms UpperBands.conj_below_21_8
#print axioms conjecture_7_1
end
end FusibleNumber.TheoremC
