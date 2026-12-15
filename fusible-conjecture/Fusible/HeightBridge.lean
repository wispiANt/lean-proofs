module

public import Fusible.NonHigh

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section

abbrev Z (v : ℚ) := v + 2 * gapOf v
abbrev S (v : ℚ) := v + gapOf v
abbrev Limit (v : ℚ) := IsFusible v ∧ 0 < v ∧ ¬ IsSucc v

private theorem gp (v : ℚ) : 0 < gapOf v := by unfold gapOf; positivity
private theorem sF {v : ℚ} (hv : IsFusible v) : IsFusible (S v) := (succ_eq hv).1
private theorem sH {v : ℚ} (hv : IsFusible v) : hmax (S v) = hmax v + 1 := hmax_succ hv
private theorem sNS {v : ℚ} (hv : IsFusible v) : IsSucc (S v) := ⟨v,hv,rfl⟩

/-- At positive bases both endpoints of every strip are limits. -/
private theorem edgeLimit {v : ℚ} (hv : IsFusible v) (vpos : 0 < v) (n : ℕ) : Limit (edge v (S v) n) := by
  let k := hmax v + (n+1)
  let H : ℚ := 1 / 2 ^ k
  let r := v+1-H
  have he : gapOf v / 2^n = H := by
    unfold gapOf H k
    rw [show hmax v + (n+1) = (hmax v+1)+n by omega]
    exact (Splits.pw_add (hmax v+1) n).symm
  have hrT : FusH r (hmax v+k) := fusH_window (fusH_hmax hv) k
  have rh := le_hmax hrT
  have hk : 1 ≤ k := by dsimp [k]; omega
  have rpos : 0 < r := by dsimp [r,H]; linarith [Splits.inv_pow_le_half hk]
  have gr : EnxLimit.Grid r k := gSub (gAdd (Splits.gridF hv (by dsimp [k]; omega)) (gOne _)) (gPow _ _ le_rfl)
  have rn : ¬ IsSucc r := RunLow32.not_succ_of_grid (q := hmax r - 1) (by
    have := SE1.hmax_pos hv vpos; omega) (gUp gr (by have := SE1.hmax_pos hv vpos; omega))
  have fc := (Splits.sj_fus hv (n+1)).1
  have ce : Splits.sj v (n+1) = Z v - H := Splits.sj_c v _
  have gaplt : gapOf v < 1 := lt_of_le_of_lt (Splits.inv_pow_le_half (i := hmax v+1) (by omega)) (by norm_num)
  have valid : |r - Splits.sj v (n+1)| < 1 := by
    rw [ce, abs_lt]; dsimp [r]; constructor <;> linarith [gp v]
  have eq : (r + Splits.sj v (n+1) + 1)/2 = edge v (S v) n := by
    rw [ce,edge,show S v-v = gapOf v by ring,he]; dsimp [r]; ring
  exact ⟨eq ▸ IsFusible.fuse _ _ hrT.isFusible fc valid,
    by rw [←eq]; linarith [fc.nonneg], eq ▸ R2.limit_fuse_ns hrT.isFusible rpos rn fc valid⟩

private theorem replaceIv {v y p q : ℚ} {n : ℕ} (iv : InIv v y p n)
    (lo : edge v y n ≤ q) (hi : q < edge v y (n+1)) : InIv v y q n :=
  ⟨iv.1,iv.2.1,iv.2.2.1,iv.2.2.2.1,lo,hi⟩

private theorem yEq {v y q : ℚ} {n : ℕ} (iv : InIv v y q n) : y = S v :=
  succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1

private theorem qLess {v y q : ℚ} {n : ℕ} (iv : InIv v y q n) : q < Z v + 1 := by
  have h : q < edge v y (n+1) := iv.2.2.2.2.2
  rw [yEq iv,edge,show S v-v = gapOf v by ring] at h
  linarith [gp v, div_pos (gp v) (show (0 : ℚ) < 2^(n+1) by positivity)]

private theorem legalHigh {v q a b : ℚ} (top : q < Z v+1) (ha : Z v ≤ a) (hb : Z v ≤ b)
    (sum : (a+b+1)/2 = q) : |a-b| < 1 := by rw [abs_lt]; constructor <;> linarith

private theorem predAbove {L p : ℚ} (hL : Limit L) (hp : IsFusible p) (lo : L ≤ S p) : L ≤ p := by
  by_contra! h
  rcases lo.lt_or_eq with lt|eq
  · exact (succ_eq hp).2 L hL.1 ⟨h,lt⟩
  · exact hL.2.2 (eq ▸ sNS hp)

/-- A predecessor walk cannot cross a limit; the run end is unchanged at each step. -/
private theorem runStart {L : ℚ} (hL : Limit L) {a : ℚ} (ha : IsFusible a) (lo : L ≤ a) :
    ∃ x, Limit x ∧ L ≤ x ∧ hmax x ≤ hmax a ∧ Z x = Z a := by
  suffices key : ∀ w : {t : ℚ // IsFusible t}, L ≤ w.val →
      ∃ x, Limit x ∧ L ≤ x ∧ hmax x ≤ hmax w.val ∧ Z x = Z w.val from key ⟨a,ha⟩ lo
  intro w
  induction w using wellFounded_lt.induction with
  | h w rec =>
    intro lo
    by_cases ns : IsSucc w.val
    · obtain ⟨p,hp,e⟩ := ns
      have lt : p < w.val := by rw [e]; linarith [gp p]
      have es : w.val = S p := e
      have ls : L ≤ S p := by rw [←es]; exact lo
      obtain ⟨x,hx,xL,xh,ze⟩ := rec ⟨p,hp⟩ lt (predAbove hL hp ls)
      change hmax x ≤ hmax p at xh
      change Z x = Z p at ze
      have hh := sH hp
      have ge := SE1.gap_half hh
      refine ⟨x,hx,xL,by rw [es,hh]; omega,?_⟩
      rw [ze,es]; change p + 2*gapOf p = S p + 2*gapOf (S p)
      rw [ge]; ring
    · exact ⟨w.val,⟨w.property,hL.2.1.trans_le lo,ns⟩,lo,le_rfl,rfl⟩

private theorem predChild {p a b : ℚ} (hp : IsFusible p) (s : Split (S p) a b)
    (ha : 0 < a) (hb : 0 < b) :
    (∃ a₀, IsFusible a₀ ∧ a = S a₀ ∧ a₀ + 2 * gapOf p = a) ∨
    (∃ b₀, IsFusible b₀ ∧ b = S b₀ ∧ b₀ + 2 * gapOf p = b) := by
  have ns := sNS hp
  have sa : IsSucc a := by
    by_contra h
    exact (s.value ▸ R2.limit_fuse_ns s.left ha h s.right s.valid) ns
  have sb : IsSucc b := by
    by_contra h
    exact (s.swap.value ▸ R2.limit_fuse_ns s.right hb h s.left s.swap.valid) ns
  have lb := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2
  have hh := sH hp
  have tall : hmax a = hmax p ∨ hmax b = hmax p := by
    by_contra! small
    have apos := SE1.hmax_pos s.left ha
    have gg := gFuse (Splits.gridF s.left (m := hmax p-1) (by omega))
      (Splits.gridF s.right (m := hmax p-1) (by omega))
    rw [s.value,show hmax p-1+1=hmax p by omega] at gg
    exact RunLow32.not_succ_of_grid hh gg ns
  rcases tall with h|h
  · left
    obtain ⟨x,hx,e⟩ := sa
    have hxH := sH hx
    have ex : hmax x + 1 = hmax p := hxH.symm.trans ((congrArg hmax e).symm.trans h)
    exact ⟨x,hx,e,by rw [e, Splits.two_gap]; unfold gapOf; rw [ex]⟩
  · right
    obtain ⟨x,hx,e⟩ := sb
    have hxH := sH hx
    have ex : hmax x + 1 = hmax p := hxH.symm.trans ((congrArg hmax e).symm.trans h)
    exact ⟨x,hx,e,by rw [e, Splits.two_gap]; unfold gapOf; rw [ex]⟩

/-- A HIGH split at a successor rolls back to the first successor on its run. -/
private theorem rollback {v : ℚ} (hv : IsFusible v) (vp : 0 < v) (n : ℕ) {p : ℚ} (hp : IsFusible p)
    (iv : InIv v (S v) (S p) n) {a b : ℚ} (s : Split (S p) a b) (ha : Z v ≤ a) (hb : Z v ≤ b) :
    ∃ P X, Limit P ∧ Limit X ∧ P ≤ p ∧ InIv v (S v) P n ∧ Z v ≤ X ∧ hmax X < hmax P ∧
      Z v ≤ 2*Z P-1-Z X ∧ IsFusible (2*Z P-1-Z X) := by
  let Result (p : ℚ) : Prop := ∃ P X, Limit P ∧ Limit X ∧ P ≤ p ∧ InIv v (S v) P n ∧ Z v ≤ X ∧ hmax X < hmax P ∧
      Z v ≤ 2*Z P-1-Z X ∧ IsFusible (2*Z P-1-Z X)
  suffices key : ∀ w : {t : ℚ // IsFusible t}, InIv v (S v) (S w.val) n →
      ∀ a b, Split (S w.val) a b → Z v ≤ a → Z v ≤ b → Result w.val from key ⟨p,hp⟩ iv a b s ha hb
  intro w
  induction w using wellFounded_lt.induction with
  | h w rec =>
    intro iv a b s ha hb
    let p := w.val
    have hp : IsFusible p := w.property
    have spos : p < S p := by linarith [gp p]
    have lo := predAbove (edgeLimit hv vp n) hp iv.2.2.2.2.1
    have piv : InIv v (S v) p n := replaceIv iv lo (spos.trans iv.2.2.2.2.2)
    have pp : 0 < p := (edgeLimit hv vp n).2.1.trans_le lo
    have zlim := SE1.runlim_ns hv
    have point : ∃ a₀ a b, IsFusible a₀ ∧ Split (S p) a b ∧ a = S a₀ ∧
        a₀ + 2*gapOf p = a ∧ Z v ≤ a ∧ Z v ≤ b := by
      rcases predChild hp s (zlim.2.1.trans_le ha) (zlim.2.1.trans_le hb) with ⟨x,hx,e,d⟩ | ⟨x,hx,e,d⟩
      · exact ⟨x,a,b,hx,s,e,d,ha,hb⟩
      · exact ⟨x,b,a,hx,s.swap,e,d,hb,ha⟩
    clear s ha hb
    obtain ⟨a₀,A,B,ha₀,s,e,d,ha,hb⟩ := point
    have a0lo : Z v ≤ a₀ := predAbove zlim ha₀ (e ▸ ha)
    by_cases ns : IsSucc p
    · obtain ⟨p₀,hp₀,ep⟩ := ns
      have lt : p₀ < p := by rw [ep]; linarith [gp p₀]
      have sum : (a₀+B+1)/2 = p := by linarith [s.value]
      have sp : Split p a₀ B := ⟨ha₀,s.right,legalHigh (qLess piv) a0lo hb sum,sum⟩
      have ep' : p = S p₀ := ep
      rw [ep'] at piv sp
      obtain ⟨P,X,hP,hX,leP,ivP,HX,hx,hg,hgF⟩ := rec ⟨p₀,hp₀⟩ lt piv _ _ sp a0lo hb
      exact ⟨P,X,hP,hX,leP.trans lt.le,ivP,HX,hx,hg,hgF⟩
    · obtain ⟨X,hX,xlo,xh,xZ⟩ := runStart zlim ha₀ a0lo
      have step : gapOf a₀ = 2 * gapOf p := by rw [e] at d; linarith
      have ah : hmax a₀ < hmax p := by
        have lb := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2.1
        rw [e,sH ha₀,sH hp] at lb; omega
      have xZE : Z X = A+gapOf a₀ := by rw [xZ,e]; ring
      have eq : 2*Z p-1-Z X = B := by rw [xZE,step]; linarith [s.value]
      exact ⟨p,X,⟨hp,pp,ns⟩,hX,le_rfl,piv,xlo,xh.trans_lt ah,eq ▸ hb,eq ▸ s.right⟩

/-- The ceiling is the ORIGINAL parent, not its raised successor. -/
theorem pairedWitness {v y q a b : ℚ} {n : ℕ} (hq : IsFusible q) (vp : 0 < v)
    (iv : InIv v y q n) (s : Split q a b) (ha : Z v ≤ a) (hb : Z v ≤ b)
    (tall : max (hmax a) (hmax b) + 1 = hmax q) :
    ∃ P X, Limit P ∧ Limit X ∧ P ≤ q ∧ InIv v (S v) P n ∧ Z v ≤ X ∧ hmax X < hmax P ∧
      Z v ≤ 2*Z P-1-Z X ∧ IsFusible (2*Z P-1-Z X) := by
  have hv := iv.1
  rw [yEq iv] at iv
  have hi : S q < edge v (S v) (n+1) := by
    let E := edge v (S v) (n+1)
    have hE := edgeLimit hv vp (n+1)
    rcases lt_trichotomy (S q) E with lt|eq|lt
    · exact lt
    · exact False.elim (hE.2.2 (show IsSucc E by rw [←eq]; exact sNS hq))
    · exact False.elim ((succ_eq hq).2 E hE.1 ⟨iv.2.2.2.2.2,lt⟩)
  have raised := replaceIv iv (iv.2.2.2.2.1.trans (show q ≤ S q by linarith [gp q])) hi
  have make : ∀ a b, Split q a b → Z v ≤ a → Z v ≤ b → hmax a + 1 = hmax q →
      Split (S q) (S a) b := by
    intro a b sp ha hb hh
    have d : gapOf a = 2*gapOf q := by
      rw [Splits.two_gap q]
      unfold gapOf; rw [hh]
    have sum : (S a+b+1)/2 = S q := by linarith [sp.value]
    exact ⟨sF sp.left,sp.right,legalHigh (qLess raised) (by linarith [gp a]) hb sum,sum⟩
  rcases le_total (hmax a) (hmax b) with h|h
  · rw [max_eq_right h] at tall
    exact rollback hv vp n hq raised (make b a s.swap hb ha tall) (by linarith [gp b]) ha
  · rw [max_eq_left h] at tall
    exact rollback hv vp n hq raised (make a b s ha hb tall) (by linarith [gp a]) hb

/-- No attaining HIGH root at a positive window base. -/
def HighAt (q : ℚ) : Prop := ∀ v y n, 0 < v → InIv v y q n →
    ∀ a b, Split q a b → a ≤ b → Z v ≤ a → max (hmax a) (hmax b) + 1 ≠ hmax q

/-- Earlier-run part of strict star (the canonical index is n+1 in `sj`). -/
def EarlierAt (q : ℚ) : Prop := ∀ v y n, 1 ≤ v → InIv v y q n →
    ∀ a b j, Split q a b → a ≤ b → 1 ≤ j → j < n+1 → a = Splits.sj v j →
      max (hmax a) (hmax b) + 1 ≠ hmax q

/-- A fusible run-end mate would give an attaining HIGH split of the limit P itself. -/
theorem runEnd_of_high {P X v : ℚ} {n : ℕ} (high : HighAt P) (iv : InIv v (S v) P n)
    (vp : 0 < v) (hX : Limit X) (xlo : Z v ≤ X) (xh : hmax X < hmax P)
    (glo : Z v ≤ 2*Z P-1-Z X) : ¬ IsFusible (2*Z P-1-Z X) := by
  intro gF
  let j := hmax P - (hmax X + 1)
  let f := Splits.sj X j
  let g := 2*Z P-1-Z X
  have hh : hmax X+j+1 = hmax P := by dsimp [j]; omega
  have fF := (Splits.sj_fus hX.1 j).1
  have fh : hmax f + 1 = hmax P := by dsimp [f]; rw [(Splits.sj_fus hX.1 j).2]; exact hh
  have flo : Z v ≤ f := by
    apply xlo.trans
    dsimp [f]; rw [Splits.sj_eq]
    linarith [Splits.div_pow_le (A := (1:ℚ)/2^hmax X) (by positivity) (Nat.zero_le j),
      show (1:ℚ)/2^hmax X/2^0 = 1/2^hmax X by simp]
  have fe : f = Z X - 4*gapOf P := by
    dsimp [f]; rw [Splits.sj_c]
    change Z X - 1/2^(hmax X+j) = Z X - 4*(1/2^(hmax P+1))
    rw [← hh, pow_succ (2:ℚ) (hmax X+j+1), pow_succ (2:ℚ) (hmax X+j)]
    field_simp; try ring
  have sum : (f+g+1)/2 = P := by rw [fe]; dsimp [g]; ring
  have s : Split P f g := ⟨fF,gF,legalHigh (qLess iv) flo glo sum,sum⟩
  have h : max (hmax f) (hmax g) + 1 = hmax P := by
    have := (Splits.fuse_lb s.left s.right s.valid sum.symm).2.2
    omega
  rcases le_total f g with fg|gf
  · exact high v _ n vp iv _ _ s fg flo h
  · exact high v _ n vp iv _ _ s.swap gf glo (by simpa only [max_comm] using h)

def HeightAt (q : ℚ) : Prop := HighAt q ∧ EarlierAt q

def HeightIH (q : ℚ) : Prop := ∀ v, IsFusible v → v < q → Good v ∧ HeightAt v

/-- The earlier-run step, as a named interface. -/
def EarlierRunStep : Prop := ∀ q, IsFusible q → IH q → EarlierAt q

/-- Coverage below base 2, as a named interface. -/
def LowHighStep : Prop := ∀ q, IsFusible q → HeightIH q → ∀ v y n, 0 < v → v < 2 → InIv v y q n →
    ∀ a b, Split q a b → a ≤ b → Z v ≤ a → max (hmax a) (hmax b) + 1 ≠ hmax q

/-- The open run-end exclusion, with its induction hypotheses at the paired parent P. -/
def RunEndStep : Prop := ∀ P, Limit P → HeightIH P → ∀ v n X, 2 ≤ v → InIv v (S v) P n →
    Limit X → Z v ≤ X → hmax X < hmax P → Z v ≤ 2*Z P-1-Z X → ¬ IsFusible (2*Z P-1-Z X)

/-- Adapter for smaller strict-star calls: the smaller child must be in the canonical band. -/
theorem band_of_attaining {q v y a b : ℚ} {n : ℕ} (hq : IsFusible q) (ih : IH q)
    (hx : HeightAt q) (v1 : 1 ≤ v) (iv : InIv v y q n) (s : Split q a b) (ab : a ≤ b)
    (tall : max (hmax a) (hmax b) + 1 = hmax q) : Splits.sj v (n+1) ≤ a ∧ a < Z v := by
  have r := membership hq iv ih
  have hs := (Splits.setting_of_iniv iv r).1
  rcases Splits.split_cases hs s.left s.valid (Splits.split_of_eq iv r s.value) with h|⟨j,jp,he⟩
  · exact False.elim (hx.1 v y n (by linarith) iv a b s ab h tall)
  have jge : n+1 ≤ j := by
    by_contra! lt
    exact hx.2 v y n v1 iv a b j s ab jp lt he tall
  rw [he, Splits.sj_c v j, Splits.sj_c v (n+1)]
  constructor
  · linarith [Splits.div_pow_le (A := (1:ℚ)) (by norm_num) (show hmax v+(n+1) ≤ hmax v+j by omega)]
  · linarith [show (0:ℚ) < 1/2^(hmax v+j) by positivity]

private theorem highStep (low : LowHighStep) (runEnd : RunEndStep) {q : ℚ} (hq : IsFusible q)
    (ih : HeightIH q) : HighAt q := by
  intro v y n vp iv a b s ab ha tall
  by_cases vl : v < 2
  · exact low q hq ih v y n vp vl iv a b s ab ha tall
  obtain ⟨P,X,hP,hX,pq,ip,xk,xh,gk,gF⟩ := pairedWitness hq vp iv s ha (ha.trans ab) tall
  exact runEnd P hP (fun t ht tl => ih t ht (tl.trans_le pq)) v n X (le_of_not_gt vl) ip hX xk xh gk gF

private theorem tallest {q : ℚ} (hq : IsFusible q) (q0 : 0 < q) :
    ∃ a b, Split q a b ∧ a ≤ b ∧ max (hmax a) (hmax b) + 1 = hmax q := by
  obtain ⟨a,b,i,j,ha,hb,hab,he,hk⟩ := fusH_inv (fusH_hmax hq) (ne_of_gt q0)
  have s : Split q a b := ⟨ha.isFusible,hb.isFusible,hab,he.symm⟩
  have lb := (Splits.fuse_lb s.left s.right s.valid he).2
  have h : max (hmax a) (hmax b) + 1 = hmax q := by
    have h₁ := le_hmax ha
    have h₂ := le_hmax hb
    omega
  rcases le_total a b with ab|ba
  · exact ⟨a,b,s,ab,h⟩
  · exact ⟨b,a,s.swap,ba,by simpa only [max_comm] using h⟩

theorem bound4 (hq : IsFusible q) (ih : IH q) (cut : 21/8 ≤ q) (high : HighAt q) : Bound4 q := by
  have iv := strip_spec (by linarith : 1 ≤ q)
  have vp : 0 < base q := by
    have bs := base_spec (by linarith : 1 ≤ q)
    have := bs.2.2 1 R2.one_fus (by linarith)
    linarith
  obtain ⟨A,B,s,ab,tall⟩ := tallest hq (by linarith)
  have nh : A < z q := by
    by_contra! a
    exact high _ _ _ vp iv A B s ab a tall
  have hAB := nonHighBounds hq ih cut s nh
  intro x y n iv' _ a b ha hb hab sum
  have h := (Splits.fuse_lb ha hb hab sum.symm).2
  rw [← T_eq iv']
  omega

/-- Joint induction from EarlierRunStep, LowHighStep and RunEndStep. -/
theorem joint (early : EarlierRunStep) (low : LowHighStep) (runEnd : RunEndStep) {q : ℚ} (hq : IsFusible q) :
    Good q ∧ HeightAt q := by
  suffices key : ∀ s : {t : ℚ // IsFusible t}, Good s.val ∧ HeightAt s.val from key ⟨q,hq⟩
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    have ih : HeightIH s.val := fun t ht lt => rec ⟨t,ht⟩ lt
    have gh : IH s.val := fun t ht lt => (ih t ht lt).1
    have high := highStep low runEnd s.property ih
    refine ⟨?_, high, early _ s.property gh⟩
    by_cases cut : s.val < 21/8
    · exact fun _ _ _ iv => UpperBands.conj_below_21_8 iv s.property cut
    · exact good_of_bound s.property gh (bound4 s.property gh (le_of_not_gt cut) high)

theorem conjecture_7_1 (early : EarlierRunStep) (low : LowHighStep) (runEnd : RunEndStep)
    (x y q : ℚ) (n : ℕ) (hx : IsFusible x) (hy : IsFusible y) (lt : x<y)
    (gap : ∀ z, IsFusible z → z ∉ Set.Ioo x y) (hq : IsFusible q)
    (iv : q ∈ Set.Ico (edge x y n) (edge x y (n+1))) :
    IsFusible (2*q-1-x-(2-1/2^n)*(y-x)) :=
  ((joint early low runEnd hq).1 x y n ⟨hx,hy,lt,gap,iv⟩).1

/-- Height payment at all upper-strip parents, with none of H2's filters or step premises. -/
theorem heightPayment (early : EarlierRunStep) (low : LowHighStep) (runEnd : RunEndStep)
    {q a b f : ℚ} (hq : IsFusible q) (cut : 21/8 ≤ q) (s : Split q a b) (hf : f=a ∨ f=b) :
    (weight f : ℤ) - weight (T q) + 1 ≤ 1 + (depth (T q) : ℤ) - depth f := by
  have ih : IH q := fun _ hv _ => (joint early low runEnd hv).1
  have iv := strip_spec (by linarith : 1 ≤ q)
  have hr : IsFusible (T q) := membership hq iv ih
  have ⟨ha,hb⟩ := bound4 hq ih cut (joint early low runEnd hq).2.1 _ _ _ iv hr a b s.left s.right s.valid s.value
  change hmax a ≤ hmax (T q) at ha
  change hmax b ≤ hmax (T q) at hb
  have ⟨ff, fl⟩ := s.operand hf
  have ef := (smaller_orbit ih f ff fl).2
  have er := (smaller_orbit ih (T q) hr (T_lt (by linarith))).2
  rcases hf with rfl|rfl <;> omega

#check @joint
#check @conjecture_7_1
#print axioms pairedWitness
#print axioms runEnd_of_high
#print axioms band_of_attaining
#print axioms bound4
#print axioms joint
#print axioms conjecture_7_1
#print axioms heightPayment
end
end FusibleNumber.TheoremC.HeightBridge
