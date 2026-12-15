module

public import Fusible.LowRows

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
noncomputable section

private theorem capLimit : Limit (25/16) := by
  have h := SE1.runlim_ns (LimFacts.X_facts 0).1
  have ht := (LimFacts.X_facts 0).2.2.2
  change hmax (LimFacts.X 0) = 4 at ht
  change Limit (LimFacts.X 0 + 2 * gapOf (LimFacts.X 0)) at h
  unfold gapOf at h; rw [ht] at h
  norm_num [LimFacts.X] at h; exact h

private theorem runCap {x : ℚ} (hx : IsFusible x) (lt : x < 25/16) : Z x ≤ 25/16 := by
  by_contra! bad
  exact FusibleNumber.Theorem6.run_has_no_limit hx capLimit lt bad

private theorem workingBounds {P v a b : ℚ} {n : ℕ} (r : PairedHigh P v a b n)
    (vlt : v < 25/16) : S P < 41/16 ∧ b < P := by
  have cap := runCap r.window.1 vlt
  have lo : edge v (S v) n ≤ S P := r.window.2.2.2.2.1
  have hi : S P < edge v (S v) (n+1) := r.window.2.2.2.2.2
  rw [edges] at lo hi
  have divle := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
  simp at divle
  have pd : 0 < gapOf v / 2^(n+1) := by positivity [gapOf_pos v]
  have p0 := gapOf_pos P
  have v0 := gapOf_pos v
  have svp : v+1 ≤ S P := by dsimp only [S] at lo ⊢; linarith
  have vp := FusibleNumber.Theorem6.limit_le_pred (FusibleNumber.Theorem6.add_one_limit r.window.1) r.pred.1 svp
  have ha := r.high
  have eq := r.split.value
  dsimp only [Z,S] at cap hi ha eq ⊢
  constructor <;> linarith

private abbrev fixChild (t : ℚ) := Splits.sj (base t) (idx t + 1)

private theorem frameData {P t : ℚ} (ih : IH P) (ht : IsFusible t) (lt : t < P) (h1 : 1 ≤ t) :
    Split t (fixChild t) (T t) ∧ base t ≤ fixChild t ∧ fixChild t < Z (base t) ∧
    base t + 1 - gapOf (base t) ≤ T t ∧ T t < t := by
  have iv := strip_spec h1
  have hr := (ih t ht lt _ _ _ iv).1
  have hs := (Splits.setting_of_iniv iv hr).1
  have eq := (Splits.setting_of_iniv iv hr).2
  have hp := Splits.div_pow_le (A := (1:ℚ)/2^hmax (base t)) (by positivity) (Nat.zero_le (idx t+1))
  simp only [pow_zero,div_one] at hp
  have pp : 0 < (1:ℚ)/2^(hmax (base t)+(idx t+1)) := by positivity
  have d := FusibleNumber.Theorem6.bit_le (show hmax (base t)+1 ≤ hmax (base t)+(idx t+1) by omega)
  change 1/2^(hmax (base t)+(idx t+1)) ≤ gapOf (base t) at d
  have lo := hs.hrlo
  have hi := hs.hrhi
  have fe : fixChild t = Z (base t) - 1/2^(hmax (base t)+(idx t+1)) := Splits.sj_c _ _
  have sv : (fixChild t+T t+1)/2 = t := by rw [fe]; exact eq
  have ge : base t ≤ fixChild t := by dsimp only [fixChild]; rw [Splits.sj_eq]; linarith
  have valid : |fixChild t-T t| < 1 := by
    rw [abs_lt]; dsimp only [Z] at fe; change T t < base t+1 at hi
    change base t+1-1/2^(hmax (base t)+(idx t+1)) ≤ T t at lo
    have small : gapOf (base t) ≤ 1/2 := FusibleNumber.Theorem6.bit_le (by omega : 1 ≤ hmax (base t)+1)
    constructor <;> linarith
  exact ⟨⟨(Splits.sj_fus iv.1 _).1,hr,valid,sv⟩,ge,by linarith,by change _ ≤ T t at lo; linarith,T_lt h1⟩

private theorem wideFrame {P t : ℚ} (ih : IH P) (ht : IsFusible t) (lt : t < P) (h : 7/4 ≤ t) (cap : t < 41/16) :
    Split t (fixChild t) (T t) ∧ 3/4 ≤ fixChild t ∧ fixChild t < 25/16 ∧ 13/8 ≤ T t ∧ T t < t := by
  have h1 : 1 ≤ t := by linarith
  obtain ⟨s,lo,hi,im,il⟩ := frameData ih ht lt h1
  have bs := base_spec h1
  have hf : IsFusible (3/4 : ℚ) := by convert (one_sub (n := 2)) using 1 <;> norm_num
  have b := bs.2.2 (3/4) hf (by linarith)
  have hh : 2 ≤ hmax (base t) := by
    by_contra! sm
    have := FusibleNumber.low_height (fusH_hmax bs.1) (by omega)
    linarith
  have g : gapOf (base t) ≤ 1/8 := FusibleNumber.Theorem6.bit_le (show 3 ≤ hmax (base t)+1 by omega)
  exact ⟨s,b.trans lo,hi.trans_le (runCap bs.1 (by linarith [bs.2.1])),by linarith,il⟩

private theorem successor_attains {q a b : ℚ} (s : Split q a b) (qs : IsSucc q) (ap : 0 < a) :
    max (hmax a) (hmax b)+1 = hmax q := by
  obtain ⟨ha,hb⟩ := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2
  have hp := SE1.hmax_pos s.left ap
  by_contra ne
  have gg := gFuse (Splits.gridF s.left (m := hmax q-2) (by omega)) (Splits.gridF s.right (m := hmax q-2) (by omega))
  rw [s.value, show hmax q-2+1=hmax q-1 by omega] at gg
  exact RunLow32.not_succ_of_grid (q := hmax q-1) (by omega) gg qs

/-- Both canonical images fall in a HIGH split strictly below P, even when a or b is below 2. -/
private theorem wideDescent {P v a b : ℚ} {n : ℕ} (r : PairedHigh P v a b n) (cut : v < 25/16)
    (ih : IH P) (wide : 7/4 ≤ a) : ∃ P' v' a' b' n', PairedHigh P' v' a' b' n' ∧ P' < P ∧ 1 ≤ v' ∧ v' < 25/16 := by
  obtain ⟨cap,bl⟩ := workingBounds r cut
  have pc : P < 41/16 := by dsimp only [S] at cap; linarith [gapOf_pos P]
  have ab := r.ordered
  obtain ⟨sa,fa0,fa1,ta,al⟩ := wideFrame ih r.split.left (ab.trans_lt bl) wide (ab.trans_lt (bl.trans pc))
  obtain ⟨sb,fb0,fb1,tb,bt⟩ := wideFrame ih r.split.right bl (wide.trans ab) (bl.trans pc)
  let C := (fixChild a + fixChild b + 1)/2
  let Q := (T a + T b + 1)/2
  have cf : IsFusible C := IsFusible.fuse _ _ sa.left sb.left (by rw [abs_lt]; constructor <;> linarith)
  have sq : Split Q (T a) (T b) := ⟨sa.right,sb.right,by rw [abs_lt]; constructor <;> linarith,rfl⟩
  have qf : IsFusible Q := IsFusible.fuse _ _ sa.right sb.right sq.valid
  have out : |Q-C| < 1 := by
    have x := abs_lt.mp sa.valid; have y := abs_lt.mp sb.valid
    rw [abs_lt]; dsimp only [Q,C]; constructor <;> linarith
  have e : (Q+C+1)/2 = S P := by dsimp only [Q,C]; linarith [sa.value,sb.value,r.split.value]
  have q2 : 2 ≤ Q := by dsimp only [Q]; linarith
  have sn : IsSucc (S P) := ⟨P,r.pred.1,rfl⟩
  have qs : IsSucc Q := by
    by_contra ns
    exact (R2.limit_fuse_ns qf (by linarith) ns cf out) (e.symm ▸ sn)
  have hh : hmax (S P) = hmax P + 1 := hmax_succ r.pred.1
  obtain ⟨ha,hb⟩ := (Splits.fuse_lb r.split.left r.split.right r.split.valid r.split.value.symm).2
  have dx {t : ℚ} (s : Split t (fixChild t) (T t)) (gt : T t < t) (hm : hmax t ≤ hmax P) (hf : IsFusible t) :
      2*gapOf P ≤ t-T t := by
    have ht := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2.2
    rw [Splits.two_gap]; linarith [gStep (Splits.gridF s.right (m := hmax P) (by omega)) (Splits.gridF hf hm) gt]
  have da := dx sa al (by omega) r.split.left
  have db := dx sb bt (by omega) r.split.right
  have ql : Q < P := by
    have eq : (a+b+1)/2 = P+gapOf P := r.split.value
    dsimp only [Q]; linarith [gapOf_pos P]
  have bs := base_spec (show 1 ≤ Q by linarith)
  have bv := bs.2.2 1 R2.one_fus (by linarith)
  have cv : base Q < 25/16 := by linarith [bs.2.1]
  have z := runCap bs.1 cv
  have iv := strip_spec (show 1 ≤ Q by linarith)
  obtain ⟨P',A,B,hP,pl,iw,ss,ord,hi⟩ := paired_high_split qf (by linarith : 0 < base Q) iv sq
    (by linarith) (by linarith) (successor_attains sq qs (by linarith))
  exact ⟨P',base Q,A,B,idx Q,⟨hP,iw,ss,ord,hi⟩,pl.trans_lt ql,bv,cv⟩

open FusibleNumber.Theorem6 (Word Valid Point value bit)

private theorem succWord {a : ℚ} (hf : IsFusible a) (succ : IsSucc a) (lo : 1 < a) (hi : a < 2) :
    ∃ l w, Valid (l::w) ∧ w.length=l+1 ∧ Point 1 (l::w)=a := by
  let k := hmax a
  have gg := gSub (gAdd (gOne k) (gOne k)) (Splits.gridF hf (show hmax a ≤ k from le_rfl))
  obtain ⟨w,ord,eq,mem⟩ := FusibleNumber.Theorem6.digits_of_grid k 0 (1+1-a) (by simpa using gg) (by linarith) (by norm_num; linarith)
  cases w with
  | nil => simp [value] at eq; linarith
  | cons l w =>
    have hw : Valid (l::w) := ⟨⟨ord,fun i m => (mem i m).1⟩,by simp⟩
    have e : Point 1 (l::w)=a := by unfold Point; rw [eq]; norm_num
    have s := FusibleNumber.Theorem6.level_one_all (l::w) hw
    rw [e] at s
    have k1 := s.1.mp hf
    have k2 : ¬ (l::w).length ≤ l+1 := fun h => (s.2.mpr h).2.2 succ
    change w.length+1 ≤ l+2 at k1
    change ¬w.length+1 ≤ l+1 at k2
    exact ⟨l,w,hw,by omega,e⟩

private theorem shortWord {a : ℚ} (hf : IsFusible a) (succ : IsSucc a) (lo : 1 < a) (hi : a < 7/4) :
    ∃ l w, (l=1 ∨ l=2) ∧ Valid (l::w) ∧ w.length=l+1 ∧ Point 1 (l::w)=a := by
  obtain ⟨l,w,hw,len,e⟩ := succWord hf succ lo (by linarith)
  have lp := hw.1.2 l (by simp)
  have l2 : l ≤ 2 := by
    by_contra! bad
    have t := (FusibleNumber.Theorem6.head_bounds hw.1.1).2
    have ub : bit l ≤ (1:ℚ)/8 := FusibleNumber.Theorem6.bit_le (show 3 ≤ l by omega)
    change 1+1-value (l::w)=a at e
    linarith
  exact ⟨l,w,by omega,hw,len,e⟩

private theorem wordNumerator {w : Word} {K : ℕ} (ord : FusibleNumber.Theorem6.Ordered w)
    (bound : ∀ i ∈ w, i ≤ K) : ∃ M : ℕ, (M:ℚ) = value w * 2^K ∧ pc M = w.length := by
  induction w with
  | nil => exact ⟨0,by simp,pc_zero⟩
  | cons i w rec =>
    obtain ⟨lt,ot⟩ := List.pairwise_cons.mp ord
    obtain ⟨M,e,h⟩ := rec ot (fun j hj => bound _ (by simp [hj]))
    have le := bound i (by simp)
    have pow : (2:ℚ)^K = 2^i * 2^(K-i) := by rw [←pow_add, Nat.add_sub_of_le le]
    have pi : bit i * 2^K = 2^(K-i) := by rw [pow]; dsimp [bit]; field_simp
    have sub := FusibleNumber.Theorem6.value_lt ot lt
    have sm : M < 2^(K-i) := by
      have s := mul_lt_mul_of_pos_right sub (show 0 < (2:ℚ)^K by positivity)
      rw [← e,pi] at s; exact_mod_cast s
    refine ⟨2^(K-i)+M,?_,?_⟩
    · push_cast; rw [e,FusibleNumber.Theorem6.value_cons,add_mul,pi]
    · have c := pc_split (K-i) 1 M sm
      simpa [pc_one,h,Nat.add_comm] using c

private theorem wordSum {x y s : Word} (ox : FusibleNumber.Theorem6.Ordered x)
    (oy : FusibleNumber.Theorem6.Ordered y) (os : FusibleNumber.Theorem6.Ordered s)
    (sum : value x+value y=value s) : s.length ≤ x.length+y.length := by
  let K := (x++y++s).sum
  have bound {i} (h : i ∈ x++y++s) : i ≤ K := List.single_le_sum (fun _ _ => Nat.zero_le _) _ h
  obtain ⟨A,ea,pa⟩ := wordNumerator ox (fun i hi => bound (by simp [hi]))
  obtain ⟨B,eb,pb⟩ := wordNumerator oy (fun i hi => bound (by simp [hi]))
  obtain ⟨C,ec,pc'⟩ := wordNumerator os (fun i hi => bound (by simp [hi]))
  have e : A+B=C := by exact_mod_cast (show (A:ℚ)+(B:ℚ)=(C:ℚ) by rw [ea,eb,ec,←add_mul,sum])
  rw [←pa,←pb,←pc',←e]; exact FusibleNumber.pc_add _ _

private theorem splitSucc {q a b : ℚ} (s : Split q a b) (qs : IsSucc q) (ap : 0 < a) : IsSucc a := by
  by_contra ns
  exact (R2.limit_fuse_ns s.left ap ns s.right s.valid) (s.value.symm ▸ qs)

set_option maxHeartbeats 400000 in
/-- At base 1 the reflected successor is below 2. Its saturated word plus three disjoint
prefx bits outweigh both children together, or its lead lies strictly after the mate's. -/
theorem baseOneHigh {P a b : ℚ} {n : ℕ} (r : PairedHigh P 1 a b n) : False := by
  let u := S P
  let R := partner 1 (S 1) u n
  let k := 3+n
  have sn : IsSucc u := ⟨P,r.pred.1,rfl⟩
  have hf := (succ_eq r.pred.1).1
  have cap := (workingBounds r (by norm_num)).1
  obtain ⟨rf,-⟩ := UpperBands.conj_below_21_8 r.window hf (by linarith)
  have set := (Splits.setting_of_iniv r.window rf).1
  have heq : hmax (1:ℚ) = 2 := R2.hmax_one_eq
  have zl : Z 1 = 5/4 := by dsimp only [Z]; rw [R2.gapOf_one]; norm_num
  have ck : Splits.sj 1 (n+1) = 5/4-bit k := by rw [FusibleNumber.Theorem6.sj_bit]; change Z 1 - bit (hmax 1+(n+1)) = _; rw [zl,heq]; dsimp only [k]; congr 2 <;> omega
  have sum := Splits.split_of_eq r.window rf r.split.value
  rw [ck] at sum; change a+b=5/4-bit k+R at sum
  have az := r.high; rw [zl] at az
  have kr : hmax (1:ℚ)+(n+1)=k := by dsimp only [k]; rw [heq]; omega
  have rl := set.hrlo; rw [kr] at rl
  change 1+1-bit k ≤ R at rl
  have rh : R < 1+1 := set.hrhi
  have bk : bit k ≤ (1:ℚ)/8 := FusibleNumber.Theorem6.bit_le (by dsimp [k]; omega : 3 ≤ k)
  have kp := FusibleNumber.Theorem6.bit_pos k
  have val : |Splits.sj 1 (n+1)-R| < 1 := by rw [ck,abs_lt]; constructor <;> linarith
  have canonical : Split u (Splits.sj 1 (n+1)) R := ⟨(Splits.sj_fus r.window.1 _).1,rf,val,by linarith [r.split.value]⟩
  have rs := splitSucc canonical.swap sn (by linarith)
  have r1 : 1 < R := by linarith
  have r2 : R < 2 := by linarith
  have b2 : b < 2 := by linarith
  have ab := r.ordered
  obtain ⟨i,x,hx,nx,ex⟩ := succWord r.split.left (splitSucc r.split sn (by linarith)) (by linarith) (by linarith)
  obtain ⟨j,y,hy,ny,ey⟩ := succWord r.split.right (splitSucc r.split.swap sn (by linarith)) (by linarith) b2
  obtain ⟨p,d,hd,nd,ed⟩ := succWord rf rs r1 r2
  change 1+1-value (i::x)=a at ex
  change 1+1-value (j::y)=b at ey
  change 1+1-value (p::d)=R at ed
  have xd := FusibleNumber.Theorem6.head_bounds hx.1.1
  have yd := FusibleNumber.Theorem6.head_bounds hy.1.1
  have dd := FusibleNumber.Theorem6.head_bounds hd.1.1
  have after : k < p := by
    by_contra! bad
    have pe := FusibleNumber.Theorem6.bit_le bad
    have nz : 0 < value d := FusibleNumber.Theorem6.value_pos (by intro e; simp [e] at nd)
    have de := FusibleNumber.Theorem6.value_cons p d
    linarith
  have ord : FusibleNumber.Theorem6.Ordered (1::2::k::p::d) := by
    have op := List.pairwise_cons.mp hd.1.1
    change List.Pairwise (· < ·) _
    have k3 : 3 ≤ k := by dsimp [k]; omega
    simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp]
    exact ⟨⟨by omega,by omega,by omega,fun a h => by have := op.1 a h; omega⟩,
      ⟨by omega,by omega,fun a h => by have := op.1 a h; omega⟩,
      ⟨by omega,fun a h => by have := op.1 a h; omega⟩,op⟩
  have es : value (i::x)+value (j::y)=value (1::2::k::p::d) := by
    rw [FusibleNumber.Theorem6.value_cons 1,FusibleNumber.Theorem6.value_cons 2,FusibleNumber.Theorem6.value_cons k]
    have e1 : bit 1 = (1:ℚ)/2 := by norm_num
    have e2 : bit 2 = (1:ℚ)/4 := by norm_num
    rw [e1,e2]; linarith
  have count := wordSum hx.1.1 hy.1.1 ord es
  simp only [List.length_cons] at count
  have pos := hx.1.2 i (by simp)
  have earlier {J : ℕ} (h : bit J < value (j::y)) : j ≤ J := by
    by_contra! bad
    have up := FusibleNumber.Theorem6.bit_le (show J+1 ≤ j by omega)
    rw [FusibleNumber.Theorem6.bit_succ] at up; linarith [yd.2]
  by_cases li : i = 1
  · have jj := earlier (J := k) (by linarith)
    omega
  · have ub := FusibleNumber.Theorem6.bit_le (show 2 ≤ i by omega)
    have tiny : bit i ≤ (1:ℚ)/4 := ub
    have jj := earlier (J := 2) (by change (1:ℚ)/4 < _; linarith [xd.2])
    have ii := (show i ≤ 2 by
      by_contra! bad
      have tiny' : bit i ≤ (1:ℚ)/8 := FusibleNumber.Theorem6.bit_le (show 3 ≤ i by omega)
      linarith [xd.2])
    dsimp only [k] at after; omega

section Quarter
open FusibleNumber.Theorem6 (Ordered head_bounds value_lt value_cons bit_le bit_pos exact_exit Cut)

/-- The necessary half of the 9/4 digit test. The checkpoint f is the p-th bit.
The output also exposes its coarse prefx; one may count that prefx without any carries assumption. -/
private theorem quarterBudget {u : ℚ} (us : IsSucc u) (lo : 17/8 < u) (hi : u < 9/4) :
    ∃ (w pre post : Word) (p f : ℕ), Ordered w ∧ value w=9/4-u ∧ 4 ≤ p ∧
      w=pre++post ∧ pre.length=p ∧ (∀ i ∈ pre, i ≤ f) ∧ (∀ i ∈ pre, p ≤ i) ∧
      (∀ i ∈ post, f < i) ∧ f+3 ≤ w.length ∧ bit p ≤ value w := by
  have uf : IsFusible u := by obtain ⟨q,hq,e⟩ := us; rw [e]; exact (succ_eq hq).1
  let K := hmax u+2
  have gg := gSub (gUp (show EnxLimit.Grid (9/4 : ℚ) 2 from ⟨9,by norm_num⟩) (show 2 ≤ K by dsimp [K]; omega))
    (Splits.gridF uf (show hmax u ≤ K by dsimp [K]; omega))
  obtain ⟨w,ord,val,mem⟩ := FusibleNumber.Theorem6.digits_of_grid K 0 (9/4-u) (by simpa using gg) (by linarith) (by norm_num; linarith)
  cases w with
  | nil => simp at val; linarith
  | cons p t =>
    have lead := (head_bounds ord).1
    have p4 : 4 ≤ p := by
      by_contra! bad
      have h : (1:ℚ)/8 ≤ bit p := bit_le (show p ≤ 3 by omega)
      linarith
    have oo := List.pairwise_cons.mp ord
    have ow : Ordered (1::2::p::t) := by
      change List.Pairwise (· < ·) _
      simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp]
      exact ⟨⟨by omega,by omega,fun i h => by have := oo.1 i h; omega⟩,⟨by omega,fun i h => by have := oo.1 i h; omega⟩,oo⟩
    have valid : Valid (1::2::p::t) := ⟨⟨ow,by intro i hi; simp only [List.mem_cons] at hi; rcases hi with h|h|h; omega; omega; exact (mem i (List.mem_cons.mpr h)).1⟩,by simp⟩
    have eu : Point 2 (1::2::p::t)=u := by
      change (2:ℚ)+1-(1/2+(1/4+value (p::t)))=u; linarith
    have l1 : FusibleNumber.Theorem6.Limit 1 := by simpa using FusibleNumber.Theorem6.add_one_limit IsFusible.zero
    have hz : FusibleNumber.Theorem6.Z 1 = 5/4 := by unfold FusibleNumber.Theorem6.Z; rw [R2.gapOf_one]; norm_num
    let c : Cut 2 (1::2::p::t) := {
      W := 1, pre := [1,2], tail := p::t, runStart := l1, lower := by norm_num,
      upper := by rw [hz]; norm_num, split := rfl, prefixValue := by rw [hz]; norm_num [value],
      prefixGrid := by intro i hi; rw [R2.hmax_one_eq]; simp at hi; omega,
      last := by rw [R2.hmax_one_eq]; rfl, tailFine := by intro i hi; rw [R2.hmax_one_eq]; rcases List.mem_cons.mp hi with rfl|ht; omega; have := oo.1 i ht; omega,
      tailNonempty := by simp }
    have hc : hmax c.W = 2 := R2.hmax_one_eq
    have ne : ¬ IsFusible (Point 2 (1::2::p::t)-1) := by
      rw [eu]; intro h; have l := FusibleNumber.Theorem6.add_one_limit h
      rw [sub_add_cancel] at l; exact l.2.2 us
    have tl := FusibleNumber.Theorem6.cut_tail_two c ne
    change 2 ≤ t.length+1 at tl
    have more : p-hmax c.W < t.length := by
      by_contra! bad
      obtain ⟨q,walk,_,lim⟩ := FusibleNumber.Theorem6.block_stops c (show c.tail=p::t from rfl) ord (by intro e; simp [e] at tl) bad
      exact ((eu ▸ walk.inverse_limit lim : Limit u).2.2) us
    obtain ⟨M,out,_,_,vo,_,output,walk⟩ := exact_exit (by decide : 2 ≤ 2) valid.1 c rfl more
    rcases output with ⟨_,rfl,rfl⟩ | ⟨bad,_⟩
    swap
    · change (2:ℚ)-1 < 1 at bad; norm_num at bad
    let s := p-hmax c.W
    have dropeq := List.take_append_drop s t
    cases e : t.drop s with
    | nil => have := congrArg List.length e; simp at this; dsimp only [s] at this; omega
    | cons f r =>
      rw [e] at dropeq
      have os : Ordered (t.take s ++ f::r) := dropeq.symm ▸ oo.2
      have parts := List.pairwise_append.mp os
      have src : ¬ FusibleNumber.Theorem6.Limit (Point 1 (FusibleNumber.Theorem6.survivor s t)) := by
        intro h; exact (eu ▸ walk.inverse_limit h : Limit u).2.2 us
      have lim := (FusibleNumber.Theorem6.level_one_all _ vo).2
      change ¬ FusibleNumber.Theorem6.Limit (Point 1 (FusibleNumber.Theorem6.survivor s t)) at src
      have notShort := mt lim.mpr src
      change ¬ (FusibleNumber.Theorem6.survivor s t).length ≤ FusibleNumber.Theorem6.startBit (FusibleNumber.Theorem6.survivor s t)+1 at notShort
      simp [FusibleNumber.Theorem6.survivor,e,FusibleNumber.Theorem6.startBit] at notShort
      have prelen : (t.take s).length=s := by rw [List.length_take,Nat.min_eq_left more.le]
      have lens := congrArg List.length dropeq
      simp only [List.length_append,List.length_cons,prelen] at lens
      have pf := oo.1 f (by rw [←dropeq]; simp)
      have hs : s=p-2 := by dsimp only [s]; rw [hc]
      let pre := p :: (t.take s ++ [f])
      refine ⟨p::t,pre,r,p,f,ord,val,p4,?_,?_,?_,?_,(List.pairwise_cons.mp parts.2.1).1,?_,lead⟩
      · dsimp only [pre]; simp [List.append_assoc,dropeq]
      · simp [pre,prelen]; omega
      · intro i hi; simp [pre] at hi
        rcases hi with h|h|h; omega; exact (parts.2.2 i h f (by simp)).le; omega
      · intro i hi; simp [pre] at hi
        rcases hi with h|h|h; omega; exact (oo.1 _ (List.mem_of_mem_take h)).le; omega
      · simp; omega

private theorem halfWord (w : Word) : value (w.map (·+1)) = value w/2 := by
  induction w with
  | nil => simp
  | cons i w ih => rw [List.map_cons,value_cons,value_cons,ih,FusibleNumber.Theorem6.bit_succ]; ring

/-- Counting after truncation: an addend below two grid units contributes at most
one bit to the coarse prefx, since even a rounded increment of two has weight one. -/
private theorem smallAdd {x pre post : Word} {f : ℕ} {B : ℚ} (ox : Ordered x) (op : Ordered pre) (ot : Ordered post)
    (cp : ∀ i ∈ pre, i ≤ f) (ft : ∀ i ∈ post, f < i) (eq : value x+B=value pre+value post)
    (b0 : 0 ≤ B) (bh : B < 2*bit f) : pre.length ≤ x.length+1 := by
  let co := x.filter (· ≤ f)
  let fi := x.filter (f < ·)
  have split (w : Word) : value (w.filter (· ≤ f))+value (w.filter (f < ·))=value w := by
    induction w with
    | nil => simp
    | cons i w ih => by_cases h : i ≤ f <;> simp [List.filter_cons,h,show (f<i) = (¬i≤f) by simp,ih,add_assoc,add_left_comm] at * <;> linarith
  have oco : Ordered co := ox.filter _
  have ofi : Ordered fi := ox.filter _
  have fv := value_lt ofi (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  have ft' := value_lt ot ft
  obtain ⟨A,ea,pa⟩ := wordNumerator oco (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  obtain ⟨M,em,pm⟩ := wordNumerator op cp
  have scale : bit f * (2:ℚ)^f = 1 := by dsimp [bit]; field_simp
  have v := split x; change value co+value fi=value x at v
  have px := FusibleNumber.Theorem6.value_nonneg fi; have pt := FusibleNumber.Theorem6.value_nonneg post
  have h₁ : value co-bit f < value pre := by linarith
  have h₂ : value pre < value co+3*bit f := by linarith
  have h1 := mul_lt_mul_of_pos_right h₁ (show 0 < (2:ℚ)^f by positivity)
  have h2 := mul_lt_mul_of_pos_right h₂ (show 0 < (2:ℚ)^f by positivity)
  rw [sub_mul,←ea,←em,scale] at h1
  rw [add_mul,mul_assoc,←ea,←em,scale] at h2
  have h1' : A < M+1 := by exact_mod_cast (show (A:ℚ)<M+1 by linarith)
  have h2' : M < A+3 := by exact_mod_cast (show (M:ℚ)<A+3 by linarith)
  have l : co.length ≤ x.length := List.length_filter_le ..
  have hpc : pc M ≤ pc A+1 := by
    have cases : M=A ∨ M=A+1 ∨ M=A+2 := by omega
    have p2 : pc 2=1 := by decide
    rcases cases with rfl|rfl|rfl; omega; simpa [pc_one] using FusibleNumber.pc_add A 1; simpa [p2] using FusibleNumber.pc_add A 2
  omega

theorem firstRunDoubleLower {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n)
    (v1 : 1 < v) (uhi : S P < 9/4) (b2 : b < 2) : False := by
  let u := S P
  have sn : IsSucc u := ⟨P,row.pred.1,rfl⟩
  have lo : edge v (S v) n ≤ u := row.window.2.2.2.2.1
  rw [edges] at lo
  have m := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n); simp at m
  have ul : v+1 ≤ u := by dsimp only [S] at lo; linarith
  have v9 : 9/8 ≤ v := by
    by_contra! sm
    apply (succ_eq R2.one_fus).2 v row.window.1
    refine ⟨v1,?_⟩; change v < 1+gapOf 1; rw [R2.gapOf_one]; linarith
  have uf : IsFusible (9/8:ℚ) := by convert (succ_eq R2.one_fus).1 using 1; change (9:ℚ)/8=1+gapOf 1; rw [R2.gapOf_one]; norm_num
  have ul' : 17/8 < u := by
    apply lt_of_le_of_ne (by linarith)
    intro e; have lim := FusibleNumber.Theorem6.add_one_limit uf
    have eq : (9:ℚ)/8+1=u := by linarith
    exact lim.2.2 (eq ▸ sn)
  obtain ⟨w,pre,post,p,f,ord,ew,lp,cut,len,co,pl,fi,hf,lead⟩ := quarterBudget sn ul' uhi
  have prO := List.pairwise_append.mp (cut ▸ ord : Ordered (pre++post))
  have far : p+3 ≤ f := by
    match pre with
    | x::y::z::t::tl =>
      have h := List.pairwise_cons.mp prO.1
      have h' := List.pairwise_cons.mp h.2
      have h'' := List.pairwise_cons.mp h'.2
      have := h.1 y (by simp); have := h'.1 z (by simp); have := h''.1 t (by simp)
      have := pl x (by simp); have := co t (by simp); omega
    | [] | [_] | [_,_] | [_,_,_] => simp at len; omega
  have ze := row.high; dsimp only [Z] at ze
  have a1 : 1 < a := by linarith [gapOf_pos v]
  have ab := row.ordered
  have eq : (a+b+1)/2 = u := row.split.value
  obtain ⟨i,x,ic,hx,nx,ex⟩ := shortWord row.split.left (splitSucc row.split sn (by linarith)) a1 (by linarith)
  obtain ⟨j,y,hy,ny,ey⟩ := succWord row.split.right (splitSucc row.split.swap sn (by linarith)) (by linarith) b2
  change 1+1-value (i::x)=a at ex
  change 1+1-value (j::y)=b at ey
  let X := x.map (·+1)
  let Y := (j::y).map (·+1)
  have ox : Ordered X := List.pairwise_map.mpr ((List.pairwise_cons.mp hx.1.1).2.imp (fun h => Nat.succ_lt_succ h))
  have oy : Ordered Y := List.pairwise_map.mpr (hy.1.1.imp (fun h => Nat.succ_lt_succ h))
  have xe : value X = value x / 2 := halfWord x
  have ye : value Y = value (j::y) / 2 := halfWord _
  have yl : Y.length=j+2 := by simp [Y,ny]
  have xr := value_cons i x
  have yh := head_bounds hy.1.1
  have yp := FusibleNumber.Theorem6.value_nonneg Y
  rcases ic with rfl|rfl
  · have bi : bit 1=(1:ℚ)/2 := by norm_num
    have sum : value X + value Y=value w := by rw [xe,ye,ew]; rw [xr,bi] at ex; linarith only [ex,ey,eq]
    have sz := wordSum ox oy ord sum
    have xl : X.length=2 := by simp [X,nx]
    have fj : f ≤ j+1 := by omega
    have bound : value Y < 2*bit f := by
      have h := bit_le fj; rw [FusibleNumber.Theorem6.bit_succ] at h; linarith [yh.2]
    rw [cut,FusibleNumber.Theorem6.value_append] at sum
    have := smallAdd ox prO.1 prO.2.1 co fi sum yp bound
    omega
  · have bi : bit 2=(1:ℚ)/4 := by norm_num
    have bh := (head_bounds hx.1.1).2
    have lower : j < p := by
      by_contra! hn
      have h := bit_le hn
      rw [bi] at bh; linarith only [yh.2,bh,h,lead,ew,ex,ey,eq]
    have coarse : Ordered (2::w) := List.pairwise_cons.mpr ⟨by
      intro i hi; rw [cut] at hi; rcases List.mem_append.mp hi with h|h
      · have := pl i h; omega
      · have := fi i h; omega,ord⟩
    have ox' : Ordered ((2::x).map (·+1)) := List.pairwise_map.mpr (hx.1.1.imp (fun h => Nat.succ_lt_succ h))
    have sum : value ((2::x).map (·+1))+value Y=value (2::w) := by rw [halfWord,value_cons 2 w,bi]; linarith
    have sz := wordSum ox' oy coarse sum
    simp only [List.length_cons,List.length_map] at sz
    omega

private theorem secondBudget {u : ℚ} (us : IsSucc u) (lo : 9/4 < u) (hi : u < 19/8) :
    ∃ (w pre post : Word) (f : ℕ), Ordered w ∧ value w=19/8-u ∧ w=pre++post ∧
      5 ≤ pre.length ∧ (∀ i ∈ pre, i ≤ f) ∧ (∀ i ∈ post, f < i) ∧ f+4 ≤ w.length := by
  have uf : IsFusible u := by obtain ⟨q,hq,e⟩ := us; rw [e]; exact (succ_eq hq).1
  let K := hmax u+3
  have gg := gSub (gUp (show EnxLimit.Grid (19/8 : ℚ) 3 from ⟨19,by norm_num⟩) (show 3 ≤ K by dsimp [K]; omega))
    (Splits.gridF uf (show hmax u ≤ K by dsimp [K]; omega))
  obtain ⟨w,ord,val,mem⟩ := FusibleNumber.Theorem6.digits_of_grid K 0 (19/8-u) (by simpa using gg) (by linarith) (by norm_num; linarith)
  cases w with
  | nil => simp at val; linarith
  | cons p t =>
    have lead := (head_bounds ord).1
    have p4 : 4 ≤ p := by by_contra! bad; have h : (1:ℚ)/8 ≤ bit p := bit_le (show p ≤ 3 by omega); linarith
    have oo := List.pairwise_cons.mp ord
    have eu : Point 2 (1::3::p::t)=u := by change (2:ℚ)+1-(1/2+(1/8+value (p::t)))=u; linarith
    have ly := LimFacts.Y_facts 1
    have hY : LimFacts.Y 1=5/4 := by norm_num [LimFacts.Y]
    rw [hY] at ly
    have l1 : FusibleNumber.Theorem6.Limit (5/4) := ⟨ly.1,ly.2.1,ly.2.2.1⟩
    have hh : hmax (5/4:ℚ)=3 := ly.2.2.2
    have hz : FusibleNumber.Theorem6.Z (5/4) = 11/8 := by unfold FusibleNumber.Theorem6.Z gapOf; rw [hh]; norm_num
    let c : Cut 2 (1::3::p::t) := {
      W := 5/4, pre := [1,3], tail := p::t, runStart := l1, lower := by norm_num,
      upper := by rw [hz]; norm_num, split := rfl, prefixValue := by rw [hz]; norm_num [value],
      prefixGrid := by intro i hi; rw [hh]; simp at hi; omega, last := by rw [hh]; rfl,
      tailFine := by intro i hi; rw [hh]; rcases List.mem_cons.mp hi with rfl|ht; omega; have := oo.1 i ht; omega,
      tailNonempty := by simp }
    have hc : hmax c.W = 3 := hh
    have ne : ¬ IsFusible (Point 2 (1::3::p::t)-1) := by
      rw [eu]; intro h; have l := FusibleNumber.Theorem6.add_one_limit h; rw [sub_add_cancel] at l; exact l.2.2 us
    have tl := FusibleNumber.Theorem6.cut_tail_two c ne
    change 2 ≤ t.length+1 at tl
    have more : p-hmax c.W < t.length := by
      by_contra! bad
      obtain ⟨q,walk,_,lim⟩ := FusibleNumber.Theorem6.block_stops c (show c.tail=p::t from rfl) ord (by intro e; simp [e] at tl) bad
      exact ((eu ▸ walk.inverse_limit lim : Limit u).2.2) us
    let s := p-hmax c.W
    let raw := FusibleNumber.Theorem6.survivor s t
    let U : ℚ := 9/4-value raw
    have walk := FusibleNumber.Theorem6.block_exits c (show c.tail=p::t from rfl) ord more
    have same : c.W+1-value raw=U := by dsimp only [c,U]; ring
    change FusibleNumber.Theorem6.Walk s (Point 2 (1::3::p::t)) (c.W+1-value raw) at walk
    rw [same,eu] at walk
    have ors := FusibleNumber.Theorem6.ordered_survivor ord (show s ≤ p by dsimp [s]; omega)
    have rawO : Ordered raw := (List.pairwise_cons.mp ors.1).2
    have rfine : ∀ i ∈ raw, 3 < i := by intro i hi; have := ors.2 i hi; dsimp only [s] at this; omega
    have rawLo := value_lt rawO rfine
    have rn : raw.length=t.length-s := by simp [raw,FusibleNumber.Theorem6.survivor]
    have rawPos := FusibleNumber.Theorem6.value_pos (w := raw) (by intro e; simp [e] at rn; dsimp only [s] at rn; omega)
    have Ulo : 17/8 < U := by change value raw < (1:ℚ)/8 at rawLo; dsimp only [U]; linarith
    have Uhi : U < 9/4 := by dsimp only [U]; linarith
    have ihu : IH (21/8) := fun q fq lt x y n iv => UpperBands.conj_below_21_8 iv fq lt
    have su : IsSucc U := by
      by_contra h; exact (walk.inverse_limit ⟨(walk.forward ihu (by linarith) uf).1,by linarith,h⟩).2.2 us
    obtain ⟨w',a,b,p',f,ow,ev,p4',cut,al,co,pl,fi,last,_⟩ := quarterBudget su Ulo Uhi
    have eqw : raw=w' := FusibleNumber.Theorem6.value_injective rawO ow (by dsimp only [U] at ev; linarith)
    rw [←eqw,rn] at last
    have split := eqw.trans cut
    let up := fun (z : Word) => z.map (·+s)
    have eqUp : t.drop s=up a ++ up b := by
      have H := congrArg up split
      change ((t.drop s).map (·-s)).map (·+s) = (a++b).map (·+s) at H
      rw [List.map_map,List.map_append] at H
      convert H using 1
      conv_lhs => rw [← List.map_id (l := t.drop s)]
      apply List.map_congr_left; intro i hi; have := oo.1 i (List.mem_of_mem_drop hi); dsimp only [s]; simp; omega
    let prefx := p :: (t.take s ++ up a)
    have total : p::t=prefx++up b := by
      dsimp only [prefx]; simp only [List.cons_append,List.append_assoc,List.cons.injEq,true_and,←eqUp,List.take_append_drop]
    have plen : (t.take s).length=s := by rw [List.length_take,Nat.min_eq_left more.le]
    have kbig : 3 < f := by
      have ne : a ≠ [] := by intro e; simp [e] at al; omega
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil a ne
      have := co z hz; have := pl z hz; omega
    have rawlen := congrArg List.length split
    simp only [List.length_append,rn] at rawlen
    have wl : w'.length = t.length - s := by rw [← eqw]; exact rn
    have last' : f+3 ≤ t.length - s := by first | exact last | (rw [← wl]; exact last)
    have ms : s < t.length := more
    refine ⟨p::t,prefx,up b,f+s,ord,val,total,by simp [prefx,up,plen,al]; omega,?_,?_,by simp only [List.length_cons]; omega⟩
    · intro i hi; simp only [prefx,List.mem_cons,List.mem_append] at hi
      rcases hi with rfl|hi|hi
      · dsimp only [s]; omega
      · have an : a ≠ [] := by intro e; simp [e] at al; omega
        obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil a an
        have hz' : z+s ∈ t.drop s := by rw [eqUp]; apply List.mem_append_left; exact List.mem_map.mpr ⟨z,hz,rfl⟩
        have os : Ordered (t.take s ++ t.drop s) := by rw [List.take_append_drop]; exact oo.2
        have := (List.pairwise_append.mp os).2.2 i hi _ hz'; have := co z hz; omega
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi; have := co z hz; omega
    · intro i hi; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi; have := fi z hz; omega

/-- All remaining two-lower configurations; larger smaller operands are already paid by descent. -/
theorem shortDoubleLower {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n)
    (v1 : 1 < v) (a7 : a < 7/4) (b2 : b < 2) : False := by
  by_cases h : S P < 9/4
  · exact firstRunDoubleLower row v1 h b2
  have sn : IsSucc (S P) := ⟨P,row.pred.1,rfl⟩
  have ly := LimFacts.Y_facts 1
  have hY : LimFacts.Y 1=5/4 := by norm_num [LimFacts.Y]
  rw [hY] at ly
  have lg := FusibleNumber.Theorem6.add_one_limit ly.1
  have nine : 9/4 < S P := by
    apply lt_of_le_of_ne (le_of_not_gt h); intro e
    exact lg.2.2 (show IsSucc ((5:ℚ)/4+1) by rwa [show (5:ℚ)/4+1=9/4 by norm_num,e])
  have eq := row.split.value
  have a1 : 1 < a := by linarith
  obtain ⟨w,pre,post,f,ord,val,cut,len,co,fi,last⟩ := secondBudget sn nine (by linarith)
  obtain ⟨i,x,ic,hx,nx,ex⟩ := shortWord row.split.left (splitSucc row.split sn (by linarith)) a1 a7
  obtain ⟨j,y,hy,ny,ey⟩ := succWord row.split.right (splitSucc row.split.swap sn (by linarith [row.ordered])) (by linarith [row.ordered]) b2
  change 1+1-value (i::x)=a at ex
  change 1+1-value (j::y)=b at ey
  have lead := (head_bounds hx.1.1).1
  rcases ic with rfl|rfl
  · have bi : bit 1=(1:ℚ)/2 := by norm_num
    rw [bi] at lead; linarith
  have ox : Ordered (x.map (·+1)) := List.pairwise_map.mpr ((List.pairwise_cons.mp hx.1.1).2.imp (fun h => Nat.succ_lt_succ h))
  have oy : Ordered ((j::y).map (·+1)) := List.pairwise_map.mpr (hy.1.1.imp (fun h => Nat.succ_lt_succ h))
  have sum : value (x.map (·+1))+value ((j::y).map (·+1))=value w := by
    rw [halfWord,halfWord,val]; rw [value_cons,show bit 2=(1:ℚ)/4 by norm_num] at ex; linarith only [ex,ey,eq]
  have sz := wordSum ox oy ord sum
  simp only [List.length_map,List.length_cons] at sz
  have fj : f ≤ j+1 := by omega
  have h := bit_le fj; rw [FusibleNumber.Theorem6.bit_succ] at h
  have bound : value ((j::y).map (·+1)) < 2*bit f := by rw [halfWord]; linarith [(head_bounds hy.1.1).2]
  have prO := List.pairwise_append.mp (cut ▸ ord : Ordered (pre++post))
  rw [cut,FusibleNumber.Theorem6.value_append] at sum
  have := smallAdd ox prO.1 prO.2.1 co fi sum (FusibleNumber.Theorem6.value_nonneg _) bound
  simp only [List.length_map] at this; omega

end Quarter

/-- The one remaining row: HIGH at a base strictly above 1 with the smaller operand below 7/4
and the larger at least 2 (bands s ≥ 1 and bands with b ≥ 2).
Smaller rows of the same kind may be assumed (`below`). -/
def StrictStarMixedRows : Prop := ∀ P v a b n, PairedHigh P v a b n → 1 < v → v < 25/16 →
  Z v < a → a < 7/4 → 2 ≤ b → b < P → IH P →
  (∀ P' v' a' b' n', PairedHigh P' v' a' b' n' → P' < P → 1 ≤ v' → v' < 25/16 → False) → False

/-- StrictStarLowRows from the mixed row alone: base 1, both operands below 2, and the
wide descent (a ≥ 7/4) are proved here. -/
theorem StrictStarLowRows_of_mixed (mixed : StrictStarMixedRows) : StrictStarLowRows := by
  suffices allRows : ∀ p : {p : ℚ // IsFusible p}, ∀ v a b n, PairedHigh p.val v a b n → 1 ≤ v → v < 25/16 → False by
    intro P v a b n row vl vh _
    exact allRows ⟨P,row.pred.1⟩ v a b n row vl vh
  intro p
  induction p using wellFounded_lt.induction with
  | h p rec =>
    intro v a b n row vl vh
    obtain ⟨cap,bl⟩ := workingBounds row vh
    have pc : p.val < 41/16 := by dsimp only [S] at cap; linarith [gapOf_pos p.val]
    have ih : IH p.val := fun t ht lt x y n iv => UpperBands.conj_below_21_8 iv ht (by linarith)
    by_cases wide : 7/4 ≤ a
    · obtain ⟨P',v',a',b',n',r,lt,l,h⟩ := wideDescent row vh ih wide
      exact rec ⟨P',r.pred.1⟩ lt v' a' b' n' r l h
    rcases eq_or_lt_of_le vl with e | v1
    · subst e; exact baseOneHigh row
    by_cases b2 : b < 2
    · exact shortDoubleLower row v1 (lt_of_not_ge wide) b2
    have zv := SE1.runlim_ns row.window.1
    have sn : IsSucc (S p.val) := ⟨p.val,p.property,rfl⟩
    have h0 : 0 < a := by have h := row.high; dsimp only [Z] at h; linarith [gapOf_pos v]
    have sa : IsSucc a := splitSucc row.split sn h0
    have zlt : Z v < a := lt_of_le_of_ne row.high (fun eq => zv.2.2 (by change IsSucc (Z v); rw [eq]; exact sa))
    exact mixed p.val v a b n row v1 vh zlt (lt_of_not_ge wide) (le_of_not_gt b2) bl ih
      (fun P' v' a' b' n' r lt l h => rec ⟨P',r.pred.1⟩ lt v' a' b' n' r l h)

#print axioms baseOneHigh
#print axioms shortDoubleLower
#print axioms StrictStarLowRows_of_mixed
end
end FusibleNumber.TheoremC.HeightBridge
