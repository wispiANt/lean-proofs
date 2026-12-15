module
public import Fusible.CRun

@[expose] public section
namespace FusibleNumber.TheoremC
open GapA2 Cell
noncomputable section

def Bottom (q : ℚ) := ∃ x y n, InIv x y q n ∧ q = edge x y n
def Clean (v : ℚ) := ∀ i<depth v, ¬ Bottom (orbit i v)
namespace StrictProof
open EnxLimit Splits

def tick (m : ℕ) : ℚ := 1/2^m
theorem pos (m : ℕ) : 0<tick m := by unfold tick; positivity
theorem half (m : ℕ) : tick (m+1)=tick m/2 := by unfold tick; rw [pow_succ]; ring
private theorem small {ε : ℚ} (ep : 0<ε) : ∃ K, ∀ m≥K, tick m<ε := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one ep (show (1:ℚ)/2<1 by norm_num)
  rw [one_div_pow] at hk
  exact ⟨k,fun m hm => (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hm)).trans_lt hk⟩

private theorem grid2 {v : ℚ} {m : ℕ} (g : EnxLimit.Grid v (m+1)) : EnxLimit.Grid (2*v) m := by
  obtain ⟨z,eq⟩ := g; exact ⟨z,by rw [eq,pow_succ]; ring⟩

/-- An interior point on a grid stays in the same strip on moving one unit
left, and the unit doubles at the next point. No membership needed. -/
theorem stripTick {v : ℚ} (v2 : 2≤v) (nb : ¬Bottom v) {m : ℕ} (g : EnxLimit.Grid v m) :
    hmax (base v)+1+idx v + 1 < m ∧ 2≤v-tick m ∧ EnxLimit.Grid (T v) (m-1) ∧
    T (v-tick m)=T v-tick (m-1) := by
  let x := base v
  let n := idx v
  let y := x+gapOf x
  let k := hmax x+1+n
  let L := edge x y n
  have iv : InIv x y v n := strip_spec (by linarith)
  have gp := gapOf_pos x
  have hw : (y-x)/2^n=tick k := by dsimp [y,k,tick,gapOf]; rw [add_sub_cancel_left,pow_add]; ring
  have eL : L=y+1-tick k := by unfold L edge; rw [hw]
  have slip : L<v := lt_of_le_of_ne iv.2.2.2.2.1 (fun e => nb ⟨x,y,n,iv,e.symm⟩)
  have eU : edge x y (n+1)=L+tick k/2 := by unfold edge; rw [pow_succ,←div_div,hw,eL]; ring
  have top := iv.2.2.2.2.2; change v<edge x y (n+1) at top
  rw [eU] at top
  have gx := gridF iv.1 (show hmax x ≤ k by dsimp [k]; omega)
  have gy : EnxLimit.Grid y k := gAdd gx (gPow _ _ (show hmax x+1≤k by dsimp [k]; omega))
  have gL : EnxLimit.Grid L k := eL ▸ gSub (gAdd gy (gOne k)) (gPow k k le_rfl)
  have km : k+1<m := by
    by_contra! bad
    have := gStep (gUp gL (Nat.le_succ k)) (gUp g bad) slip
    change L+tick (k+1)≤v at this; rw [half] at this; linarith
  have lo := gStep (gUp gL (by omega : k≤m)) g slip
  have iv' : InIv x y (v-tick m) n := ⟨iv.1,iv.2.1,iv.2.2.1,iv.2.2.2.1,by change L≤v-tick m; change L+tick m≤v at lo; linarith,
    (sub_lt_self _ (pos m)).trans iv.2.2.2.2.2⟩
  have bs := base_spec (show 1≤v by linarith)
  have x1 : 1≤x := bs.2.2 _ R2.one_fus (by linarith)
  have ulo : x+1≤L := by
    have wh := div_le_self (by linarith [iv.2.2.1] : 0≤y-x) (one_le_pow₀ (by norm_num : (1:ℚ)≤2) (n:=n)); rw [hw] at wh; linarith
  have mp : m=m-1+1 := by omega
  have g2 := grid2 (m:=m-1) (mp ▸ g)
  have c := sj_fus iv.1 (n+1)
  have gc := gridF c.1 (show hmax (sj x (n+1))≤m-1 by rw [c.2]; dsimp [k] at km; omega)
  have refEq : T v = 2*v-1-sj x (n+1) := by
    rw [T_eq iv,partner,sj_c,show hmax x+(n+1)=k by dsimp [k]; omega]; change _=2*v-1-(x+2*gapOf x-tick k)
    rw [←hw]; dsimp only [y]; ring
  have lb : L ≤ v-tick m := iv'.2.2.2.2.1
  refine ⟨km,by linarith,refEq ▸ gSub (gSub g2 (gOne _)) gc,?_⟩
  have tx : tick m=tick (m-1)/2 := by conv_lhs => rw [mp,half]
  rw [T_eq iv',T_eq iv,partner,partner]; linarith

private theorem next {q v : ℚ} (ih : IH q) (hv : IsFusible v) (lt : v<q) (v2 : 2≤v) :
    IsFusible (T v) ∧ T v<v ∧ depth v=depth (T v)+1 ∧ 0<T v := by
  have v1 : 1≤v := by linarith
  have iv := strip_spec v1
  have hf := (ih _ hv lt _ _ _ iv).1
  change IsFusible (T v) at hf
  have tl := T_lt v1
  exact ⟨hf,tl,depth_step v2 (smaller_orbit ih _ hf (tl.trans lt)).1,((setting_of_iniv iv hf).1).rpos⟩

theorem cleanStep {v : ℚ} (d : depth v=depth (T v)+1) : Clean v ↔ ¬Bottom v ∧ Clean (T v) := by
  constructor
  · intro c; exact ⟨c 0 (by omega),fun i hi => c (i+1) (by omega)⟩
  · rintro ⟨h,c⟩ (_|i) hi
    · exact h
    · exact c i (by omega)

theorem stable {q : ℚ} (ih : IH q) (D : ℕ) : ∀ {v}, depth v=D → IsFusible v → v<q → Clean v →
    ∀ m, EnxLimit.Grid v m → Reaches (v-tick m) ∧ depth (v-tick m)=depth v := by
  induction D using Nat.strong_induction_on with
  | _ D rec =>
    intro v dv hv lt clean m grid
    by_cases l : v<2
    · have l' := (sub_lt_self v (pos m)).trans l
      exact ⟨⟨0,l'⟩,by rw [depth_low l,depth_low l']⟩
    obtain ⟨tf,tl,td,_⟩ := next ih hv lt (le_of_not_gt l)
    obtain ⟨nb,ct⟩ := (cleanStep td).mp clean
    obtain ⟨_,lo,g,te⟩ := stripTick (le_of_not_gt l) nb grid
    obtain ⟨tr,dd⟩ := rec _ (by omega) rfl tf (tl.trans lt) ct _ g
    have d' := depth_step lo (te ▸ tr)
    rw [te] at d'
    obtain ⟨i,hi⟩ := tr
    exact ⟨⟨i+1,by change orbit i (T (v-tick m))<2; rwa [te]⟩,by omega⟩

def Steep (v : ℚ) := ∃ C : ℕ, ∀ m≥C, IsFusible (v-tick m) ∧ 2*m≤hmax (v-tick m)+C

private theorem steepFuse {v w : ℚ} (s : Steep v) (hw : IsFusible w) (ok : |v-w|<1) : Steep ((v+w+1)/2) := by
  obtain ⟨C,hC⟩ := s
  obtain ⟨K,hK⟩ := small (show 0<1+(v-w) by linarith [(abs_lt.mp ok).1])
  refine ⟨max K C+2,?_⟩
  rintro (_|m) hm
  · omega
  · obtain ⟨hf,b⟩ := hC m (by omega)
    have near := hK m (by omega)
    have vld : |v-tick m-w|<1 := abs_lt.mpr ⟨by linarith,by linarith [(abs_lt.mp ok).2,pos m]⟩
    obtain ⟨h,h',_⟩ := fuse_lb hf hw vld (v:= (v+w+1)/2-tick (m+1)) (by rw [half]; ring)
    exact ⟨h,by omega⟩

private theorem steepTwo : Steep 2 := by
  refine ⟨0,fun m _ => ⟨?_,?_⟩⟩
  · convert window R2.one_fus m using 1; unfold tick; ring
  · unfold tick; rw [lemmaH_pow]; omega

private theorem canonicalFuse {v : ℚ} (v2 : 2≤v) :
    ∃ c, IsFusible c ∧ |T v-c|<1 ∧ v=(T v+c+1)/2 := by
  have iv := strip_spec (show 1≤v by linarith)
  obtain ⟨c,H,ce,he,cf,_,_,_,_,_,_,_,_,_⟩ := iv_facts iv
  have eq : T v=2*v-1-c := by unfold T; rw [partner,ce]; ring
  exact ⟨c,cf,abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith⟩

private theorem bottomSteep (v : ℚ) (hv : IsFusible v) (v2 : 2≤v) (bot : Bottom v) : Steep v := by
  suffices k : ∀ s : {v : ℚ // IsFusible v}, 2≤s.val → Bottom s.val → Steep s.val from k ⟨v,hv⟩ v2 bot
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro s2 bot
    obtain ⟨x,y,n,iv,e⟩ := bot
    have hy : y=x+gapOf x := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
    subst y
    have bx := (Barrier.spec iv).1
    have bs := base_spec (show 1≤s.val by linarith)
    rw [bx] at bs
    have x1 := bs.2.2 _ R2.one_fus (show (1:ℚ)≤s.val-1 by linarith)
    have gp := gapOf_pos x
    have g1 : gapOf x ≤ 1/2 := by unfold gapOf; exact inv_pow_le_half (Nat.succ_pos _)
    cases n with
    | zero =>
      have sx : s.val=x+1 := by rw [e,edge]; ring
      by_cases eq : x=1
      · rw [show s.val=2 by linarith]; exact steepTwo
      let k := hmax x+1
      let t := Barrier.cap x k
      have te : T s.val=t := e ▸ Barrier.imageEdge iv.1 0
      have gx := gridF iv.1 (show hmax x≤k by dsimp [k]; omega)
      have ge := gStep (gOne k) gx (lt_of_le_of_ne x1 (Ne.symm eq))
      have t2 : 2≤t := by dsimp only [t,Barrier.cap]; linarith
      have tf : IsFusible t := window iv.1 k
      obtain ⟨Y,n,hY,re⟩ := Barrier.capEdge iv.1 (by linarith) (show hmax x<k by dsimp [k]; omega)
      have ivt := Barrier.edgeIv hY n
      change t=_ at re
      have tl : t<s.val := by rw [←te]; exact T_lt (by linarith)
      rw [←re] at ivt
      have tr : Steep t := rec ⟨t,tf⟩ tl t2 ⟨Y,Y+gapOf Y,n,ivt,re⟩
      obtain ⟨c,cf,ok,vv⟩ := canonicalFuse s2
      exact vv ▸ steepFuse (te ▸ tr) cf ok
    | succ n =>
      have baseIv := Barrier.edgeIv iv.1 0
      have ex : edge x (x+gapOf x) 0=x+1 := by unfold edge; ring
      rw [ex] at baseIv
      have qlt : x+1<s.val := by
        rw [e,edge,add_sub_cancel_left,pow_succ,←div_div]
        have wh := div_le_self gp.le (one_le_pow₀ (by norm_num : (1:ℚ)≤2) (n:=n)); linarith
      have st := rec ⟨x+1,add_one iv.1⟩ qlt (by linarith) ⟨x,x+gapOf x,0,baseIv,ex.symm⟩
      have c := sj_fus iv.1 (n+1)
      have expr : sj x (n+1)=x+2*gapOf x-gapOf x/2^n := by rw [sj_c,show hmax x+(n+1)=(hmax x+1)+n by omega,pw_add]; rfl
      have wh := div_le_self gp.le (one_le_pow₀ (by norm_num : (1:ℚ)≤2) (n:=n))
      have wp : 0<gapOf x/2^n := by positivity
      have ok : |x+1-sj x (n+1)|<1 := by rw [expr,abs_lt]; constructor <;> linarith
      have f := steepFuse st c.1 ok
      have val : s.val=(x+1+sj x (n+1)+1)/2 := by rw [e,edge,expr,add_sub_cancel_left,pow_succ]; ring
      exact val ▸ f

theorem dirtySteep {q : ℚ} (ih : IH q) (D : ℕ) : ∀ {v}, depth v=D → IsFusible v → v<q → ¬Clean v → Steep v := by
  induction D using Nat.strong_induction_on with
  | _ D rec =>
    intro v dv hv lt dirty
    have v2 : 2≤v := by by_contra! tm; exact dirty (fun i hi => by rw [depth_low tm] at hi; omega)
    by_cases bot : Bottom v
    · exact bottomSteep v hv v2 bot
    obtain ⟨tf,tl,td,_⟩ := next ih hv lt v2
    have st := rec _ (by omega) rfl tf (tl.trans lt) (fun c => dirty ((cleanStep td).mpr ⟨bot,c⟩))
    obtain ⟨c,cf,ok,ev⟩ := canonicalFuse v2
    exact ev ▸ steepFuse st cf ok

def Thin (v : ℚ) := ∃ C : ℕ, ∀ m≥C, IsFusible (v-tick m) → hmax (v-tick m)≤m+C

private theorem thinTerm {v : ℚ} (hv : IsFusible v) (vp : 0<v) (tm : v<2) : Thin v := by
  obtain ⟨K,N,od,rep⟩ := UpperDigits.isDy_two_sub hv vp tm
  refine ⟨K+3,?_⟩
  intro m hm vf
  let j := m-K
  let A := 2^j*N+1
  have jm : K+j=m := by dsimp [j]; omega
  have jp : 0<j := by omega
  have two : 2^j=2*2^(j-1) := by conv_lhs => rw [show j=(j-1)+1 by omega,pow_succ,mul_comm]
  have hn : 0<N := by omega
  have odd : A%2=1 := by dsimp [A]; rw [two,Nat.mul_assoc]; omega
  have big : 2^j≤A := by dsimp [A]; have := Nat.le_mul_of_pos_right (2^j) hn; omega
  have big' : 3≤A := by have h : 2^1≤2^j := Nat.pow_le_pow_right (by decide) jp; dsimp [A]; omega
  have rat : 2-(v-tick m)=(A:ℚ)/2^m := by
    rw [show 2-(v-tick m)=(2-v)+tick m by ring,rep,←jm,pow_add]; unfold A tick; rw [pow_add]; push_cast; field_simp
  have hh := lemmaH vf m A odd big' rat
  have lg : j≤Nat.log 2 A := (Nat.le_log_iff_pow_le (by decide) (by omega : A≠0)).mpr big
  omega

private theorem thinStep {q v : ℚ} (ih : IH q) (hv : IsFusible v) (vq : v≤q) (v2 : 2≤v)
    (nb : ¬Bottom v) (thin : Thin (T v)) : Thin v := by
  obtain ⟨C,c⟩ := thin
  refine ⟨max (hmax v) C+1,?_⟩
  intro m hm hf
  have g := gridF hv (show hmax v≤m by omega)
  obtain ⟨_,v2',_,eq⟩ := stripTick v2 nb g
  obtain ⟨tf,hh⟩ := ih _ hf ((sub_lt_self _ (pos m)).trans_le vq) _ _ _ (strip_spec (show 1≤v-tick m by linarith))
  change IsFusible (T (v-tick m)) at tf
  change hmax (v-tick m)=hmax (T (v-tick m))+1 at hh
  rw [eq] at tf hh
  have := c _ (by omega) tf; omega

private theorem thinClean {q : ℚ} (ih : IH q) (D : ℕ) : ∀ {v}, depth v=D → IsFusible v → 0<v → v<q → Clean v → Thin v := by
  induction D using Nat.strong_induction_on with
  | _ D rec =>
    intro v dv hv vp vq clean
    by_cases tm : v<2
    · exact thinTerm hv vp tm
    obtain ⟨tf,tl,td,tp⟩ := next ih hv vq (le_of_not_gt tm)
    obtain ⟨nb,ct⟩ := (cleanStep td).mp clean
    exact thinStep ih hv vq.le (le_of_not_gt tm) nb (rec _ (by omega) rfl tf tp (tl.trans vq) ct)

theorem operandsClean {q f g : ℚ} (ih : IH q) (hq : IsFusible q) (q2 : 2≤q) (nb : ¬Bottom q)
    (cr : Clean (T q)) (hf : IsFusible f) (hg : IsFusible g) (ok : |f-g|<1) (eq : q=(f+g+1)/2) : Clean f := by
  have iv := strip_spec (show 1≤q by linarith)
  have hr : IsFusible (T q) := membership hq iv ih
  have thin := thinClean ih _ rfl hr (setting_of_iniv iv hr).1.rpos (T_lt (by linarith)) cr
  obtain ⟨B,cap⟩ := thinStep ih hq le_rfl q2 nb thin
  by_contra dirty
  have sf := dirtySteep ih _ rfl hf (eq ▸ fuse_gt_left ok) dirty
  obtain ⟨A,rich⟩ := (eq ▸ steepFuse sf hg ok : Steep q)
  obtain ⟨fm,lower⟩ := rich (A+B+1) (by omega)
  have upper := cap _ (by omega) fm
  omega

end StrictProof
end
end FusibleNumber.TheoremC
