module
public import Fusible.CScreen
@[expose] public section
namespace FusibleNumber.TheoremC.Shape
open GapA2 Cell Splits StrictProof EnxLimit
noncomputable section

structure Prec (v : ℚ) (D : ℕ) : Prop where
  grid : EnxLimit.Grid v D
  least : ∀ m, EnxLimit.Grid v m → D≤m

theorem prec {v : ℚ} (hv : IsFusible v) : ∃ D, Prec v D := by
  classical
  let ex : ∃ D, EnxLimit.Grid v D := ⟨hmax v, gridF hv le_rfl⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ => Nat.find_min' ex⟩

def Shift (v : ℚ) (t : ℕ) (δ : ℚ) := orbit t v - 2^t*δ
structure Profile (v : ℚ) (D K N : ℕ) : Prop where
  precise : Prec v D
  den : D=depth v+K
  odd : N%2=1
  rep : 2-orbit (depth v) v=N/(2:ℚ)^K
  positive : 0<orbit (depth v) v
  term : orbit (depth v) v<2
  path : ∀ δ, 0≤δ → δ≤tick D → depth (v-δ)=depth v ∧ orbit (depth v) (v-δ)=Shift v (depth v) δ
  transport : ∀ δ, 0≤δ → δ≤tick D →
    (IsFusible (v-δ) ↔ IsFusible (Shift v (depth v) δ)) ∧
    (IsFusible (v-δ) → hmax (v-δ)=depth v+hmax (Shift v (depth v) δ))

private theorem inverse {x y w : ℚ} {n : ℕ} (iv : InIv x y w n) (hf : IsFusible (T w)) : IsFusible w := by
  obtain ⟨c,H,ce,he,cf,_,_,_,_,_,_,_,_,_⟩ := iv_facts iv
  have te : T w=2*w-1-c := by rw [T_eq iv,partner,ce]; ring
  have ok : |T w-c|<1 := by rw [abs_lt]; constructor <;> linarith
  convert IsFusible.fuse _ _ hf cf ok using 1; linarith

theorem profile {q : ℚ} (ih : IH q) (d : ℕ) : ∀ {v D}, depth v=d → IsFusible v → 0<v → v<q →
    Clean v → Prec v D → ∃ K N, Profile v D K N := by
  induction d using Nat.strong_induction_on with
  | _ d rec =>
    intro v D dv hv vp vq cl pre
    by_cases tm : v<2
    · obtain ⟨K,N,od,rep⟩ := UpperDigits.isDy_two_sub hv vp tm
      have two : ∀ m, EnxLimit.Grid 2 m := fun m => by convert gAdd (gOne m) (gOne m) using 1; norm_num
      have gr : EnxLimit.Grid (2-v) K := ⟨N,by simpa using rep⟩
      have dk := pre.least K (by convert gSub (two K) gr using 1; ring)
      have kd := ScreenProof.minGrid od rep (gSub (two D) pre.grid)
      refine ⟨K,N,pre,by rw [depth_low tm];omega,od,by simpa [depth_low tm,orbit] using rep,by simpa [depth_low tm,orbit] using vp,by simpa [depth_low tm,orbit] using tm,?_,?_⟩
      · intro δ hp _; simp [depth_low ((sub_le_self _ hp).trans_lt tm),depth_low tm,orbit,Shift]
      intro δ _ _; simp [depth_low tm,orbit,Shift]
    have v2 := le_of_not_gt tm
    have iv := strip_spec (show 1≤v by linarith)
    let x := base v
    let n := idx v
    let y := x+gapOf x
    let k := hmax x+1+n
    let c := Splits.sj x (n+1)
    obtain ⟨tf,vh⟩ := ih v hv vq _ _ _ iv
    change IsFusible (T v) at tf
    obtain ⟨setg,eq⟩ := setting_of_iniv iv tf
    change uOf x (n+1) (T v)=v at eq
    unfold uOf at eq; rw [←sj_c] at eq
    change (c+T v+1)/2=v at eq
    have tl := T_lt (show 1≤v by linarith)
    have td := depth_step v2 (smaller_orbit ih _ tf (tl.trans vq)).1
    obtain ⟨nb,ct⟩ := (cleanStep td).mp cl
    obtain ⟨fine,_,g,te⟩ := stripTick v2 nb pre.grid
    change k+1<D at fine
    have cf := sj_fus iv.1 (n+1)
    have gc : EnxLimit.Grid c k := gridF cf.1 (by rw [cf.2];dsimp [x,k];omega)
    have pt : Prec (T v) (D-1) := ⟨g,by
      intro m gm; by_contra! bad
      let j := max k m
      have gg := gFuse (gUp gc (le_max_left k m)) (gUp gm (le_max_right k m))
      rw [eq] at gg; have := pre.least _ gg; omega⟩
    obtain ⟨K,N,P⟩ := rec _ (by omega) rfl tf setg.rpos (tl.trans vq) ct pt
    have den := P.den
    suffices both : ∀ δ, 0≤δ → δ≤tick D →
        (depth (v-δ)=depth v ∧ orbit (depth v) (v-δ)=Shift v (depth v) δ) ∧
        (IsFusible (v-δ) ↔ IsFusible (Shift v (depth v) δ)) ∧
        (IsFusible (v-δ) → hmax (v-δ)=depth v+hmax (Shift v (depth v) δ)) from
      ⟨K,N,pre,by omega,P.odd,by simpa only [td,orbit] using P.rep,by simpa only [td,orbit] using P.positive,by simpa only [td,orbit] using P.term,fun δ p l => (both δ p l).1,fun δ p l => (both δ p l).2⟩
    intro δ dp dl
    have ivt := strip_spec (show 1≤v-tick D by linarith [(stripTick v2 nb pre.grid).2.1])
    -- Recover the original strip from its grid-aligned bottom.
    have gL : EnxLimit.Grid (edge x y n) D := by
      have e : edge x y n=y+1-tick k := by dsimp [edge,y,k,tick,gapOf]; rw [add_sub_cancel_left,pow_add];ring
      rw [e]; apply gSub _ (gPow _ _ (by omega)); apply gAdd _ (gOne _)
      exact gridF iv.2.1 (by change hmax (x+gapOf x) ≤ D; have hh : hmax (x+gapOf x)=hmax x+1 := hmax_succ iv.1; dsimp [k] at fine; omega)
    have less : edge x y n<v := lt_of_le_of_ne iv.2.2.2.2.1 (fun e => nb ⟨x,y,n,iv,e.symm⟩)
    have sep := gStep gL pre.grid less
    change edge x y n+tick D≤v at sep
    have iv' : InIv x y (v-δ) n := ⟨iv.1,iv.2.1,iv.2.2.1,iv.2.2.2.1,by change edge x y n≤v-δ; linarith,(sub_le_self _ dp).trans_lt iv.2.2.2.2.2⟩
    have e : T (v-δ)=T v-2*δ := by rw [T_eq iv',T_eq iv,partner,partner]; ring
    have p : tick (D-1)=2*tick D := by have h := half (D-1); rw [show D-1+1=D by omega] at h; linarith
    obtain ⟨mem,ht⟩ := P.transport (2*δ) (by linarith) (by linarith)
    have sh : Shift v (depth v) δ=Shift (T v) (depth (T v)) (2*δ) := by rw [td,Shift,Shift,orbit,pow_succ]; ring
    rw [sh]
    obtain ⟨ds,os⟩ := P.path (2*δ) (by linarith) (by linarith)
    have finalLt : Shift (T v) (depth (T v)) (2*δ)<2 := by unfold Shift; linarith [P.term,show (0:ℚ)≤2^(depth (T v))*(2*δ) by positivity]
    have reaches : Reaches (T v-2*δ) := ⟨depth (T v),os ▸ finalLt⟩
    have bound := (stripTick v2 nb pre.grid).2.1
    have dd := depth_step (v:=v-δ) (by linarith) (e ▸ reaches)
    rw [e] at dd
    refine ⟨⟨by omega,by simpa only [td,orbit,e] using os⟩,?_⟩
    have sub : IsFusible (v-δ) → IsFusible (T v-2*δ) ∧ hmax (v-δ)=hmax (T v-2*δ)+1 := by
      intro h; rw [←e,T_eq iv']; exact ih _ h ((sub_le_self _ dp).trans_lt vq) _ _ _ iv'
    exact ⟨⟨fun h => mem.mp (sub h).1, fun h => inverse iv' (e ▸ mem.mpr h)⟩,fun h => by have := ht (sub h).1; have := (sub h).2; omega⟩

def budget (K N : ℕ) : ℤ := K+2-(Nat.log 2 N:ℤ)-(pc N:ℤ)
def bonus (N : ℕ) : ℕ := if N=1 then 1 else 0

theorem baseHeight {v : ℚ} {D K N : ℕ} (hv : IsFusible v) (P : Profile v D K N) :
    (hmax v : ℤ) = D+budget K N+bonus N ∧ 0≤budget K N := by
  obtain ⟨mem,he⟩ := P.transport 0 le_rfl (pos D).le
  simp only [Shift,mul_zero,sub_zero] at mem he
  specialize he hv
  have tf := mem.mp hv
  have hn := P.odd
  have valid := fa_good tf P.term K N (by omega) P.rep
  unfold fv at valid
  have d := P.den
  by_cases e : N=1
  · subst N
    have rep := P.rep; push_cast at rep
    have t : orbit (depth v) v=2-1/2^K := by linarith
    rw [t,lemmaH_pow] at he; norm_num [budget,bonus,pc_one,show Nat.log 2 1=0 by decide]; omega
  · have ht := lemmaH tf K N hn (by omega) P.rep
    simp only [budget,bonus,if_neg e,Nat.cast_zero,add_zero]; omega

/-- Append a finite block to the strict terminal. The membership test works
for any numerator. The exact height formula uses the reduced (odd) numerator. -/
theorem appendBlock {v : ℚ} {D K N : ℕ} (P : Profile v D K N) (m A : ℕ) (ap : 0<A) (au : A<2^m) :
    let w := v-(A:ℚ)/2^(D+m)
    (IsFusible w ↔ (pc A:ℤ) ≤ budget K N) ∧
    (A%2=1 → IsFusible w → (hmax w:ℤ)=(D:ℤ)+m+budget K N-(pc A:ℤ)) := by
  let δ := (A:ℚ)/2^(D+m)
  have dp : 0≤δ := by dsimp [δ]; positivity
  have du : δ<tick D := by dsimp [δ,tick]; rw [pow_add,div_lt_div_iff₀ (by positivity) (by positivity)]; have a : (A:ℚ)<(2:ℚ)^m := by exact_mod_cast au
                           nlinarith [mul_lt_mul_of_pos_right a (show (0:ℚ)<2^D by positivity)]
  obtain ⟨mem,he⟩ := P.transport δ dp du.le
  let S := Shift v (depth v) δ
  let B := 2^m*N+A
  have od := P.odd
  have den := P.den
  have np : 0<N := by omega
  have bp : 0<B := by dsimp [B];omega
  have lg : Nat.log 2 B=m+Nat.log 2 N := by
    apply log_eq; rw [pow_add]; exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 np.ne')).trans (by dsimp [B];omega)
    have u := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    have hh := Nat.mul_le_mul_left (2^m) (show N+1≤2^(Nat.log 2 N+1) by omega)
    rw [Nat.mul_add,Nat.mul_one,pow_succ] at hh
    dsimp [B]; rw [pow_add]; calc _ < 2^m*N+2^m := by omega
                                _ ≤ _ := by convert hh using 1; ring
  have pc' : pc B=pc N+pc A := pc_split m N A au
  have re : 2-S=(B:ℚ)/2^(K+m) := by
    dsimp only [S,Shift]; rw [show 2-(orbit (depth v) v-2^(depth v)*δ)=(2-orbit (depth v) v)+2^(depth v)*δ by ring,P.rep]
    dsimp only [δ,B]; rw [den]; push_cast; simp only [pow_add]; field_simp
  have s2 : S<2 := by
    have bb : (0:ℚ)<(B:ℚ)/2^(K+m) := by positivity
    linarith
  have tg : EnxLimit.Grid (orbit (depth v) v) K := by
    have two : EnxLimit.Grid 2 K := by convert gAdd (gOne K) (gOne K) using 1; norm_num
    have dg : EnxLimit.Grid (2-orbit (depth v) v) K := ⟨N,by simpa using P.rep⟩
    convert gSub two dg using 1; ring
  have low := gStep (u:=0) (by exact ⟨0,by simp⟩) tg P.positive
  have us : 2^(depth v)*tick D=tick K := by rw [den]; unfold tick; rw [pow_add]; field_simp
  change 0+tick K≤orbit (depth v) v at low
  have s0 : 0≤S := by dsimp only [S,Shift]; linarith [mul_le_mul_of_nonneg_left du.le (show (0:ℚ)≤2^(depth v) by positivity)]
  change (IsFusible (v-δ) ↔ _) ∧ _
  refine ⟨mem.trans ⟨fun hf => ?_,fun hh => ?_⟩,?_⟩
  · have hh := fa_good hf s2 (K+m) B bp re; unfold fv at hh; unfold budget; omega
  · apply (lemmaE s2).mpr; exact ⟨s0,K+m,B,bp,re,by unfold budget at hh; omega⟩
  · intro ao vf
    have mp : 0<m := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
    have two : 2^m=2*2^(m-1) := by conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ,mul_comm]
    have bo : B%2=1 := by dsimp [B]; rw [two,Nat.mul_assoc];omega
    have b3 : 3≤B := by have h := Nat.le_mul_of_pos_right (2^m) np; have u : 2^1≤2^m := Nat.pow_le_pow_right (by decide) mp; dsimp [B]; omega
    have hh := lemmaH (mem.mp vf) (K+m) B bo b3 re
    have ht := he vf; change hmax (v-δ)=depth v+hmax S at ht
    change hmax S+pc B+Nat.log 2 B=2*(K+m)+2 at hh
    change (hmax (v-δ):ℤ)=_; unfold budget; omega

theorem anti : StrictAnti tick := by intro i j h; exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) h)

theorem rounded {g B : ℚ} {s : ℕ} (hf : IsFusible g) (Bg : EnxLimit.Grid B s) (Bp : 0≤B)
    (lo : B-tick s<g) (hi : g<B+tick s) : IsFusible B := by
  obtain ⟨u,uf,ul,um⟩ := exists_pred Bp
  by_contra missing
  have ub : u<B := lt_of_le_of_ne ul (fun eq => missing (eq ▸ uf))
  have bu : B<u+gapOf u := lt_of_not_ge (fun ge => by have := um _ (succ_eq uf).1 ge; change u+gapOf u≤u at this; linarith [gapOf_pos u])
  have hs : hmax u<s := by
    by_contra! bad
    have hh := gStep (gridF uf le_rfl) (gUp Bg bad) ub
    linarith [two_gap u,gapOf_pos u]
  have lu := gStep (gridF uf hs.le) Bg ub
  have ru := gStep Bg (gAdd (gridF uf hs.le) (gPow (hmax u+1) s hs)) bu
  change u+tick s≤B at lu
  change B+tick s≤u+gapOf u at ru
  exact (succ_eq uf).2 _ hf ⟨by linarith,by change g<u+gapOf u;linarith⟩

theorem shiftNonneg {v : ℚ} {D K N : ℕ} (P : Profile v D K N) {δ : ℚ} (du : δ≤tick D) : 0≤Shift v (depth v) δ := by
  have two : EnxLimit.Grid 2 K := by convert gAdd (gOne K) (gOne K) using 1; norm_num
  have dg : EnxLimit.Grid (2-orbit (depth v) v) K := ⟨N,by simpa using P.rep⟩
  have tg : EnxLimit.Grid (orbit (depth v) v) K := by convert gSub two dg using 1; ring
  have low := gStep (u:=0) (by exact ⟨0,by simp⟩) tg P.positive
  change 0+tick K≤_ at low
  have us : 2^(depth v)*tick D=tick K := by rw [P.den]; unfold tick; rw [pow_add]; field_simp
  dsimp only [Shift]; linarith [mul_le_mul_of_nonneg_left du (show (0:ℚ)≤2^(depth v) by positivity)]

/-- Whole-cell translation minus one last-place unit. At the terminal this
clears an odd low bit before adding the coarser bit. The E budget cannot rise. -/
theorem slideMate {g B : ℚ} {s N A D K M D' K' M' : ℕ}
    (P : Profile B D K M) (P' : Profile (B-tick s) D' K' M') (ds : D≤s) (ds' : D'≤s)
    (sn : s<N) (ao : A%2=1) (ap : 0<A) (frac : (A:ℚ)/2^N<tick s)
    (ge : g=B-(A:ℚ)/2^N) (gf : IsFusible g) : IsFusible (g-(tick s-tick N)) := by
  let δ := (A:ℚ)/2^N
  let B0 := B-tick s
  let t := depth B
  let L := N-t
  have den := P.den
  have tn : t≤N := by dsimp [t]; omega
  have ts : t≤s := by dsimp [t]; omega
  have d0 : 0≤δ := by dsimp [δ]; positivity
  have d1 : tick N≤δ := by unfold tick δ; apply div_le_div_of_nonneg_right _ (by positivity);exact_mod_cast ap
  obtain ⟨td,edge⟩ := P.path (tick s) (pos s).le (anti.antitone ds)
  change depth B0=t at td
  change orbit t B0=Shift B t (tick s) at edge
  obtain ⟨mem,_⟩ := P.transport δ d0 (frac.le.trans (anti.antitone ds))
  have tf := mem.mp (ge ▸ gf)
  have d' : δ-tick N≤tick D' := by linarith [show tick s≤tick D' from anti.antitone ds',pos N]
  obtain ⟨mem',_⟩ := P'.transport (δ-tick N) (by linarith) d'
  change IsFusible (B0-(δ-tick N)) ↔ IsFusible (Shift B0 (depth B0) (δ-tick N)) at mem'
  have target : g-(tick s-tick N)=B0-(δ-tick N) := by dsimp only [B0,δ];rw [ge];ring
  rw [target]; apply mem'.mpr
  have nonneg := shiftNonneg P' d'
  change 0≤Shift B0 (depth B0) (δ-tick N) at nonneg
  have neg : Shift B0 (depth B0) (δ-tick N)<2 := by unfold Shift; linarith [P'.term,mul_nonneg (show (0:ℚ)≤2^(depth B0) by positivity) (sub_nonneg.mpr d1)]
  let C := 2^(N-D)*M+A
  let j := N-s
  have ce : 2-Shift B t δ=(C:ℚ)/2^L := by
    have nd : D+(N-D)=N := by omega
    have ll : L=K+(N-D) := by dsimp only [L,t] at *; omega
    rw [Shift,show 2-(orbit t B-2^t*δ)=(2-orbit t B)+2^t*δ by ring,P.rep]
    dsimp only [δ,C]; rw [ll,←nd]; simp only [Nat.add_sub_cancel_left]; rw [den]; dsimp only [t]; push_cast; simp only [pow_add]; field_simp
  have co : C%2=1 := by
    have nn : N-D=N-D-1+1 := by omega
    have ee : 2^(N-D)=2*2^(N-D-1) := by conv_lhs => rw [nn,pow_succ,mul_comm]
    dsimp [C]; rw [ee,Nat.mul_assoc];omega
  have low : 2^j ≤ C-1 := by
    have mm := P.odd; have mn := Nat.le_mul_of_pos_right (2^(N-D)) (by omega : 0<M)
    have pw := Nat.pow_le_pow_right (by decide : 0<2) (show j≤N-D by dsimp [j]; omega)
    dsimp [C];omega
  have Cp : 0<C := by omega
  have oldt : Shift B t δ<2 := by unfold Shift; linarith [P.term,mul_nonneg (show (0:ℚ)≤2^t by positivity) d0]
  have good := fa_good tf oldt L C Cp ce
  have a := fv_add_pow j (C-1) low
  have l := Nat.log_mono_right (b:=2) (Nat.sub_le C 1)
  have p := pc_odd_pred co
  have bound : fv ((C-1)+2^j) ≤ L+2 := by unfold fv at *;omega
  have ss : 2^t*tick s=(2:ℚ)^j/2^L := by
    have nn : s+j=N := by dsimp [j];omega
    have ll : L=s-t+j := by dsimp [L,j];omega
    have st : t+(s-t)=s := by omega
    rw [ll,pow_add]; unfold tick; conv_lhs => rw [←st,pow_add]
    field_simp
  have unit : 2^t*tick N=1/2^L := by
    have nn : t+L=N := by dsimp [L];omega
    unfold tick; conv_lhs => rw [←nn,pow_add];field_simp
  apply (lemmaE neg).mpr
  refine ⟨nonneg,L,C-1+2^j,by positivity,?_,by unfold fv at bound;omega⟩
  rw [td,Shift,edge,Shift]; change 2-(orbit t B-2^t*δ)=_ at ce
  push_cast [Nat.cast_sub (by omega : 1≤C)]
  rw [add_div,sub_div,←ss,←unit,←ce];ring

theorem single {v : ℚ} {D K N M : ℕ} (P : Profile v D K N) (lt : D<M) :
    (IsFusible (v-tick M) ↔ 1≤budget K N) ∧
    (IsFusible (v-tick M) → (hmax (v-tick M):ℤ)=M+budget K N-1) := by
  let m := M-D
  have e : D+m=M := by dsimp [m]; omega
  have mu : 1<2^m := one_lt_pow₀ (by decide) (by omega : m≠0)
  obtain ⟨test,he⟩ := appendBlock P m 1 (by decide) mu
  specialize he (by decide)
  simp only [Nat.cast_one,pc_one,e,←Nat.cast_add] at test he;exact ⟨test,by simpa [e,tick] using he⟩

theorem allOnes {v : ℚ} {D K N M : ℕ} (P : Profile v D K N) (vf : IsFusible v) (lt : D<M)
    (wf : IsFusible (v-(tick D-tick M))) : hmax (v-(tick D-tick M))≤hmax v := by
  let m := M-D
  have e : D+m=M := by dsimp [m]; omega
  have mu : 1<2^m := one_lt_pow₀ (by decide) (by omega : m≠0)
  have odd : (2^m-1)%2=1 := by
    have ee : 2^m=2*2^(m-1) := by conv_lhs => rw [show m=m-1+1 by omega,pow_succ,mul_comm]
    omega
  have eq : (((2^m-1:ℕ):ℚ))/2^(D+m)=tick D-tick M := by
    rw [←e,pow_add,Nat.cast_sub (by omega)]; push_cast; unfold tick; rw [pow_add]; field_simp
  have hh := (appendBlock P m (2^m-1) (by omega) (by omega)).2 odd
  rw [eq] at hh; specialize hh wf; rw [pc_pow_sub_one] at hh
  have be := (baseHeight vf P).1; omega

/-- At either rounded corner the mate is fusible and the sum is unchanged.
Thus neither rounded endpoint can hit a strip bottom. -/
theorem moveFine {q f g : ℚ} {s N : ℕ} (ih : IH q) (hq : IsFusible q) (q2 : 2≤q)
    (nb : ¬Bottom q) (cr : Clean (T q)) (hf : IsFusible f) (hg : IsFusible g)
    (val : q=(g+f+1)/2) (sumg : EnxLimit.Grid (g+f) s) (gg : Prec g N) (sn : s<N)
    (fp : tick s<f) (gp : tick s<g) (slack : |g-f|+2*tick s<1) : IsFusible (g-(tick s-tick N)) := by
  let B : ℚ := (⌈g*2^s⌉:ℤ)/2^s
  have bg : EnxLimit.Grid B s := ⟨_,rfl⟩
  have gl : g<B := by
    have le : g≤B := (le_div_iff₀ (by positivity)).mpr (Int.le_ceil _)
    exact lt_of_le_of_ne le (fun e => (not_le_of_gt sn) (gg.least _ (e ▸ bg)))
  have gu : B<g+tick s := by
    have h := Int.ceil_lt_add_one (g*2^s)
    dsimp [B,tick]; rw [div_lt_iff₀ (by positivity)]; field_simp at *; linarith
  let B0 := B-tick s
  have B0g : EnxLimit.Grid B0 s := gSub bg (gPow _ _ le_rfl)
  have corner : ∀ V, EnxLimit.Grid V s → g-tick s<V → V<g+tick s → ∃ d k n, Profile V d k n ∧ d≤s := by
    intro V vg lo hi
    let W := g+f-V
    have wg : EnxLimit.Grid W s := gSub sumg vg
    have vf := rounded hg vg (by linarith) (by linarith) (by linarith)
    have wf : IsFusible W := rounded hf wg (by dsimp [W];linarith) (by dsimp [W];linarith) (by dsimp [W];linarith)
    have ok : |V-W|<1 := by rw [abs_lt]; dsimp [W]; constructor <;> linarith [le_abs_self (g-f),neg_le_abs (g-f)]
    have eq : q=(V+W+1)/2 := by dsimp [W];linarith
    have cl := operandsClean ih hq q2 nb cr vf wf ok eq
    obtain ⟨d,p⟩ := prec vf
    obtain ⟨k,n,P⟩ := profile ih _ rfl vf (by linarith) (eq ▸ fuse_gt_left ok) cl p
    exact ⟨d,k,n,P,p.least s vg⟩
  obtain ⟨_,_,_,p,ps⟩ := corner B bg (by linarith [pos s]) gu
  obtain ⟨_,_,_,p',ps'⟩ := corner B0 B0g (by dsimp [B0]; linarith) (by dsimp [B0];linarith [pos s])
  obtain ⟨a,ae⟩ := gSub (gUp bg sn.le) gg.grid
  have a0 : 0<a := by
    have h : 0<(a:ℚ)/2^N := by linarith
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).mp h
  obtain ⟨A,aa⟩ := Int.eq_ofNat_of_zero_le a0.le
  subst a; push_cast at ae
  have odd : A%2=1 := by
    by_contra! no
    have e : A=2*(A/2) := by omega
    have ne : N=N-1+1 := by omega
    have ga : EnxLimit.Grid (B-g) (N-1) := by
      refine ⟨((A/2:ℕ):ℤ),?_⟩
      conv_lhs => rw [ae,e,ne,pow_succ]
      simp only [Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]; ring
    have gv : EnxLimit.Grid g (N-1) := by convert gSub (gUp bg (by omega : s≤N-1)) ga using 1;ring
    have := gg.least _ gv;omega
  exact slideMate p p' ps ps' sn odd (by omega) (by linarith) (by linarith) hg

end
end FusibleNumber.TheoremC.Shape
