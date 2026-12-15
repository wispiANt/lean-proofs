module
public import Fusible.CStrict
@[expose] public section
namespace FusibleNumber.TheoremC.ScreenProof
open GapA2 Cell Splits EnxLimit StrictProof
noncomputable section

private theorem scaledCount (M k : ℕ) (d : ℚ) (dp : 0<d) (dl : d≤tick k) (τ : ℤ) (tlo : τ≤-(k:ℤ)) :
    cnt ((M:ℚ)/2^k+d) τ=pc M+cnt d τ := by
  let A := d*2^k
  have ap : 0<A := mul_pos dp (by positivity)
  have al : A≤1 := (le_div_iff₀ (by positivity)).mp dl
  have e : d=A/2^k := by dsimp [A]; field_simp
  conv_lhs => rw [e,←add_div,cnt_scale,cnt_split1 M _ (by omega) A ap al]
  conv_rhs => rw [e,cnt_scale]

/-- Outer tick at least two base gaps. The cleared prefix at a successor
frame stays odd on the H/2 grid, so cannot disappear while frames are skipped. -/
theorem coarse {q x r f L : ℚ} {k : ℕ} (ih : IH q) (hx : IsFusible x) (x1 : 1≤x)
    (hr : IsFusible r) (rq : r<q) (wr : InW x r) (hf : IsFusible f) (fq : f<q)
    (hk : hmax x≤k) (dh : x+1-r≤tick k) (Lg : Grid L k) (Lp : 0≤L)
    (ef : f=x+1-L-(tick k+(x+1-r))/2) : hmax f≤hmax r := by
  let d := x+1-r
  have dp : 0<d := by dsimp [d]; linarith [wr.2]
  have top : f<x+1 := by linarith [pos k,wr.2]
  obtain ⟨i,F,t,c,w,F1,hm,ft,ad,cs⟩ := GridProof.undo f ⟨x,hx⟩ x1 r wr top
  obtain ⟨_,di,rt,_⟩ := Anchor.prefixInfo c ih hx hr rq F1
  have ftF := (c.exact ih hx hr wr rq).1
  have B := gAdd (gSub (gridF ftF (hm.trans hk)) (gridF hx hk)) Lg
  let P := F-x+L+tick (k+1)
  have eq : F+1-f=P+d/2 := by dsimp only [P,d]; rw [half,ef]; ring
  have pg : Grid P (k+1) := gAdd (gUp B (Nat.le_succ k)) (gPow _ _ le_rfl)
  have pn : P≠0 := by
    intro he
    apply not_grid_half k
    have g0 : Grid (0:ℚ) k := ⟨0,by simp⟩
    convert gSub g0 B using 1; change tick (k+1)=_; dsimp only [P] at he; linarith
  have pp : 0<P := by
    by_contra! h
    have := gStep pg (v:=0) (by exact ⟨0,by simp⟩) (lt_of_le_of_ne h pn)
    change P+tick (k+1)≤0 at this; rw [half] at this; dsimp [d] at *; linarith
  obtain ⟨M,eM⟩ := pg
  have Mp : 0<M := by rw [eM] at pp; exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).mp pp
  obtain ⟨N,eN⟩ := Int.eq_ofNat_of_zero_le Mp.le
  subst M
  push_cast at eM
  have word : Pw (F+1-f) (F+1-t) := by
    intro τ ht
    have cc := cs τ
    have inc := cnt_le_add d (τ-i) i
    rw [sub_add_cancel] at inc
    change cnt (F+1-t) τ=cnt d (τ-i)-(i+0) at cc
    have ct : 0<cnt d τ := by omega
    have neg : τ< -(k:ℤ) := by
      by_contra! h
      have pl := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) h
      rw [zpow_neg,zpow_natCast,←one_div] at pl
      have := cnt_small dp (dh.trans pl); omega
    have hh := scaledCount N (k+1) (d/2) (by linarith) (by rw [half]; linarith) (τ-1) (by omega)
    rw [eq,eM,hh,show d/2=d/2^(1:ℕ) by norm_num,cnt_scale] at *
    have pop := SE1.pc_pos' N (by omega); simp only [Nat.cast_one,sub_add_cancel] at *; omega
  have chain := orbit_bounds ih i hr rq di
  rw [rt] at chain
  exact (MonP.main ih F ftF f t hf chain.1 w ft ad fq chain.2.1 (GridProof.abs_to_scaled word)).trans (Nat.le.intro chain.2.2.2)

/-- Choose an earlier canonical sibling at the first edge of b. The partner
is unchanged, hence the edited b (and not just its mate) retains height. -/
theorem editUpper {q a b : ℚ} (ih : IH q) (ha : IsFusible a) (hb : IsFusible b) (ab : a≤b)
    (ok : |a-b|<1) (eq : (a+b+1)/2=q) (b2 : 2≤b) {J : ℕ}
    (lower : hmax (base b)+1≤J) (upper : J<hmax (base b)+1+idx b+1) :
    let D := tick J-tick (hmax (base b)+1+idx b+1)
    IsFusible (q-D/2) ∧ max (hmax a) (hmax b)+1 ≤ hmax (q-D/2) := by
  let X := base b
  let U := hmax X+1
  let V := U+idx b+1
  let D := tick J-tick V
  have iv := strip_spec (show 1≤b by linarith)
  have bl : b<q := eq ▸ fuse_gt_right ok
  obtain ⟨tf,hh⟩ := ih b hb bl _ _ _ iv
  change IsFusible (T b) at tf
  change hmax b=hmax (T b)+1 at hh
  obtain ⟨s,_⟩ := setting_of_iniv iv tf
  change Setting X (idx b+1) (T b) at s
  let j := J-U
  have jk : hmax X+j+1=J := by change hmax X+1≤J at lower; dsimp only [j,U]; omega
  have vv : hmax X+(idx b+1)+1=V := by dsimp [V,U]; omega
  have sc := sj_c X j
  have sc' := sj_c X (idx b+1)
  change sj X j=X+2*gapOf X-tick (hmax X+j) at sc
  change sj X (idx b+1)=X+2*gapOf X-tick (hmax X+(idx b+1)) at sc'
  have pJ := half (hmax X+j); rw [jk] at pJ
  have pV := half (hmax X+(idx b+1)); rw [vv] at pV
  have JV : tick V<tick J := one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) upper)
  have JG : tick J≤gapOf X := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) lower)
  have gh : gapOf X≤1/2 := inv_pow_le_half (Nat.succ_pos _)
  have lo := s.hrlo; change X+1-tick (hmax X+(idx b+1))≤T b at lo
  have hwin : 2*tick V ≤ gapOf X := by have := RunWords.H_le_gap X s.hn; change tick (hmax X+(idx b+1)) ≤gapOf X at this; linarith
  have valid : |sj X j-T b|<1 := by rw [abs_lt]; constructor <;> linarith [pos J,s.hrhi,pos V]
  have val := (setting_of_iniv iv tf).2
  change uOf X (idx b+1) (T b)=b at val
  unfold uOf at val; rw [←sj_c] at val
  obtain ⟨bf,_,bh⟩ := fuse_lb (sj_fus s.hx j).1 tf valid (v:=b-D) (by dsimp [D]; linarith)
  have valid' : |a-(b-D)|<1 := by rw [abs_lt]; dsimp only [D]; constructor <;> linarith [(abs_lt.mp ok).1,pos V]
  obtain ⟨f,h1,h2⟩ := fuse_lb ha bf valid' (v:=q-D/2) (by linarith)
  exact ⟨f,by change max (hmax a) (hmax b)+1≤hmax (q-D/2); omega⟩

private theorem stripFrom {x w : ℚ} (hx : IsFusible x) {J : ℕ} (jk : hmax x+1 ≤ J)
    (lo : x+gapOf x+1-tick J≤w) (hi : w<x+gapOf x+1-tick J/2) :
    ∃ n, InIv x (x+gapOf x) w n ∧ T w=2*w-1-(x+2*gapOf x-tick J) := by
  let n := J-(hmax x+1)
  have jk' : hmax x+1+n=J := by dsimp [n];omega
  have eq : gapOf x/2^n=tick J := by rw [←jk']; unfold gapOf tick; rw [pow_add]; ring
  have iv : InIv x (x+gapOf x) w n := ⟨hx,(succ_eq hx).1,by linarith [gapOf_pos x],(succ_eq hx).2,
    by rwa [add_sub_cancel_left,eq],by rwa [add_sub_cancel_left,pow_succ,←div_div,eq]⟩
  refine ⟨n,iv,?_⟩; rw [T_eq iv,partner,←eq,add_sub_cancel_left]; ring

theorem smallerHeight {q x w : ℚ} (ih : IH q) (hx : IsFusible x) (wf : IsFusible w) (lt : w<q)
    {J : ℕ} (jk : hmax x+1 ≤ J) (lo : x+gapOf x+1-tick J≤w) (hi : w<x+gapOf x+1-tick J/2) :
    let t := 2*w-1-(x+2*gapOf x-tick J)
    IsFusible t ∧ hmax w=hmax t+1 := by
  obtain ⟨n,iv,eq⟩ := stripFrom hx jk lo hi
  rw [←eq,T_eq iv]; exact ih _ wf lt _ _ _ iv

def Reserve (D : ℕ) (B : ℚ) (j : ℕ) := ∀ τ : ℤ, τ < -(D:ℤ) → cnt (tick D) τ + j ≤ cnt B τ

private theorem tickCount (D : ℕ) {τ : ℤ} (ht : τ ≤ -(D:ℤ)) : cnt (tick D) τ = (-(D:ℤ)-τ).toNat := by
  let n := (-(D:ℤ)-τ).toNat
  have eq : τ+(D:ℤ) = -(n:ℤ) := by dsimp [n]; omega
  rw [tick,cnt_scale,eq]; simpa [pc_zero,n] using cnt_nat_neg 1 (by decide) n

theorem margin {x r q : ℚ} {D : ℕ} (ih : IH q) (hx : IsFusible x) (ns : ¬IsSucc x)
    (hr : IsFusible r) (rq : r<q) (wr : InW x r) (defeq : x+1-r=tick D) (j : ℕ) :
    ∀ b, IsFusible b → b<q → b<x+1 → Reserve D (x+1-b) j → hmax b+j≤hmax r := by
  intro b hb bq top res
  have word : Pw (x+1-b) (tick D) := by
    intro τ ht
    have τlo : τ< -(D:ℤ) := by
      by_contra! ge
      have pl := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) ge
      rw [zpow_neg,zpow_natCast,←one_div] at pl
      have := cnt_small (pos D) pl; omega
    have := res (τ-1) (by omega)
    rw [tickCount D (by omega)] at ht ⊢
    rw [tickCount D (by omega)] at this; omega
  rw [←defeq] at word
  induction j generalizing b with
  | zero => exact MonP.main ih x hx b r hb hr wr top (Or.inl ns) bq rq (GridProof.abs_to_scaled word)
  | succ j rec =>
    have br : b<r := by
      have le := MonP.Pw_le (show 0<x+1-b by linarith) (show 0<x+1-r by linarith [wr.2]) word
      by_contra! ge
      have eq : b=r := by linarith
      have := res (-(D:ℤ)-1) (by omega)
      rw [eq,defeq] at this; omega
    have sr : b+gapOf b≤r := le_of_not_gt (fun h => (succ_eq hb).2 r hr ⟨br,h⟩)
    have st : b+gapOf b<x+1 := sr.trans_lt wr.2
    have newres : Reserve D (x+1-(b+gapOf b)) j := by
      intro τ hτ
      have count := RunWords.cnt_add_bit_le (show 0<x+1-(b+gapOf b) by linarith) (-((hmax b+1:ℕ):ℤ)) τ
      rw [zpow_neg,zpow_natCast,←one_div,show x+1-(b+gapOf b)+1/2^(hmax b+1)=x+1-b by change x+1-(b+gapOf b)+gapOf b=_; ring] at count
      have := res τ hτ; omega
    have word' : Pw (x+1-(b+gapOf b)) (x+1-r) := by
      rw [defeq]; intro τ ht
      have τlo : τ< -(D:ℤ) := by
        by_contra! ge
        have pl := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) ge
        rw [zpow_neg,zpow_natCast,←one_div] at pl
        have := cnt_small (pos D) pl; omega
      have := newres (τ-1) (by omega)
      rw [tickCount D (by omega)] at ht ⊢
      rw [tickCount D (by omega)] at this; omega
    have hh := rec _ (succ_eq hb).1 (sr.trans_lt rq) st newres word'
    change hmax (b+gapOf b)+j≤hmax r at hh
    have inc : hmax (b+gapOf b)=hmax b+1 := hmax_succ hb; omega

theorem minGrid {N K m : ℕ} {v : ℚ} (odd : N%2=1) (rep : v=(N:ℚ)/2^K) (gr : Grid v m) : K≤m := by
  by_contra! lt
  have k : K=(K-1)+1 := by omega
  obtain ⟨z,ze⟩ := gUp gr (show m≤K-1 by omega)
  rw [rep] at ze
  conv_lhs at ze => rw [k,pow_succ, mul_comm,←div_div]
  have hh := (div_left_inj' (by positivity : (2:ℚ)^(K-1)≠0)).mp ze
  have e : (N:ℚ)=2*z := by linarith
  have e' : (N:ℤ)=2*z := by exact_mod_cast e
  omega

theorem lead {N K : ℕ} {e : ℤ} (np : 0<N) (lo : (2:ℚ)^e ≤ N/2^K) (hi : (N:ℚ)/2^K < 2*2^e) :
    (Nat.log 2 N:ℤ)-K=e := by
  have p : (2:ℚ)^(Nat.log 2 N)≤N := by exact_mod_cast Nat.pow_log_le_self 2 np.ne'
  have p' : (N:ℚ)<2^(Nat.log 2 N+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) N
  let E : ℤ := (Nat.log 2 N:ℤ)-K
  have z : (2:ℚ)^E=2^(Nat.log 2 N)/(2:ℚ)^K := by dsimp only [E]; rw [zpow_sub₀ (by norm_num),zpow_natCast,zpow_natCast]
  have l : (2:ℚ)^E≤N/2^K := z ▸ div_le_div_of_nonneg_right p (by positivity)
  have u : (N:ℚ)/2^K<2*2^E := by rw [z,mul_div_assoc']; rw [pow_succ] at p'; exact div_lt_div_of_pos_right (by linarith) (by positivity)
  change E=e; rcases lt_trichotomy E e with h|h|h
  · have pp := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) (show E+1≤e by omega); rw [zpow_add_one₀ (by norm_num)] at pp; linarith
  · exact h
  · have pp := zpow_le_zpow_right₀ (by norm_num : (1:ℚ)≤2) (show e+1≤E by omega); rw [zpow_add_one₀ (by norm_num)] at pp; linarith

theorem reserveOfSum {a b c x : ℚ} {A C Ka Kc D : ℕ} (ar : 2-a=A/(2:ℚ)^Ka) (cr : 2-c=C/(2:ℚ)^Kc)
    (kc : Kc≤D) (credit : pc A≤pc C) (top : b<x+1) (sum : a+b=c+(x+1-tick D)) : Reserve D (x+1-b) (pc C-pc A) := by
  intro τ ht
  let j := D-Kc
  have je : D=j+Kc := by dsimp [j]; omega
  let M := 2^j*C
  have eq : (x+1-b)+(A:ℚ)/2^Ka=(M:ℚ)/2^D+tick D := by
    have m : (M:ℚ)/2^D=(C:ℚ)/2^Kc := by dsimp only [M]; rw [je,pow_add]; push_cast; field_simp
    rw [m]; linarith
  have counts := SE1.cnt_add_dyadic (x+1-b) (by linarith) A Ka τ
  rw [eq,scaledCount M D _ (pos D) le_rfl _ ht.le] at counts
  have pop := pc_pow_mul j C
  change pc M=pc C at pop; omega

end
end FusibleNumber.TheoremC.ScreenProof
