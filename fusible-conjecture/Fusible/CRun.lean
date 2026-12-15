module
public import Fusible.CBarrier
public import Fusible.DepthMon
@[expose] public section
namespace FusibleNumber.TheoremC.RunDepth
open GapA2 Cell Splits RunWords
noncomputable section

private theorem beforeTop {v X : ℚ} (hv : IsFusible v) (hx : IsFusible X) (lt : v<X+1) :
    v+gapOf v < X+1 := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr lt) (show (1:ℚ)/2<1 by norm_num)
  rw [one_div_pow] at hm
  have near := window hx m
  have l : v<X+1-1/2^m := by linarith
  have g : v+gapOf v ≤ X+1-1/2^m := le_of_not_gt (fun h => (succ_eq hv).2 _ near ⟨l,h⟩)
  linarith [show (0:ℚ)<1/2^m by positivity]

theorem successor {q : ℚ} (ih : IH q) (D : ℕ) : ∀ {v}, depth v=D → IsFusible v →
    v+gapOf v<q → depth (v+gapOf v)=depth v := by
  induction D using Nat.strong_induction_on with
  | _ D rec =>
    intro v dv hv sq
    by_cases term : v<2
    · have top := beforeTop hv R2.one_fus (by linarith : v<(1:ℚ)+1)
      rw [depth_low term,depth_low (by linarith : v+gapOf v<2)]
    have v1 : 1≤v := by linarith
    have vq : v<q := by linarith [gapOf_pos v]
    let x := base v
    let y := x+gapOf x
    let n := idx v
    have iv : InIv x y v n := strip_spec v1
    obtain ⟨c,H,ce,He,_,_,_,_,_,_,_,eh,lo,hi⟩ := iv_facts iv
    obtain ⟨hr,hh⟩ := ih v hv vq _ _ _ iv
    change IsFusible (T v) at hr
    change hmax v=hmax (T v)+1 at hh
    have rp : T v = 2*v-1-c := by change partner x y v n=_; rw [partner,ce]; ring
    have win : InW x (T v) := (descent_value iv).2.2.2.1
    have top := beforeTop hr iv.1 win.2
    have gg : gapOf (T v)=2*gapOf v := by unfold gapOf; rw [hh,pow_succ (2:ℚ) (hmax (T v)+1)]; field_simp
    have siv : InIv x y (v+gapOf v) n := by
      refine ⟨iv.1,iv.2.1,iv.2.2.1,iv.2.2.2.1,by linarith [iv.2.2.2.2.1,gapOf_pos v],?_⟩
      rw [eh]; linarith
    have se : T (v+gapOf v)=T v+gapOf (T v) := by rw [gg,T_eq siv,T_eq iv,partner,partner]; ring
    have lt := T_lt v1
    have lt' := T_lt (show 1≤v+gapOf v by linarith [gapOf_pos v]); rw [se] at lt'
    have td := depth_step (le_of_not_gt term) (smaller_orbit ih _ hr (lt.trans vq)).1
    have sr : IsFusible (T v + gapOf (T v)) := (succ_eq hr).1
    have ds := depth_step (v := v+gapOf v) (by linarith [gapOf_pos v]) (se ▸ (smaller_orbit ih _ sr (lt'.trans sq)).1)
    rw [se] at ds
    have := rec (depth (T v)) (by omega) rfl hr (lt'.trans sq); omega

theorem run {q x : ℚ} (ih : IH q) (hx : IsFusible x) (j : ℕ) (lt : sj x j<q) : depth (sj x j)=depth x := by
  induction j with
  | zero => rw [sj_zero]
  | succ j rec =>
    rw [sj_succ hx] at lt ⊢
    rw [successor ih _ rfl (sj_fus hx j).1 lt,rec (by linarith [gapOf_pos (sj x j)])]

theorem firstSwap {x r b : ℚ} {n : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r)) (hn : 2 ≤ n)
    (hb : IsFusible b) (hbe : b = sj x n + r - sj x 1) : ∃ p, IsFusible p ∧ |p-T b|<1 ∧ r=(p+T b+1)/2 := by
  have hbu := b_lt_u hS le_rfl hbe
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set A := (1 : ℚ) / 2 ^ hmax x with hA
  have hrlo := hS.hrlo
  rw [pw_add, ← hA] at hrlo
  have hrhi := hS.hrhi
  rw [sj_eq, sj_eq, ← hA] at hbe
  have hA0 : 0 < A := by positivity
  have q2 : A / 2 ^ (m + 2) = A / 2 / 2 ^ m / 2 := by rw [pow_add]; field_simp
  have q1 : A / 2 / 2 ^ (m + 1) = A / 2 / 2 ^ m / 2 := by rw [pow_succ]; field_simp
  have hpos : 0 < A / 2 / 2 ^ m := by positivity
  have hA1 : A ≤ 1 := by rw [hA, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hm1 : A / 2 / 2 ^ m ≤ A / 2 := by
    have := div_pow_le (A := A / 2) (by positivity) (show 0 ≤ m by omega); rwa [pow_zero, div_one] at this
  rw [pow_one] at hbe
  have hiv : InIv x (x + A / 2) b m := succ_iv hS.hx hA (by rw [hbe, q2]; linarith)
    (by rw [hbe, q1, q2]; linarith)
  obtain ⟨ht, hbt⟩ := hIH b hb hbu x _ m hiv
  have htv : partner x (x + A / 2) b m = 2 * b - 1 - x - (2 - 1 / 2 ^ m) * (A / 2) := by
    rw [partner]; ring
  have e2 : (2 - 1 / 2 ^ m) * (A / 2) = A - A / 2 / 2 ^ m := by field_simp; try ring
  rw [e2] at htv
  rw [T_eq hiv]
  refine ⟨x,hS.hx,?_,?_⟩
  · rw [abs_lt, htv, hbe, q2]; constructor <;> linarith
  · rw [htv, hbe, q2]; linarith

theorem lateSwap {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hxs : IsSucc x)
    (hIH : IH (uOf x n r)) (hj : n < j) (hb : IsFusible b) (hsum : sj x j + b = sj x n + r)
    (hlow : b < x + 1 - 1 / 2 ^ (hmax x + n)) : ∃ p, IsFusible p ∧ |p-T b|<1 ∧ r=(p+T b+1)/2 := by
  obtain ⟨p, hp, hxp⟩ := hxs
  have hK : hmax x = hmax p + 1 := by rw [hxp]; unfold gapOf; exact hmax_succ hp
  have hxpA : x - p = 1 / 2 ^ hmax x := by
    rw [hK]; have : x - p = gapOf p := by rw [hxp]; ring
    rw [this]; rfl
  have e := b_eq rfl hsum
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hS.hn; omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  set A := (1 : ℚ) / 2 ^ hmax x with hA
  rw [pw_add, ← hA] at hlow
  have hA0 : 0 < A := by positivity
  have hAh : A ≤ 1 / 2 := by rw [hA, hK]; exact inv_pow_le_half (by omega)
  have hrlo := hS.hrlo
  rw [pw_add, ← hA] at hrlo
  have hrhi := hS.hrhi
  have pm1 : A / 2 ^ (m + 1) = A / 2 ^ m / 2 := by rw [pow_succ]; field_simp
  have pi1 : A / 2 ^ (i + 1) = A / 2 ^ i / 2 := by rw [pow_succ]; field_simp
  have hmi : A / 2 ^ i ≤ A / 2 ^ (m + 1) := div_pow_le hA0.le (by omega)
  have hi : A / 2 ^ i ≤ A / 2 := by have := div_pow_le hA0.le (show 1 ≤ i by omega); rwa [pow_one] at this
  have hm0 : A / 2 ^ m ≤ A := by have := div_pow_le hA0.le (show 0 ≤ m by omega); rwa [pow_zero, div_one] at this
  have hp0 : 0 < A / 2 ^ (i + 1) := by positivity
  -- b ∈ I_m(p), so IH at b
  have hiv : InIv p x b m := by
    refine ⟨hp, hS.hx, by linarith, fun w hw hmem => ?_, ?_, ?_⟩
    · have := gap hp w hw
      rw [hxp] at hmem; unfold gapOf at hmem; exact this hmem
    · (try rw [hxpA]); linarith
    · (try rw [hxpA]); linarith
  have hbu : b < uOf x (m + 1) r := by linarith [r_lt_u hS]
  obtain ⟨ht, hbt⟩ := hIH b hb hbu p x m hiv
  set t := partner p x b m with htdef
  have htv : t = 2 * b - 1 - p - (2 - 1 / 2 ^ m) * A := by rw [htdef, partner, hxpA]
  have hsi := sj_fus hS.hx i
  have hsie : sj x i = x + A - A / 2 ^ i := by rw [sj_eq]
  have hp' : p = x - A := by linarith
  have e2 : (2 - 1 / 2 ^ m) * A = 2 * A - A / 2 ^ m := by field_simp
  rw [T_eq hiv]
  refine ⟨sj x i,hsi.1,?_,?_⟩
  · change |sj x i-t|<1; rw [abs_lt, hsie, htv, e2, hp', e]; constructor <;> linarith
  · change r=(sj x i+t+1)/2; rw [hsie, htv, e2, hp', e]; linarith

theorem runJ {x r b : ℚ} {n j : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r)) (hj : n < j)
    (hb : IsFusible b) (hsum : sj x j + b = sj x n + r)
    (hbJ : x + 1 - 1 / 2 ^ (hmax x + n) ≤ b) : depth b ≤ depth r := by
  have e := b_eq rfl hsum
  rw [← pw_add, ← pw_add] at e
  have hHg := H_le_gap x hS.hn
  have hg := gapOf_pos x
  have hq0 : (0:ℚ) < 1 / 2 ^ (hmax x + j) := by positivity
  have hqH : (1:ℚ) / 2 ^ (hmax x + j) < 1 / 2 ^ (hmax x + n) :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  have hrlo := hS.hrlo
  have hrhi := hS.hrhi
  have hWr : InW x r := ⟨by linarith, hrhi⟩
  have hWb : InW x b := ⟨by linarith, by linarith⟩
  have hru := r_lt_u hS
  have hP : Pw (Edef x b) (Edef x r) := by
    rw [edef_run hsum, add_sub_assoc]
    apply Pw_runJ (by omega)
    · rw [edef_mul]; have : (0:ℚ) < 2 ^ (hmax x + 1) := by positivity
      exact mul_pos (by linarith) this
    · rw [edef_mul, ← pow_ratio (hmax x) j]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact DepthMon.main hIH _ hS.hx _ _ hb hS.hr hWr hWb.2 (Or.inr hWb.1.le) (by linarith) hru hP

/-- Earlier runs beyond the first swap: the image deficit has a nonempty
prefix on the 2H grid, with the doubled old deficit as its tail. -/
theorem early {q x b r : ℚ} {n j : ℕ} (hs : Setting x n r) (ih : IH q) (jj : 2≤j) (jn : j<n)
    (bF : IsFusible b) (bq : b<q) (rq : r<q) (sum : sj x j+b=sj x n+r) (b2 : 2≤b) : depth b≤depth r+1 := by
  let K := hmax x
  let A : ℚ := 1/2^K
  let H : ℚ := A/2^n
  let P : ℚ := A/2^j
  let d := x+1-r
  have be : b=r-H+P := by rw [sj_eq,sj_eq] at sum; dsimp [H,P,A,K]; linarith
  have a0 : 0<A := by dsimp [A]; positivity
  have H0 : 0<H := by dsimp [H]; positivity
  have P0 : 0<P := by dsimp [P]; positivity
  have hP : H≤P/2 := by
    have := div_pow_le a0.le (show j+1≤n by omega); rwa [pow_succ,← div_div] at this
  have p4 : P≤A/4 := by have := div_pow_le a0.le jj; norm_num at this; exact this
  have dh : d≤H := by have h := hs.hrlo; rw [pw_add] at h; dsimp [d,H,A,K]; linarith
  have d0 : 0<d := by dsimp [d]; linarith [hs.hrhi]
  have iv : InIv x (x+A/2) b 0 := succ_iv hs.hx rfl (by norm_num; dsimp [d] at dh; linarith)
    (by change b<x+A/2+1-A/2/2^(0+1); rw [zero_add,pow_one]; dsimp [d] at d0; linarith)
  let v := T b
  have ve : v=2*b-1-x-A/2 := by change T b=_; rw [T_eq iv,partner]; norm_num
  have vF : IsFusible v := by change IsFusible (T b); rw [T_eq iv]; exact (ih b bF bq _ _ _ iv).1
  have vl := (T_lt (show 1≤b by linarith)).trans bq
  have vd := depth_step b2 (smaller_orbit ih _ vF vl).1
  let k := K+(n-1)
  have ke : k+1=K+n := by dsimp [k]; omega
  have he : 2*H=1/2^k := by change 2*(1/2^K/2^n)=_; rw [←pw_add,←ke,pow_succ]; ring
  let B := x+1-v
  have pref : B-2*d=A/2-2*P+2*H := by dsimp only [B,d]; rw [ve,be]; ring
  have grA : EnxLimit.Grid (A/2) k := by
    have eq : A/2=1/2^(K+1) := by unfold A; rw [pow_succ]; ring
    rw [eq]; exact EnxLimit.gPow _ _ (by dsimp [k]; omega)
  have grP : EnxLimit.Grid P k  := by
    change EnxLimit.Grid (1/2^K/2^j) k
    rw [←pw_add]; exact EnxLimit.gPow _ _ (by dsimp [k]; omega)
  have gr : EnxLimit.Grid (B-2*d) k := by rw [pref,he,two_mul P]; exact EnxLimit.gAdd (EnxLimit.gSub grA (EnxLimit.gAdd grP grP)) (EnxLimit.gPow _ _ le_rfl)
  have pos : 0<B-2*d := by rw [pref]; linarith
  have word := GridProof.counts (i:=0) (B:=B) (R:=2*d) (d:=2*d) (by linarith) (by linarith)
    (k:=k) (by linarith) (by simp) (Or.inr ⟨gr,Or.inl (by linarith)⟩)
  have ww : Pw B d := by
    intro τ ht
    have eq : cnt d τ=cnt (2*d) (τ+1) := by
      convert cnt_scale (2*d) 1 τ using 1 <;> norm_num
    have mono := cnt_succ (2*d) τ
    have := word τ (by omega); omega
  have ivg := iv
  rw [show A/2=gapOf x by dsimp [A,K,gapOf]; rw [pow_succ]; ring] at ivg
  have win : InW x v := by change InW x (T b); rw [T_eq ivg]; exact (descent_value ivg).2.2.2.1
  have wh := H_le_gap x hs.hn
  rw [pw_add] at wh
  have wr : InW x r := ⟨by dsimp [d,H,A,K] at dh; linarith [gapOf_pos x],hs.hrhi⟩
  have := DepthMon.main ih _ hs.hx _ _ vF hs.hr wr win.2 (Or.inr win.1.le) vl rq (GridProof.abs_to_scaled ww)
  change depth b=depth v+1 at vd; omega

end
end FusibleNumber.TheoremC.RunDepth
