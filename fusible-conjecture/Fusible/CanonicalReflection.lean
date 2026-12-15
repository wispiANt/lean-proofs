module

public import Fusible.FrontierReflection

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
open Theorem6.GridCredit
noncomputable section

private theorem affine_in_window {F a : ℚ} {n : ℕ} (iv : InIv a (S a) F n) :
    T F = 2*F-1-(Z a-gapOf a/2^n) := by
  rw [T_eq iv]
  unfold partner Z
  have eq : S a-a=gapOf a := by dsimp [S]; ring
  rw [eq]
  ring

private theorem window_anchor {F a : ℚ} {n : ℕ} (iv : InIv a (S a) F n) :
    IsFusible (2*F-1-T F) := by
  obtain ⟨c,_,eq,_,fc,_⟩ := iv_facts iv
  have val : 2*F-1-T F=c := by rw [T_eq iv,partner,eq]; ring
  exact val.symm ▸ fc

/-- Small total canonical displacement lets a high split be reassociated
into an earlier priced split of the same parent. -/
theorem price_of_small_medial_displacement {P v F G : ℚ} {n : ℕ}
    (iv : InIv v (S v) P n) (s : Split P F G) (p : 21/8 ≤ P)
    (ih : IH P) (f1 : 1 ≤ F) (g1 : 1 ≤ G)
    (fhi : Z v ≤ F) (ghi : Z v ≤ G)
    (room : (F-T F+(G-T G))/2 ≤ Z v-(P-1)) :
    max (hmax F) (hmax G) ≤ hmax (ref P v n) := by
  let a := 2*F-1-T F
  let b := 2*G-1-T G
  let C := (a+b+1)/2
  let Y := (T F+T G+1)/2
  let d := (F-T F+(G-T G))/2
  have fl := s.left
  have gl := s.right
  have fv := (s.operand (Or.inl rfl)).2
  have gv := (s.operand (Or.inr rfl)).2
  have iF := strip_spec f1
  have iG := strip_spec g1
  have fc : IsFusible a := window_anchor iF
  have gc : IsFusible b := window_anchor iG
  have fi := ih F fl fv _ _ _ iF
  have gi := ih G gl gv _ _ _ iG
  change IsFusible (T F) ∧ hmax F=hmax (T F)+1 at fi
  change IsFusible (T G) ∧ hmax G=hmax (T G)+1 at gi
  have disF := T_lt f1
  have disG := T_lt g1
  have vF : F < P := fv
  have vG : G < P := gv
  have sum := s.value
  have high : Z v = z P := by
    have bs := base_spec (f1.trans vF.le)
    have lo : v ≤ P-1 := by linarith [Band.base_add_one_le iv]
    have hi : P-1 < S v := by
      have up := iv.2.2.2.2.2
      have pos : 0 < (S v-v)/2^(n+1) := div_pos (sub_pos.mpr iv.2.2.1) (by positivity)
      linarith
    have e : base P=v := by
      apply le_antisymm _ (bs.2.2 v iv.1 lo)
      by_contra! bad
      exact iv.2.2.2.1 _ bs.1 ⟨bad,bs.2.1.trans_lt hi⟩
    change Z v=Z (base P)
    rw [e]
  change d ≤ Z v-(P-1) at room
  have c : C=P-1+d := by dsimp [C,a,b,d]; linarith
  have y : Y=P-d := by dsimp [Y,d]; linarith
  have fd : 0 < d := by dsimp [d]; linarith
  have ld : d < 1 := by dsimp [d] at room ⊢; linarith
  have l1 : |a-b|<1 := by
    rw [abs_lt]
    dsimp only [a,b]
    dsimp only [d] at room
    constructor <;> linarith
  have l2 : |T F-T G|<1 := by
    rw [abs_lt]
    dsimp only [d] at room
    constructor <;> linarith
  have l3 : |C-Y|<1 := by rw [abs_lt]; constructor <;> linarith
  have vC : IsFusible C := IsFusible.fuse _ _ fc gc l1
  have vY := Splits.fuse_lb fi.1 gi.1 l2 (rfl : Y=(T F+T G+1)/2)
  have occ : IsFusible P := sum ▸ IsFusible.fuse _ _ fl gl s.valid
  let r := ref P v n
  have cap : hmax Y ≤ hmax r := by
    by_cases strict : C < Z v
    · have alt : Split P C Y := ⟨vC,vY.1,l3,by linarith⟩
      have est := (nonHighBounds occ ih p alt (high ▸ strict)).2
      rw [T_eq iv] at est
      exact est
    · have ce : C=Z v := by linarith
      have de : d=Z v-(P-1) := by linarith
      have fr : IsFusible r := membership occ iv ih
      let K := hmax r
      let u := bit (K+1)
      have hu : 0<u := bit_pos _
      have anchor := ref_resolves_anchor iv fr
      change hmax v+n+1 ≤ K at anchor
      have hw : gapOf v/2^n=bit (hmax v+n+1) := by
        unfold gapOf bit; rw [show hmax v+n+1=hmax v+1+n by omega,pow_add]; ring
      have gr := Splits.gridF fr (m := K) le_rfl
      have gy : EnxLimit.Grid Y K := by
        have eq : Y=r-gapOf v/2^n := by
          have ar := affine_in_window iv
          rw [T_eq iv] at ar
          dsimp only [r]
          linarith
        rw [eq,hw]
        exact gSub gr (gPow _ _ anchor)
      have gu := gPow (K+1) (K+1) le_rfl
      have gz : EnxLimit.Grid (Z v) (K+1) := by
        rw [show Z v=v+bit (hmax v) by unfold Z; rw [Splits.two_gap]]
        exact gAdd (Splits.gridF iv.1 (by omega)) (gPow _ _ (by omega))
      have pu : u < gapOf v := Theorem6.bit_lt (by omega : hmax v+1<K+1)
      have hd : u<d := by
        have hi := iv.2.2.2.2.2
        have width : 0 < (S v-v)/2^(n+1) := div_pos (sub_pos.mpr iv.2.2.1) (by positivity)
        change P < S v+1-(S v-v)/2^(n+1) at hi
        dsimp only [S,Z] at de hi
        linarith
      by_contra! tall
      have gyu := gAdd (gUp gy (Nat.le_succ _)) gu
      have fY : IsFusible Y := vY.1
      have gap : gapOf Y ≤ u := Theorem6.bit_le (by omega : K+1≤hmax Y+1)
      have raised : IsFusible (Y+u) :=
        Shape.rounded (g := S Y) (succ_eq fY).1 gyu
          (by linarith [fY.nonneg])
          (by change Y+u-bit (K+1)<Y+gapOf Y; dsimp only [u]; linarith [gapOf_pos Y])
          (by change Y+gapOf Y<Y+u+bit (K+1); change gapOf Y ≤ bit (K+1) at gap; dsimp only [u]; linarith)
      have step : u<bit K := Theorem6.bit_lt (Nat.lt_succ_self _)
      have gain := right_grid_gain ih (by linarith : 1 ≤ Y) gy raised
        (by linarith : Y<Y+u) (by linarith : Y+u<Y+bit K) (by linarith : Y+u<P)
      have lowered : IsFusible (C-u) := ce.symm ▸
        (show IsFusible (Z v-u) from limit_sub_grid (SE1.runlim_ns iv.1).1
          (SE1.runlim_ns iv.1).2.1 (SE1.runlim_ns iv.1).2.2 gz)
      have alt : Split P (C-u) (Y+u) :=
        ⟨lowered,raised,by rw [abs_lt]; constructor <;> linarith,by linarith⟩
      have bound := (nonHighBounds occ ih p alt (by linarith)).2
      rw [T_eq iv] at bound
      change hmax (Y+u) ≤ hmax r at bound
      omega
  change hmax Y ≤ hmax (ref P v n) at cap
  exact max_le (by omega) (by omega)

/-- If the two windows adjoining a fixed split are a last strip at the left
operand's roof and a fixed strip on the right, the image center varies by
one binary place. -/
theorem canonical_right_roof_center {P F G a b : ℚ} {i j : ℕ}
    (s : Split P F G) (ivF : InIv a (S a) F i) (ivG : InIv b (S b) G j) :
    let X := 2*P-(Z a+(Z b-gapOf b/2^j)+1)/2-1
    let k := hmax a+i+2
    (T F+T G+1)/2 = X+bit k ∧ bit k < S a+1-F := by
  intro X k
  have h := affine_in_window ivF
  have h' := affine_in_window ivG
  have dx : gapOf a/2^i=2*bit k := by
    dsimp [gapOf,k,bit]
    rw [show hmax a+i+2=hmax a+1+i+1 by omega,pow_succ,pow_add]
    ring
  have hi := ivF.2.2.2.2.2
  have eq : (S a-a)/2^(i+1)=bit k := by
    have ee : S a-a=gapOf a := by dsimp [S]; ring
    rw [ee,pow_succ,div_mul_eq_div_div,dx]; ring
  rw [eq] at hi
  refine ⟨?_,by linarith⟩
  dsimp only [X]
  linarith [s.value]

/-- A legal canonical re-pairing whose center is on the right of a fixed grid
point cannot occur inside the gap immediately after that point. -/
theorem canonical_roof_index_bound {P F G a b : ℚ} {i j t : ℕ}
    (s : Split P F G) (ih : IH P)
    (ivF : InIv a (S a) F i) (ivG : InIv b (S b) G j)
    (legal : |T F-T G|<1)
    (grid : EnxLimit.Grid (2*P-(Z a+(Z b-gapOf b/2^j)+1)/2-1) t)
    (nonneg : 0 ≤ 2*P-(Z a+(Z b-gapOf b/2^j)+1)/2-1)
    (fine : t < hmax a+i+2) :
    hmax a+i+2 ≤ hmax (2*P-(Z a+(Z b-gapOf b/2^j)+1)/2-1)+1 := by
  let X := 2*P-(Z a+(Z b-gapOf b/2^j)+1)/2-1
  let k := hmax a+i+2
  have e := (canonical_right_roof_center s ivF ivG).1
  change (T F+T G+1)/2=X+bit k at e
  have f := ih F s.left (s.operand (Or.inl rfl)).2 _ _ _ ivF
  have g := ih G s.right (s.operand (Or.inr rfl)).2 _ _ _ ivG
  rw [← T_eq ivF] at f
  rw [← T_eq ivG] at g
  have fy := (Splits.fuse_lb f.1 g.1 legal e.symm).1
  have sm : bit k < bit t := Theorem6.bit_lt fine
  have fx : IsFusible X := Shape.rounded fy grid nonneg
    (by change X-bit t<X+bit k; linarith [bit_pos t,bit_pos k])
    (by change X+bit k<X+bit t; linarith)
  by_contra! bad
  have less : bit k < gapOf X := Theorem6.bit_lt bad
  exact (succ_eq fx).2 _ fy ⟨by linarith [bit_pos k],by change X+bit k < X+gapOf X; linarith⟩

/-- A fixed limit reflects the varying bit in a family of canonical centers.
The resulting fusion prices both operands regardless of their denominations. -/
theorem price_of_canonical_roof_reflection {P F G a b A V R : ℚ} {i j t : ℕ}
    (s : Split P F G) (ih : IH P)
    (ivF : InIv a (S a) F i) (ivG : InIv b (S b) G j)
    (legal : |T F-T G|<1)
    (lim : Limit A) (grid : EnxLimit.Grid A t)
    (radius : S a+1-F ≤ bit t)
    (clearance : |(2*P-(Z a+(Z b-gapOf b/2^j)+1)/2-1)-A|+2*bit t ≤ 1)
    (center : V=((2*P-(Z a+(Z b-gapOf b/2^j)+1)/2-1)+A+1)/2)
    (price : hmax V ≤ hmax R+1) :
    max (hmax F) (hmax G) ≤ hmax R := by
  let X := 2*P-(Z a+(Z b-gapOf b/2^j)+1)/2-1
  let k := hmax a+i+2
  obtain ⟨e,near⟩ := canonical_right_roof_center s ivF ivG
  change (T F+T G+1)/2=X+bit k at e
  change bit k<S a+1-F at near
  have f := ih F s.left (s.operand (Or.inl rfl)).2 _ _ _ ivF
  have g := ih G s.right (s.operand (Or.inr rfl)).2 _ _ _ ivG
  rw [← T_eq ivF] at f
  rw [← T_eq ivG] at g
  have fy := Splits.fuse_lb f.1 g.1 legal e.symm
  have fine : t ≤ k := by
    by_contra! bad
    have comp := Theorem6.bit_le bad.le
    change bit t ≤ bit k at comp
    linarith
  have legal' : |X+bit k-(A-bit k)|<1 := by
    change |X-A|+2*bit t ≤ 1 at clearance
    rw [abs_lt]
    constructor <;> linarith [neg_abs_le (X-A),le_abs_self (X-A),bit_pos k]
  have bound := reflect_right_bit lim (gUp grid fine) fy.1 legal' center
  exact max_le (by omega) (by omega)

/-- Canonical windows valid throughout a half-open interval. Each step doubles
the offset, so the final affine map is independent of the input denominator. -/
inductive AffineWindowTrace : ℚ → ℚ → ℕ → ℚ → Prop
  | nil (L w : ℚ) : AffineWindowTrace L w 0 L
  | step {L w a V : ℚ} {n d : ℕ}
      (atLeft : InIv a (S a) L n)
      (atRight : L+w ≤ S a+1-(S a-a)/2^(n+1))
      (tail : AffineWindowTrace (ref L a n) (2*w) d V) :
      AffineWindowTrace L w (d+1) V

/-- All occupied members of a fixed chart have the same height difference
from their affine images. The induction is used only below its parent. -/
theorem AffineWindowTrace.price {P L w V δ : ℚ} {d : ℕ} (trace : AffineWindowTrace L w d V)
    (ih : IH P) (δlo : 0 ≤ δ) (δhi : δ < w) (occ : IsFusible (L+δ)) (lt : L+δ < P) :
    IsFusible (V+2^d*δ) ∧ hmax (L+δ)=hmax (V+2^d*δ)+d ∧ V+2^d*δ≤L+δ := by
  induction trace generalizing δ with
  | nil L w => simpa using occ
  | @step L w a V n d left right tail rec =>
    have iv : InIv a (S a) (L+δ) n :=
      ⟨left.1,left.2.1,left.2.2.1,left.2.2.2.1,
        left.2.2.2.2.1.trans (by linarith),by linarith⟩
    have val : T (L+δ)=ref L a n+2*δ := by
      rw [T_eq iv]
      unfold ref partner
      ring
    have lower := T_lt (by linarith [Band.base_add_one_le iv,iv.1.nonneg] : 1 ≤ L+δ)
    have next := ih _ occ lt _ _ _ iv
    rw [← T_eq iv,val] at next
    rw [val] at lower
    have result := rec (δ := 2*δ) (by linarith) (by linarith) next.1 (lower.trans lt)
    have e : V+2^(d+1)*δ=V+2^d*(2*δ) := by rw [pow_succ]; ring
    rw [e]
    exact ⟨result.1,by omega,result.2.2.trans lower.le⟩

/-- When a translated split center uses one more canonical window than the
reference and both charts meet, the fusion's height increment pays for the
extra window, uniformly over the shared suffix. -/
theorem price_of_convergent_charts {P L U w V δ : ℚ} {d : ℕ} (ih : IH P)
    (source : AffineWindowTrace L w (d+1) V) (target : AffineWindowTrace U (2*w) d V)
    (δlo : 0 ≤ δ) (δhi : δ < w)
    (left : IsFusible (L+δ)) (right : IsFusible (U+2*δ))
    (leftP : L+δ < P) (rightP : U+2*δ < P) :
    hmax (L+δ) = hmax (U+2*δ)+1 := by
  have hs := (source.price ih δlo δhi left leftP).2.1
  have ht := (target.price ih (by linarith : 0 ≤ 2*δ) (by linarith : 2*δ < 2*w) right rightP).2.1
  have val : V+2^(d+1)*δ=V+2^d*(2*δ) := by rw [pow_succ]; ring
  rw [val] at hs
  omega

private theorem coarse_count_retain {E t : ℚ} {a k : ℕ} (grid : EnxLimit.Grid E a)
    (t0 : 0 ≤ t) (ts : t<bit a) (ka : k≤a) :
    GapA2.cnt (E-t) (-(k:ℤ)) = GapA2.cnt E (-(k:ℤ)) := by
  rw [Cell.cnt_neg,Cell.cnt_neg]
  let z := ⌈(E-t)*2^k⌉
  have pow : (0:ℚ)<2^k := by positivity
  have above : E-t ≤ (z:ℚ)/2^k := (le_div_iff₀ pow).mpr (Int.le_ceil _)
  have gz : EnxLimit.Grid ((z:ℚ)/2^k) a := gUp ⟨z,rfl⟩ ka
  have edge : E ≤ (z:ℚ)/2^k := by
    by_contra! bad
    have step := gStep gz grid bad
    change (z:ℚ)/2^k+bit a≤E at step
    linarith
  have eq : ⌈(E-t)*2^k⌉ = ⌈E*2^k⌉ := le_antisymm
    (Int.ceil_le_ceil (mul_le_mul_of_nonneg_right (by linarith) pow.le))
    (Int.ceil_le.mpr ((le_div_iff₀ pow).mp edge))
  rw [eq]

private theorem fine_count_shared {E t : ℚ} {a k : ℕ} (grid : EnxLimit.Grid E a)
    (E0 : 0 < E) (t0 : 0 ≤ t) (ts : t<bit a) (ak : a≤k) :
    GapA2.cnt (E-t) (-(k:ℤ)) =
      GapA2.cnt E (-(a:ℤ)) + GapA2.cnt (bit a-t) (-(k:ℤ)) := by
  obtain ⟨z,hz⟩ := grid
  have q : E*2^a = (z:ℚ) := (eq_div_iff (by positivity : (2:ℚ)^a ≠ 0)).mp hz
  have zp : 0 < z := by exact_mod_cast (show (0:ℚ)<z by rw [←q]; positivity)
  have htot : (2:ℚ)^(k-a)*2^(-(k:ℤ)) = bit a := by
    rw [← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℚ)≠0)]
    have h : (((k-a : ℕ):ℤ)) - k = -(a:ℤ) := by omega
    change (2:ℚ)^((((k-a : ℕ):ℤ)) - k) = bit a
    rw [h,zpow_neg,zpow_natCast]
    exact (one_div _).symm
  have tail : 0 < bit a-t := by linarith
  have tailMax : bit a-t ≤ (2:ℚ)^(k-a)*2^(-(k:ℤ)) := by rw [htot]; linarith
  have calcE : (((z-1).toNat:ℕ):ℚ)*bit a+(bit a-t) = E-t := by
    rw [show (((z-1).toNat:ℕ):ℚ)=((z-1:ℤ):ℚ) by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z-1)]
    rw [hz]; push_cast; unfold bit; ring
  have count := cnt_split (z-1).toNat (k-a) (-(k:ℤ)) (bit a-t) tail tailMax
  rw [htot,calcE] at count
  rwa [Cell.cnt_neg E, q, Int.ceil_intCast]

/-- A common rightward dyadic suffix preserves every prefix inequality
and all the terminal credit. -/
theorem prefix_credit_common_suffix {N a b c : ℕ} {x y t : ℚ}
    (credit : PrefixCredit N x y a c) (xt : x < (N:ℚ)+1) (yt : y < (N:ℚ)+1)
    (ab : a≤b) (grid : EnxLimit.Grid t b) (t0 : 0≤t) (ts : t<bit a) :
    PrefixCredit N (x+t) (y+t) b c := by
  let E := (N:ℚ)+1-x
  let D := (N:ℚ)+1-y
  have e0 : 0<E := by dsimp only [E]; linarith
  have d0 : 0<D := by dsimp only [D]; linarith
  change EnxLimit.Grid E a ∧ EnxLimit.Grid D a ∧
    (∀ k≤a, GapA2.cnt D (-(k:ℤ)) ≤ GapA2.cnt E (-(k:ℤ))) ∧
    GapA2.cnt D (-(a:ℤ))+c ≤ GapA2.cnt E (-(a:ℤ)) at credit
  obtain ⟨eg,dg,pre,amount⟩ := credit
  have e : (N:ℚ)+1-(x+t) = E-t := by dsimp only [E]; ring
  have d : (N:ℚ)+1-(y+t) = D-t := by dsimp only [D]; ring
  unfold PrefixCredit
  rw [e,d]
  refine ⟨gSub (gUp eg ab) grid,gSub (gUp dg ab) grid,?_,?_⟩
  · intro k _
    rcases le_or_gt k a with ka | ka
    · rw [coarse_count_retain eg t0 ts ka,coarse_count_retain dg t0 ts ka]
      exact pre k ka
    · rw [fine_count_shared eg e0 t0 ts ka.le,fine_count_shared dg d0 t0 ts ka.le]
      omega
  · rw [fine_count_shared eg e0 t0 ts ab,fine_count_shared dg d0 t0 ts ab]
    omega

/-- Two synchronized affine charts can be compared by a finite prefix test
at their endpoints. The common suffix may have arbitrary precision. -/
theorem price_of_affine_prefix_credit {P L U w V W δ : ℚ} {d N a c : ℕ} (ih : IH P)
    (source : AffineWindowTrace L w (d+1) V) (target : AffineWindowTrace U (2*w) d W)
    (δlo : 0 ≤ δ) (δhi : δ < w)
    (left : IsFusible (L+δ)) (right : IsFusible (U+2*δ))
    (leftP : L+δ < P) (rightP : U+2*δ < P)
    (n1 : 1≤N) (nV : (N:ℚ)≤V) (rank : V<W)
    (room : W+bit a ≤ (N:ℚ)+1) (keep : (2:ℚ)^(d+1)*w ≤ bit a)
    (credit : PrefixCredit N V W a c) :
    hmax (L+δ)+c ≤ hmax (U+2*δ)+1 := by
  let t : ℚ := 2^(d+1)*δ
  have val : t=2^d*(2*δ) := by dsimp only [t]; rw [pow_succ]; ring
  have ts : t<bit a := (mul_lt_mul_of_pos_left δhi (by positivity)).trans_le keep
  have t0 : 0≤t := mul_nonneg (by positivity) δlo
  obtain ⟨fs,es,_⟩ := source.price ih δlo δhi left leftP
  obtain ⟨ft,et,leU⟩ := target.price ih (by linarith : 0 ≤ 2*δ) (by linarith : 2*δ < 2*w) right rightP
  rw [←val] at ft et leU
  have lp : V+t < (N:ℚ)+1 := by linarith
  have rp : W+t < (N:ℚ)+1 := by linarith
  have st : S (V+t) ≤ W+t := by
    by_contra! bad
    exact (succ_eq fs).2 _ ft ⟨by linarith, bad⟩
  have dest : W+t < P := leU.trans_lt rightP
  let b := max a (hmax (V+t))
  have ga : EnxLimit.Grid V a := by
    have ck := credit.1
    have gn : EnxLimit.Grid (((N:ℚ)+1)) a := gUp ⟨(N:ℤ)+1,by push_cast; simp⟩ (Nat.zero_le a)
    convert gSub gn ck using 1
    ring
  have gt : EnxLimit.Grid t b := by
    convert gSub (Splits.gridF fs (le_max_right _ _)) (gUp ga (le_max_left _ _)) using 1
    ring
  have suff := prefix_credit_common_suffix credit (by linarith : V<(N:ℚ)+1)
    (by linarith : W<(N:ℚ)+1) (le_max_left _ _) gt t0 ts
  have cmp := prefix_height_credit ih n1 fs ft (by linarith) (by linarith) lp rp (st.trans_lt dest) suff
  change hmax (L+δ)=hmax (V+t)+(d+1) at es
  change hmax (V+t)+c ≤ hmax (W+t) at cmp
  omega


/-- The canonical affine charts can also be traversed backwards without a
smaller-point assumption, by fusing their prescribed anchors. -/
theorem AffineWindowTrace.inverse {L w V t : ℚ} {d : ℕ} (trace : AffineWindowTrace L w d V)
    (t0 : 0≤t) (tw : t<w) (occ : IsFusible (V+2^d*t)) : IsFusible (L+t) := by
  induction trace generalizing t with
  | nil L w => simpa using occ
  | @step L w a V n d left right tail rec =>
    have lo : Theorem6.edge a n ≤ L+t := by
      have bound : Theorem6.edge a n ≤ L := by
        simpa only [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using left.2.2.2.2.1
      linarith
    have hi : L+t < Theorem6.edge a (n+1) := by
      have bound : L+w ≤ Theorem6.edge a (n+1) := by
        simpa only [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using right
      linarith
    apply Theorem6.inverse_window left.1 lo hi
    have e : partner a (S a) (L+t) n = ref L a n+2*t := by unfold ref partner; ring
    rw [e]
    apply rec (by linarith) (by linarith)
    have eq : V+2^(d+1)*t = V+2^d*(2*t) := by rw [pow_succ]; ring
    rwa [eq] at occ

private theorem prefix_numerator_count {E : ℚ} {a k : ℕ} {w : Theorem6.Word}
    (g : EnxLimit.Grid E a) (ord : Theorem6.Ordered w) (eq : Theorem6.value w=E-bit a)
    (ka : k≤a) : Theorem6.cnt w k = GapA2.cnt E (-(k:ℤ)) := by
  let A : ℚ := (Theorem6.num w k:ℚ)/2^k
  have decomp : A+Theorem6.value (Theorem6.fine w k)=E-bit a :=
    (Theorem6.num_eq_numerator w k).trans eq
  have small : Theorem6.value (Theorem6.fine w k)<bit k :=
    Theorem6.value_lt (Theorem6.fine_ordered ord k).1
      (fun i hi => ((Theorem6.fine_ordered ord k).2 i hi).1)
  have lo : A<E := by linarith [Theorem6.value_nonneg (Theorem6.fine w k),bit_pos a]
  have top : E≤A+bit k := by
    have gA : EnxLimit.Grid (A+bit k) a := gUp ⟨(Theorem6.num w k:ℤ)+1,
      by dsimp only [A,bit]; push_cast; ring⟩ ka
    have step := gStep (gSub g (gPow _ _ le_rfl)) gA (by linarith : E-bit a<A+bit k)
    change E-bit a+bit a≤A+bit k at step
    linarith
  have pow : (0:ℚ)<2^k := by positivity
  have eceil : ⌈E*2^k⌉=(Theorem6.num w k:ℤ)+1 := by
    rw [Int.ceil_eq_iff]
    have le1 := (div_lt_iff₀ pow).mp lo
    have le2 := (le_div_iff₀ pow).mp (show E≤((Theorem6.num w k:ℚ)+1)/2^k by
      rw [add_div]; exact top)
    push_cast
    constructor <;> linarith
  rw [Cell.cnt_neg,eceil,add_sub_cancel_right,Int.toNat_natCast,Theorem6.pc_num ord]

private theorem pre_count (w : Theorem6.Word) (k : ℕ) :
    Theorem6.pre k w = Theorem6.cnt w k := by
  induction w with
  | nil => rfl
  | cons i w rec =>
    by_cases e : i≤k <;> simp [Theorem6.pre_cons,Theorem6.cnt_cons,e,rec,Nat.add_comm]

/-- In an integer band above one, a strictly positive common suffix lets
finite prefix dominance transfer occupancy to the other endpoint. -/
theorem occupancy_of_prefix_suffix {P x y t : ℚ} {N a b c : ℕ}
    (ih : IH P) (n2 : 2≤N) (nx : (N:ℚ)≤x) (ny : (N:ℚ)≤y)
    (xt : x<(N:ℚ)+1) (yt : y<(N:ℚ)+1)
    (credit : PrefixCredit N x y a c)
    (ab : a≤b) (gt : EnxLimit.Grid t b) (t0 : 0<t) (ts : t<bit a)
    (f : IsFusible (x+t)) (fp : x+t<P) : IsFusible (y+t) := by
  let E := (N:ℚ)+1-x
  let D := (N:ℚ)+1-y
  have e0 : 0<E := by dsimp only [E]; linarith
  have d0 : 0<D := by dsimp only [D]; linarith
  change EnxLimit.Grid E a ∧ EnxLimit.Grid D a ∧
    (∀ k≤a, GapA2.cnt D (-(k:ℤ))≤GapA2.cnt E (-(k:ℤ))) ∧ _ at credit
  obtain ⟨eg,dg,order,_⟩ := credit
  have e1 := gStep (u := (0:ℚ)) ⟨0,by simp⟩ eg e0
  have d1 := gStep (u := (0:ℚ)) ⟨0,by simp⟩ dg d0
  simp only [zero_add] at e1 d1
  change bit a≤E at e1
  change bit a≤D at d1
  have ehi : E-bit a<bit 0 := by
    rw [show bit 0=1 by norm_num [bit]]
    dsimp only [E]; linarith [bit_pos a]
  have dhi : D-bit a<bit 0 := by
    rw [show bit 0=1 by norm_num [bit]]
    dsimp only [D]; linarith [bit_pos a]
  obtain ⟨u,uo,ue,ub⟩ := Theorem6.digits_of_grid a 0 (E-bit a)
    (by simpa using gSub eg (gPow a a le_rfl)) (by linarith) ehi
  obtain ⟨v,vo,ve,vb⟩ := Theorem6.digits_of_grid a 0 (D-bit a)
    (by simpa using gSub dg (gPow a a le_rfl)) (by linarith) dhi
  have tail : 0 < bit a-t := by linarith
  obtain ⟨w,wo,we,wb⟩ := Theorem6.digits_of_grid (b-a) a (bit a-t)
    (by simpa [Nat.add_sub_of_le ab] using gSub (gPow a b ab) gt) tail.le (by linarith)
  have hu : ∀ i ∈ u, i≤a := fun i hi => by have := (ub i hi).2; omega
  have hv : ∀ i ∈ v, i≤a := fun i hi => by have := (vb i hi).2; omega
  have valid (p : Theorem6.Word) (po : Theorem6.Ordered p) (p0 : ∀ i∈p,0<i)
      (pa : ∀ i∈p,i≤a) : Theorem6.Valid (p++w) := by
    have ord := List.pairwise_append.mpr ⟨po,wo,fun i hi j hj => (pa i hi).trans_lt (wb j hj).1⟩
    have positive : ∀ i∈p++w,0<i := by
      intro i hi
      rcases List.mem_append.mp hi with hl | hr
      · exact p0 i hl
      · have := (wb i hr).1; omega
    have neu : w≠[] := by intro bad; rw [bad,Theorem6.value_nil] at we; linarith
    exact ⟨⟨ord,positive⟩,by simp [neu]⟩
  have uw := valid u uo (fun i hi => (ub i hi).1) hu
  have vw := valid v vo (fun i hi => (vb i hi).1) hv
  have dom : Theorem6.Flat (u++w) (v++w) := by
    apply Theorem6.WDL.dom_iff_flat.mp
    apply Theorem6.dom_of_pre vw.1.1 uw.1.1
    intro k
    rw [pre_count,pre_count,Theorem6.cnt_append,Theorem6.cnt_append]
    apply Nat.add_le_add_right
    have bound : Theorem6.cnt v a ≤ Theorem6.cnt u a := by
      rw [prefix_numerator_count dg vo ve le_rfl,prefix_numerator_count eg uo ue le_rfl]
      exact order a le_rfl
    by_cases small : k≤a
    · rw [prefix_numerator_count dg vo ve small,prefix_numerator_count eg uo ue small]
      exact order k small
    · rw [Theorem6.cnt_all (fun i hi => (hv i hi).trans (by omega)),
        Theorem6.cnt_all (fun i hi => (hu i hi).trans (by omega))]
      rw [Theorem6.cnt_all hv,Theorem6.cnt_all hu] at bound
      exact bound
  have source : Theorem6.Point N (u++w)=x+t := by
    unfold Theorem6.Point; rw [Theorem6.value_append,ue,we]; dsimp only [E]; ring
  have target : Theorem6.Point N (v++w)=y+t := by
    unfold Theorem6.Point; rw [Theorem6.value_append,ve,we]; dsimp only [D]; ring
  have nP : (N:ℚ)<P := by linarith
  have rule := (Theorem6.repaired_theorem6.2.2 P N n2 nP ih).2.2.1
  exact target ▸ (rule.1 _ _ uw vw (source.symm ▸ fp) (source.symm ▸ f)).1 dom

/-- An occupied translated center supplies the reference's occupancy via
the shared suffix, with no induction call at the reference. -/
theorem occupancy_of_affine_prefix {P L U w V W δ : ℚ} {d N a c : ℕ} (ih : IH P)
    (source : AffineWindowTrace L w (d+1) V) (target : AffineWindowTrace U (2*w) d W)
    (δlo : 0 < δ) (δhi : δ < w) (left : IsFusible (L+δ)) (leftP : L+δ < P)
    (n2 : 2≤N) (nV : (N:ℚ)≤V) (nW : (N:ℚ)≤W)
    (vhi : V<(N:ℚ)+1) (whi : W<(N:ℚ)+1) (keep : (2:ℚ)^(d+1)*w ≤ bit a)
    (credit : PrefixCredit N V W a c) : IsFusible (U+2*δ) := by
  let t : ℚ := 2^(d+1)*δ
  have val : t=2^d*(2*δ) := by dsimp only [t]; rw [pow_succ]; ring
  have ts : t<bit a := (mul_lt_mul_of_pos_left δhi (by positivity)).trans_le keep
  have t0 : 0<t := mul_pos (by positivity) δlo
  obtain ⟨fs,_,vs⟩ := source.price ih δlo.le δhi left leftP
  change IsFusible (V+t) at fs
  change V+t≤L+δ at vs
  let b := max a (hmax (V+t))
  have ga : EnxLimit.Grid V a := by
    have ck := credit.1
    have gn : EnxLimit.Grid (((N:ℚ)+1)) a := gUp ⟨(N:ℤ)+1,by push_cast; simp⟩ (Nat.zero_le a)
    convert gSub gn ck using 1
    ring
  have gt : EnxLimit.Grid t b := by
    convert gSub (Splits.gridF fs (le_max_right _ _)) (gUp ga (le_max_left _ _)) using 1
    ring
  have result := occupancy_of_prefix_suffix ih n2 nV nW vhi whi credit
    (le_max_left _ _) gt t0 ts fs (vs.trans_lt leftP)
  rw [val] at result
  exact target.inverse (by linarith) (by linarith) result


private theorem first_center_base : IsFusible (2017/1024:ℚ) ∧ gapOf (2017/1024:ℚ)=1/16384 := by
  have digits : Theorem6.Digits [6,7,8,9,10] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have info := Theorem6.level_one_height digits
  have f := info.1.mpr (by decide)
  have ht := info.2.2 f
  have e : Theorem6.Point 1 [6,7,8,9,10]=2017/1024 := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [e] at f ht
  norm_num [Theorem6.endBit] at ht
  exact ⟨f,by unfold gapOf; rw [ht]; norm_num⟩

private theorem first_center_next_base : IsFusible (32271/16384:ℚ) ∧ gapOf (32271/16384:ℚ)=1/131072 := by
  have digits : Theorem6.Digits [6,7,8,9,10,14] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have info := Theorem6.level_one_height digits
  have f := info.1.mpr (by decide)
  have ht := info.2.2 f
  have e : Theorem6.Point 1 [6,7,8,9,10,14]=32271/16384 := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [e] at f ht
  norm_num [Theorem6.endBit] at ht
  exact ⟨f,by unfold gapOf; rw [ht]; norm_num⟩

private theorem first_center_trace :
    AffineWindowTrace (3041/1024) (1/524288) 2 (389239/131072) := by
  have first : InIv (2017/1024) (S (2017/1024)) (3041/1024) 0 := by
    apply iv_of first_center_base.1 <;> rw [first_center_base.2] <;> norm_num
  have ea : ref (3041/1024) (2017/1024) 0 = 48655/16384 := by
    dsimp [ref,partner,S]; rw [first_center_base.2]; norm_num
  have second : InIv (32271/16384) (S (32271/16384)) (48655/16384) 0 := by
    apply iv_of first_center_next_base.1 <;> rw [first_center_next_base.2] <;> norm_num
  have eb : ref (48655/16384) (32271/16384) 0 = 389239/131072 := by
    dsimp [ref,partner,S]; rw [first_center_next_base.2]; norm_num
  apply AffineWindowTrace.step first
  · dsimp [S]; rw [first_center_base.2]; norm_num
  rw [ea,show (2:ℚ)*(1/524288)=1/262144 by norm_num]
  apply AffineWindowTrace.step second
  · dsimp [S]; rw [first_center_next_base.2]; norm_num
  rw [eb]
  exact AffineWindowTrace.nil _ _

private theorem first_reference_trace :
    AffineWindowTrace (6145/2048) (1/262144) 1 (6143/2048) := by
  have gap : gapOf (2:ℚ)=1/1024 := by unfold gapOf; rw [Theorem6.LemmaT.hmax_two]; norm_num
  have iv : InIv 2 (S 2) (6145/2048) 1 := by
    apply iv_of Band.two_limit'.1 <;> rw [gap] <;> norm_num
  apply AffineWindowTrace.step iv
  · dsimp [S]; rw [gap]; norm_num
  have val : ref (6145/2048) 2 1 = 6143/2048 := by
    dsimp [ref,partner,S]; rw [gap]; norm_num
  rw [val]
  exact AffineWindowTrace.nil _ _

private theorem first_center_credit : PrefixCredit 2 (389239/131072) (6143/2048) 17 0 := by
  unfold PrefixCredit
  have counts (k : ℕ) (hk : k≤17) :
      GapA2.cnt (2+1-(6143/2048):ℚ) (-(k:ℤ)) ≤
        GapA2.cnt (2+1-(389239/131072):ℚ) (-(k:ℤ)) := by
    simp only [Cell.cnt_neg]
    interval_cases k <;> norm_num <;> decide
  exact ⟨⟨3977,by norm_num⟩,⟨64,by norm_num⟩,counts,by simpa using counts 17 le_rfl⟩

/-- One explicit translated center stays within one height of the canonical
reference on a whole right interval of the first induction parent. -/
theorem first_center_prefix_price {δ : ℚ} (δ0 : 0≤δ) (δh : δ<1/524288)
    (ih : IH (3073/1024+δ)) (w : IsFusible (3041/1024+δ)) (r : IsFusible (6145/2048+2*δ)) :
    hmax (3041/1024+δ) ≤ hmax (6145/2048+2*δ)+1 := by
  have target : AffineWindowTrace (6145/2048) (2*(1/524288)) 1 (6143/2048) := by
    convert first_reference_trace using 1
    norm_num
  simpa using price_of_affine_prefix_credit ih first_center_trace target δ0 δh w r
    (by linarith) (by linarith) (by decide : 1≤(2:ℕ))
    (by norm_num) (by norm_num) (by norm_num [bit]) (by norm_num [bit]) first_center_credit

/-- The translated first-band center transports occupancy to the exact
canonical target throughout its open right interval. -/
theorem first_center_occupies_reference {δ : ℚ} (δ0 : 0<δ) (δh : δ<1/524288)
    (w : IsFusible (3041/1024+δ)) : IsFusible (6145/2048+2*δ) := by
  have target : AffineWindowTrace (6145/2048) (2*(1/524288)) 1 (6143/2048) := by
    convert first_reference_trace using 1
    norm_num
  have ih : IH (3073/1024) := fun q fq hq => good_first_band ⟨q,fq⟩ hq
  exact occupancy_of_affine_prefix ih first_center_trace target δ0 δh w (by linarith)
    (by decide : 2≤(2:ℕ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [bit]) first_center_credit

/-- In particular, this translated center is absent at the offset of the
first frontier midpoint. -/
theorem first_center_midpoint_missing :
    ¬ IsFusible (3041/1024+bit (hmax (6145/2048:ℚ)+3)) := by
  let H := hmax (6145/2048:ℚ)
  let δ := bit (H+3)
  have hH := first_ref_height_lower
  have small : δ<1/524288 := by
    have smaller := Theorem6.bit_lt (show 19<H+3 by dsimp [H]; omega)
    norm_num [bit] at smaller
    simpa [δ,bit] using smaller
  have reference : IsFusible (6145/2048:ℚ) := saturated_above_first_reference le_rfl
    (gUp (n := 11) ⟨6145,by norm_num⟩ (by omega))
  have gap : 2*δ<gapOf (6145/2048:ℚ) := by
    have eq : 2*δ=bit (H+2) := by dsimp only [δ]; rw [Theorem6.bit_succ]; ring
    rw [eq]
    exact Theorem6.bit_lt (by dsimp [H]; omega)
  intro f
  have occ := first_center_occupies_reference (δ := δ) (bit_pos _) small f
  exact (succ_eq reference).2 _ occ ⟨by linarith [bit_pos (H+3)],
    by change (6145/2048:ℚ)+2*δ < 6145/2048+gapOf (6145/2048:ℚ); linarith⟩

/-- Occupancy transport on a split rectangle and a common affine chart
together pay every occupied split with the prescribed suffix. -/
theorem interior_box_affine_price {A B a b F G P L U w V δ : ℚ} {k d : ℕ}
    (s : Split P F G) (ih : IH P)
    (fA : IsFusible A) (fB : IsFusible B) (sa : BoxShift A k a) (sb : BoxShift B k b)
    (Fl : A-bit k<F) (Fu : F<A) (Gl : B-bit k<G) (Gu : G<B)
    (l1 : A-a-(B-b)+bit k ≤ 1) (l2 : B-b-(A-a)+bit k ≤ 1)
    (source : AffineWindowTrace L w (d+1) V) (target : AffineWindowTrace U (2*w) d V)
    (δlo : 0 ≤ δ) (δhi : δ < w) (center : P-(a+b)/2=L+δ)
    (right : IsFusible (U+2*δ)) (leftP : L+δ < P) (rightP : U+2*δ < P) :
    max (hmax F) (hmax G) ≤ hmax (U+2*δ) := by
  have sa' := sa F Fl Fu.le s.left
  have sb' := sb G Gl Gu.le s.right
  have legal : |(F-a)-(G-b)|<1 := by rw [abs_lt]; constructor <;> linarith
  have val : (F-a+(G-b)+1)/2=L+δ := by linarith [s.value]
  have f : IsFusible (L+δ) := val ▸ IsFusible.fuse _ _ sa' sb' legal
  have eq := price_of_convergent_charts ih source target δlo δhi f right leftP rightP
  have price := interior_box_bound s fA fB sa sb Fl Fu Gl Gu l1 l2
  rw [center,eq] at price
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.price_of_small_medial_displacement
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.canonical_right_roof_center
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.canonical_roof_index_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.price_of_canonical_roof_reflection
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.AffineWindowTrace.price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.price_of_convergent_charts
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.interior_box_affine_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.prefix_credit_common_suffix
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.price_of_affine_prefix_credit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_center_prefix_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.AffineWindowTrace.inverse
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.occupancy_of_prefix_suffix
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.occupancy_of_affine_prefix
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_center_occupies_reference
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_center_midpoint_missing
