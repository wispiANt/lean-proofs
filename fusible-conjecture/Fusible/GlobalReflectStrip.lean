module

public import Fusible.CanonicalReflection
public import Fusible.FixedWindowBoxes

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

private theorem bit_twice (j : ℕ) : bit j = 2*bit (j+1) := by
  rw [Theorem6.bit_succ]; ring

/-- Above any point of height at most H, the same interval beginning at
twice the coarse step is empty. The endpoints come from its first run. -/
theorem empty_above_twice_coarse_step {x δ : ℚ} {H : ℕ}
    (f : IsFusible x) (x0 : 0<x) (height : hmax x≤H)
    (lower : 2*bit (H+1)<δ) (upper : δ<2*bit (H+1)+bit (H+2)) :
    ¬ IsFusible (x+δ) := by
  let u := bit (H+1)
  have hu : 0<u := bit_pos _
  have half : bit (H+2)=u/2 := Theorem6.bit_succ _
  change 2*u<δ at lower
  rw [half] at upper
  change δ<2*u+u/2 at upper
  intro occ
  rcases eq_or_lt_of_le height with same | small
  · have sameGap : gapOf x=u := by unfold gapOf u; rw [same]
    obtain ⟨fZ,_,_,bound,_⟩ := SE1.kz f x0
    have step : u/2≤gapOf (x+2*gapOf x) := by
      rw [←half]
      exact Theorem6.bit_le (by omega)
    exact (succ_eq fZ).2 _ occ ⟨by rw [sameGap]; linarith, by
      change x+δ<x+2*gapOf x+gapOf (x+2*gapOf x)
      rw [sameGap] at step ⊢
      linarith⟩
  · rcases eq_or_lt_of_le (show hmax x+1≤H by omega) with next | low
    · have g : gapOf x=2*u := by
        change bit (hmax x+1)=2*bit (H+1)
        rw [next,bit_twice H]
      have head := (succ_eq f).1
      have headH := hmax_succ f
      change hmax (S x)=hmax x+1 at headH
      have back : gapOf (S x)=u := by unfold gapOf u; rw [headH,next]
      exact (succ_eq head).2 _ occ ⟨by change x+gapOf x<x+δ; linarith,
        by change x+δ<S x+gapOf (S x); dsimp only [S] at *; linarith⟩
    · have g : 4*u≤gapOf x := by
        have a := bit_twice (hmax x+1)
        have b := bit_twice (hmax x+2)
        have c : bit (H+1)≤bit (hmax x+3) := Theorem6.bit_le (by omega)
        change 4*bit (H+1)≤bit (hmax x+1)
        linarith
      exact (succ_eq f).2 _ occ ⟨by linarith,by change x+δ<x+gapOf x; linarith⟩

private theorem positive_small_shift {x t : ℚ} {H : ℕ}
    (f : IsFusible x) (ht : hmax x<H) (occ : IsFusible (x+t))
    (t0 : 0<t) (tu : t<3*bit (H+1)) : t=2*bit (H+1) := by
  let u := bit (H+1)
  have up : 0<u := bit_pos _
  change t<3*u at tu
  have lower : gapOf x≤t := by
    by_contra! bad
    exact (succ_eq f).2 _ occ ⟨by linarith,by change x+t<x+gapOf x; linarith⟩
  have one : hmax x+1=H := by
    by_contra! bad
    have c : bit (H+1)≤bit (hmax x+3) := Theorem6.bit_le (by omega)
    have e1 := bit_twice (hmax x+1)
    have e2 := bit_twice (hmax x+2)
    change bit (hmax x+1)≤t at lower
    change u≤bit (hmax x+3) at c
    linarith
  have gap : gapOf x=2*u := by
    change bit (hmax x+1)=2*bit (H+1)
    rw [one,bit_twice H]
  have second : gapOf (S x)=u := by
    change bit (hmax (S x)+1)=u
    have step : hmax (S x)=hmax x+1 := hmax_succ f
    rw [step,one]
  by_contra! bad
  change t≠2*u at bad
  have after := lt_of_le_of_ne (show 2*u≤t by linarith) (Ne.symm bad)
  exact (succ_eq (succ_eq f).1).2 _ occ ⟨by change x+gapOf x<x+t; linarith,
    by change x+t<x+gapOf x+gapOf (S x); linarith⟩

/-- If both endpoint operands have a spare height level, neither can join
an occupied split after the indicated small perturbation of their sum. -/
theorem no_pair_above_coarse_split {a b α β δ : ℚ} {H : ℕ}
    (fa : IsFusible a) (fb : IsFusible b) (a0 : 0<a) (b0 : 0<b)
    (ha : hmax a<H) (hb : hmax b<H)
    (α0 : 0≤α) (β0 : 0≤β) (balance : α+β=δ)
    (lo : 4*bit (H+1)<δ) (hi : δ<5*bit (H+1))
    (oa : IsFusible (a+α)) (ob : IsFusible (b+β)) : False := by
  let u := bit (H+1)
  have hu : 0<u := bit_pos _
  change 4*u<δ at lo
  change δ<5*u at hi
  let K := H-1
  have K1 : K+1=H := by dsimp [K]; omega
  have K2 : K+2=H+1 := by omega
  have hK : bit (K+1)=2*u := by rw [K1,bit_twice H]
  have eK : bit (K+2)=u := by rw [K2]
  have exclusion {x : ℚ} (fx : IsFusible x) (x0 : 0<x) (hx : hmax x<H) :
      ¬ IsFusible (x+δ) :=
    empty_above_twice_coarse_step fx x0 (by dsimp [K]; omega : hmax x≤K)
      (by rw [hK]; linarith) (by rw [hK,eK]; linarith)
  rcases α0.eq_or_lt with az | ap
  · have e : β=δ := by linarith
    exact exclusion fb b0 hb (e ▸ ob)
  rcases β0.eq_or_lt with bz | bp
  · have e : α=δ := by linarith
    exact exclusion fa a0 ha (e ▸ oa)
  have bottom {x t : ℚ} (f : IsFusible x) (height : hmax x<H)
      (occ : IsFusible (x+t)) (t0 : 0<t) : 2*u≤t := by
    have g : 2*u≤gapOf x := by rw [←bit_twice H]; exact Theorem6.bit_le (by omega)
    by_contra! tiny
    exact (succ_eq f).2 _ occ ⟨by linarith,by change x+t<x+gapOf x; linarith⟩
  have al := bottom fa ha oa ap
  have bl := bottom fb hb ob bp
  have ae := positive_small_shift fa ha oa ap (show α<3*u by linarith)
  have be := positive_small_shift fb hb ob bp (show β<3*u by linarith)
  change α=2*u at ae
  change β=2*u at be
  linarith

/-- Once twice the endpoint offset has left both previous cells, the
remaining split has both operands on the right of the old grid split. -/
theorem shifted_grid_floor_dichotomy {S f g δ : ℚ} {k : ℕ}
    (sum : f+g=S+2*δ) (grid : EnxLimit.Grid S k)
    (δ0 : 0≤δ) (small : 2*δ<bit k) :
    ∃ a b, EnxLimit.Grid a k ∧ EnxLimit.Grid b k ∧
      a≤f ∧ f<a+bit k ∧ b≤g ∧ g<b+bit k ∧
      (a+b=S-bit k ∨ a+b=S) := by
  let a : ℚ := (⌊f*2^k⌋:ℤ)/2^k
  let b : ℚ := (⌊g*2^k⌋:ℤ)/2^k
  have pow : (0:ℚ)<2^k := by positivity
  have ga : EnxLimit.Grid a k := ⟨_,rfl⟩
  have gb : EnxLimit.Grid b k := ⟨_,rfl⟩
  have af : a≤f := (div_le_iff₀ pow).mpr (Int.floor_le _)
  have bg : b≤g := (div_le_iff₀ pow).mpr (Int.floor_le _)
  have fA : f<a+bit k := by
    change f<((⌊f*2^k⌋:ℤ):ℚ)/2^k+1/2^k
    rw [←add_div]; exact (lt_div_iff₀ pow).mpr (Int.lt_floor_add_one _)
  have gB : g<b+bit k := by
    change g<((⌊g*2^k⌋:ℤ):ℚ)/2^k+1/2^k
    rw [←add_div]; exact (lt_div_iff₀ pow).mpr (Int.lt_floor_add_one _)
  have lower : S-bit k≤a+b := by
    by_contra! bad
    have step := gStep (gAdd ga gb) (gSub grid (gPow _ _ le_rfl)) bad
    change a+b+bit k ≤ S-bit k at step
    linarith
  have upper : a+b≤S := by
    by_contra! bad
    have step := gStep grid (gAdd ga gb) bad
    change S+bit k≤a+b at step
    linarith
  refine ⟨a,b,ga,gb,af,fA,bg,gB,?_⟩
  rcases lower.eq_or_lt with e | e
  · exact Or.inl e.symm
  · have step := gStep (gSub grid (gPow _ _ le_rfl)) (gAdd ga gb) e
    change S-bit k+bit k≤a+b at step
    exact Or.inr (by linarith)

/-- Absence of an occupied pair in an open rectangle at a shifted sum. -/
def OpenBoxVacant (A B w δ : ℚ) : Prop :=
  ∀ x y, A-w<x → x<A → B-w<y → y<B → x+y=A+B-w+2*δ →
    IsFusible x → IsFusible y → False

theorem OpenBoxVacant.center {A B w W δ : ℚ}
    (val : W=(A+B-w+1)/2) (leg₁ : A-B+w≤1) (leg₂ : B-A+w≤1)
    (empty : ¬ IsFusible (W+δ)) : OpenBoxVacant A B w δ := by
  intro x y xl xh yl yh sum fx fy
  have leg : |x-y|<1 := by rw [abs_lt]; constructor <;> linarith
  have fuse := Splits.fuse_lb fx fy leg (show W+δ=(x+y+1)/2 by linarith)
  exact empty fuse.1

theorem OpenBoxVacant.descend {A B w c e δ : ℚ}
    (left : FixedWindowMap A w c) (right : FixedWindowMap B w e)
    (empty : OpenBoxVacant (2*A-1-c) (2*B-1-e) (2*w) (2*δ)) :
    OpenBoxVacant A B w δ := by
  intro x y xl xh yl yh sum fx fy
  exact empty (2*x-1-c) (2*y-1-e)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (left x xl xh fx).1 (right y yl yh fy).1

theorem OpenBoxVacant.shift {A B w a b δ : ℚ}
    (left : FixedWindowShift A w a) (right : FixedWindowShift B w b)
    (empty : OpenBoxVacant (A-a) (B-b) w δ) :
    OpenBoxVacant A B w δ := by
  intro x y xl xh yl yh sum fx fy
  exact empty (x-a) (y-b)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (left x xl xh fx).1 (right y yl yh fy).1

theorem OpenBoxVacant.bisect {A B w δ : ℚ} {H : ℕ}
    (deltaL : 4*bit (H+1)<2*δ) (deltaU : 2*δ<5*bit (H+1))
    (left : OpenBoxVacant (A-w/2) B (w/2) δ)
    (right : OpenBoxVacant A (B-w/2) (w/2) δ)
    (a0 : 0 < A-w/2) (b0 : 0 < B-w/2)
    (fa : IsFusible (A-w/2)) (fb : IsFusible (B-w/2))
    (ha : hmax (A-w/2)<H) (hb : hmax (B-w/2)<H) :
    OpenBoxVacant A B w δ := by
  intro x y xl xh yl yh sum fx fy
  by_cases af : x<A-w/2
  · exact left x y (by linarith) af (by linarith) yh (by linarith) fx fy
  by_cases bg : y<B-w/2
  · exact right x y (by linarith) xh (by linarith) bg (by linarith) fx fy
  have ax : A-w/2+(x-(A-w/2))=x := by ring
  have byy : B-w/2+(y-(B-w/2))=y := by ring
  exact no_pair_above_coarse_split fa fb a0 b0 ha hb
    (by linarith : 0≤x-(A-w/2)) (by linarith : 0≤y-(B-w/2))
    (by linarith : x-(A-w/2)+(y-(B-w/2))=2*δ) deltaL deltaU (ax.symm ▸ fx) (byy.symm ▸ fy)

/-- At any translated center with enough height slack, the enlarged gap
test is inherited after an arbitrary number of affine doublings. -/
theorem empty_scaled_center {W δ : ℚ} {H j q : ℕ}
    (pos : 0<W) (grid : EnxLimit.Grid W q)
    (clearance : (2:ℚ)^j*δ<bit q)
    (δlo : 2*bit (H+1)<δ) (δhi : δ<2*bit (H+1)+bit (H+2))
    (pay : IsFusible W → hmax W+j≤H) :
    ¬IsFusible (W+2^j*δ) := by
  have δ0 : 0<δ := by linarith [bit_pos (H+1)]
  have scaled : 0<(2:ℚ)^j*δ := mul_pos (by positivity) δ0
  intro occ
  have f : IsFusible W := Shape.rounded occ grid pos.le
    (by change W-bit q<W+2^j*δ; linarith [bit_pos q])
    (by change W+2^j*δ<W+bit q; linarith)
  have budget := pay f
  let K := H-j
  have hK : hmax W≤K := by dsimp [K]; omega
  have scale (i : ℕ) : (2:ℚ)^j * bit (H+i)=bit (K+i) := by
    have e : H+i=j+(K+i) := by dsimp [K]; omega
    unfold bit
    rw [e,pow_add]
    field_simp
  have lo := mul_lt_mul_of_pos_left δlo (show (0:ℚ)<2^j by positivity)
  have hi := mul_lt_mul_of_pos_left δhi (show (0:ℚ)<2^j by positivity)
  rw [mul_left_comm _ 2,scale 1] at lo
  rw [mul_add,mul_left_comm _ 2,scale 1,scale 2] at hi
  exact empty_above_twice_coarse_step f pos hK lo hi occ

/-- At the precise cutoff midpoint, one can also use the final height
level when the center's chain top gains only one level. -/
theorem empty_scaled_center_of_top_height {W : ℚ} {H j q : ℕ} (_j0 : 0<j)
    (pos : 0<W) (grid : EnxLimit.Grid W q)
    (clearance : (2:ℚ)^j*(2*bit (H+1)+bit (H+4))<bit q)
    (pay : IsFusible W → hmax W+j≤H+1)
    (top : IsFusible W → hmax W+j=H+1 → IsFusible (W+4*gapOf W) ∧
      hmax (W+4*gapOf W)≤hmax W+1) :
    ¬IsFusible (W+2^j*(2*bit (H+1)+bit (H+4))) := by
  let δ := 2*bit (H+1)+bit (H+4)
  have δ0 : 0<δ := by dsimp only [δ]; linarith [bit_pos (H+1),bit_pos (H+4)]
  have scaled : 0<(2:ℚ)^j*δ := mul_pos (by positivity) δ0
  intro occ
  change IsFusible (W+2^j*δ) at occ
  have f : IsFusible W := Shape.rounded occ grid pos.le
    (by change W-bit q<W+2^j*δ; linarith [bit_pos q])
    (by change W+2^j*δ<W+bit q; linarith)
  have budget := pay f
  rcases eq_or_lt_of_le budget with full | spare
  · have scale (i : ℕ) : (2:ℚ)^j * bit (H+1+i)=bit (hmax W+i) := by
      have eq : H+1+i=j+(hmax W+i) := by omega
      unfold bit
      rw [eq,pow_add]
      field_simp
    have d : (2:ℚ)^j*δ=4*gapOf W+bit (hmax W+3) := by
      unfold δ
      rw [mul_add,mul_left_comm _ 2,show H+1=H+1+0 by omega,
        show H+4=H+1+3 by omega,scale 0,scale 3,add_zero]
      have e := bit_twice (hmax W)
      change bit (hmax W) = 2*gapOf W at e
      linarith
    obtain ⟨fTop,hTop⟩ := top f full
    have step : bit (hmax W+3)<gapOf (W+4*gapOf W) :=
      Theorem6.bit_lt (by omega : hmax (W+4*gapOf W)+1<hmax W+3)
    exact (succ_eq fTop).2 _ occ ⟨by rw [d]; linarith [bit_pos (hmax W+3)],
      by change W+2^j*δ<W+4*gapOf W+gapOf (W+4*gapOf W); rw [d]; linarith⟩
  · have lo : 2*bit (H+1)<δ := by dsimp only [δ]; linarith [bit_pos (H+4)]
    have hi : δ<2*bit (H+1)+bit (H+2) := by
      dsimp only [δ]; linarith [Theorem6.bit_lt (show H+2<H+4 by omega)]
    exact empty_scaled_center pos grid clearance lo hi (fun _ => by omega) occ

private theorem midpoint_grid_parity {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x (k+1)) :
    EnxLimit.Grid x k ∨ EnxLimit.Grid (x-bit (k+1)) k := by
  obtain ⟨j,hj⟩ := g
  rcases Int.emod_two_eq_zero_or_one j with p | p
  · left
    refine ⟨j/2,?_⟩
    have he : j=2*(j/2) := by omega
    have eq : (j:ℚ)=2*((j/2:ℤ):ℚ) := by exact_mod_cast he
    rw [hj,eq,pow_succ]; ring
  · right
    refine ⟨j/2,?_⟩
    have he : j=2*(j/2)+1 := by omega
    have eq : (j:ℚ)=2*((j/2:ℤ):ℚ)+1 := by exact_mod_cast he
    rw [hj,eq]; unfold bit; rw [pow_succ]; ring

/-- Turning a midpoint witness into a tall split of the original parent
can only decrease both operands, with the even operand left fixed. -/
theorem midpoint_rounded_tall_split {P v x y : ℚ} {n : ℕ} (iv : InIv v (S v) P n)
    (fr : IsFusible (ref P v n))
    (s : Split (P+bit (hmax (ref P v n)+3)) x y)
    (gx : EnxLimit.Grid x (hmax (ref P v n)+2))
    (_gy : EnxLimit.Grid y (hmax (ref P v n)+2)) :
    ∃ a b, Split P a b ∧ a≤x ∧ b≤y ∧ hmax (ref P v n)<max (hmax a) (hmax b) := by
  let r := ref P v n
  let k := hmax r+1
  let u := bit (k+1)
  let M := P+u/2
  have u0 : 0<u := bit_pos _
  have u2 : 2*u=bit k := by dsimp only [u]; rw [Theorem6.bit_succ]; ring
  have gp : EnxLimit.Grid P k := window_parent_grid iv fr
  have anchor := ref_resolves_anchor iv fr
  have base := Band.base_add_one_le iv
  have eq : (S v-v)/2^(n+1)=bit (hmax v+1+(n+1)) := by
    dsimp only [S]; rw [add_sub_cancel_left]; unfold gapOf bit; rw [pow_add]; ring
  have step : bit k≤(S v-v)/2^(n+1) := by rw [eq]; apply Theorem6.bit_le; dsimp [k,r]; omega
  have room : P-1+2*u<S v := by linarith [iv.2.2.2.2.2]
  have zz : P+bit (hmax r+3)=M := by
    change P+bit (k+1+1)=P+bit (k+1)/2
    rw [Theorem6.bit_succ]
  change Split (P+bit (hmax r+3)) x y at s
  rw [zz] at s
  have make (a b : ℚ) (sp : Split M a b) (gb : EnxLimit.Grid b k) :
      Split P (a-u) b ∧ hmax r<hmax (a-u) := by
    have sum : a-u+b=P+P-1 := by dsimp only [M] at sp; linarith [sp.value]
    have ga : EnxLimit.Grid (a-u) k := by
      convert gSub (gSub (gAdd gp gp) (gOne k)) gb using 1
      linarith
    have side (A B : ℚ) (ss : Split M A B) : S v≤A := by
      have leg := abs_lt.mp ss.valid
      have eq := ss.value
      dsimp only [M] at eq
      by_contra! bad
      exact (succ_eq iv.1).2 _ ss.left ⟨by linarith,bad⟩
    have alo := side a b sp
    have blo := side b a sp.swap
    have val := sp.value
    dsimp only [M] at val
    have fa := Shape.rounded sp.left ga (by linarith [iv.1.nonneg] : 0≤a-u)
      (by change a-u-bit k<a; linarith) (by change a<a-u+bit k; linarith)
    have tall : hmax r<hmax (a-u) := by
      by_contra! bad
      have gap : u<gapOf (a-u) := Theorem6.bit_lt (by dsimp [k]; omega : hmax (a-u)+1<k+1)
      exact (succ_eq fa).2 _ sp.left ⟨by linarith,by change a<a-u+gapOf (a-u); linarith⟩
    exact ⟨⟨fa,sp.right,by rw [abs_lt]; constructor <;> linarith,by linarith⟩,tall⟩
  rcases midpoint_grid_parity (k := k) gx with even | odd
  · obtain ⟨sp,tall⟩ := make y x s.swap even
    exact ⟨x,y-u,sp.swap,le_rfl,by linarith,tall.trans_le (le_max_right _ _)⟩
  · have val := s.value
    dsimp only [M] at val
    have ge : EnxLimit.Grid y k := by
      convert gSub (gSub (gAdd gp gp) (gOne k)) odd using 1
      dsimp only [u] at *
      linarith
    obtain ⟨sp,tall⟩ := make x y s ge
    exact ⟨x-u,y,sp,by linarith,le_rfl,tall.trans_le (le_max_left _ _)⟩

/-- Non-HIGH operands are excluded at the midpoint using only the height
induction assumption below its original parent. -/
theorem midpoint_operands_high {P v x y : ℚ} {n : ℕ} (iv : InIv v (S v) P n)
    (fp : IsFusible P) (fr : IsFusible (ref P v n)) (p : 21/8≤P) (ih : IH P)
    (s : Split (P+bit (hmax (ref P v n)+3)) x y)
    (gx : EnxLimit.Grid x (hmax (ref P v n)+2))
    (gy : EnxLimit.Grid y (hmax (ref P v n)+2)) : z P≤x ∧ z P≤y := by
  obtain ⟨a,b,sp,ax,byy,tall⟩ := midpoint_rounded_tall_split iv fr s gx gy
  have noSmall {a b : ℚ} (split : Split P a b)
      (height : hmax (ref P v n)<max (hmax a) (hmax b)) : z P≤a := by
    by_contra! bad
    have cap := nonHighBounds fp ih p split bad
    rw [T_eq iv] at cap
    have hh : max (hmax a) (hmax b)≤hmax (ref P v n) := max_le cap.1 cap.2
    omega
  exact ⟨(noSmall sp tall).trans ax,(noSmall sp.swap (by rwa [max_comm])).trans byy⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.empty_above_twice_coarse_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.no_pair_above_coarse_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.shifted_grid_floor_dichotomy
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.OpenBoxVacant.bisect
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.empty_scaled_center
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.empty_scaled_center_of_top_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.midpoint_rounded_tall_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.midpoint_operands_high
