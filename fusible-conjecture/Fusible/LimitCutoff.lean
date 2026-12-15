module

public import Fusible.GridWitness
public import Fusible.RankTwo

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

private def rankStepPoint (x : ℚ) (j : ℕ) : ℚ :=
  x+8*gapOf x-8*gapOf x/2^j

private theorem rankStepPoint_lb (x : ℚ) (j : ℕ) : x≤rankStepPoint x j := by
  have l := div_le_self (show 0≤8*gapOf x by linarith [gapOf_pos x])
    (show (1:ℚ)≤2^j from one_le_pow₀ (by norm_num))
  unfold rankStepPoint; linarith

private theorem rankStepPoint_ub (x : ℚ) (j : ℕ) : rankStepPoint x j<x+8*gapOf x := by
  have p := div_pos (show 0<8*gapOf x by linarith [gapOf_pos x]) (by positivity : (0:ℚ)<2^j)
  unfold rankStepPoint; linarith

private theorem rankStepPoint_approach {x q : ℚ} (hi : q<x+8*gapOf x) :
    ∃ j, q<rankStepPoint x j := by
  have p : 0<8*gapOf x := by linarith [gapOf_pos x]
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (div_pos (show 0<x+8*gapOf x-q by linarith) p) (by norm_num : (1/2:ℚ)<1)
  rw [one_div_pow] at hj
  have bound := (lt_div_iff₀ p).mp hj
  refine ⟨j,?_⟩
  unfold rankStepPoint
  rw [div_eq_mul_one_div]
  linarith

private theorem rankStepPoint_next {x : ℚ} {j : ℕ} (height : hmax (rankStepPoint x j)=hmax x+j) :
    rankStepPoint x (j+1)=rankStepPoint x j+4*gapOf (rankStepPoint x j) := by
  rw [SE1.gap_pow j height]
  unfold rankStepPoint
  rw [pow_succ]
  ring

private theorem rank_two_limit {x : ℚ} (l : Limit x) : Limit (x+4*gapOf x) :=
  ⟨SE1.chain_top_fus l.1 l.2.1 l.2.2,by linarith [l.2.1,gapOf_pos x],
    SE1.chain_top_ns l.1 l.2.1 l.2.2⟩

private theorem reference_rank_steps {P r : ℚ} (ih : IH P) (l : Limit r) (r1 : 1<r)
    (g : EnxLimit.Grid r (hmax r-2)) (clear : r+8*gapOf r≤P) (j : ℕ) :
    Limit (rankStepPoint r j) ∧ hmax (rankStepPoint r j)=hmax r+j ∧
      EnxLimit.Grid (rankStepPoint r j) (hmax (rankStepPoint r j)-2) := by
  have H := R2.three_le_hmax l.1 l.2.1 l.2.2 r1
  induction j with
  | zero => simpa [rankStepPoint] using (show Limit r ∧ hmax r=hmax r ∧ EnxLimit.Grid r (hmax r-2) from ⟨l,rfl,g⟩)
  | succ j rec =>
    obtain ⟨lim,height,grid⟩ := rec
    have e := rankStepPoint_next height
    have one : 1<rankStepPoint r j := r1.trans_le (rankStepPoint_lb r j)
    have lim' : Limit (rankStepPoint r (j+1)) := e.symm ▸ rank_two_limit lim
    have step : 4*gapOf (rankStepPoint r j)=bit (hmax (rankStepPoint r j)-1) := by
      unfold gapOf bit
      rw [show hmax (rankStepPoint r j)+1=(hmax (rankStepPoint r j)-1)+2 by omega,pow_add]
      field_simp; ring
    have grow := right_grid_gain ih one.le grid lim'.1
      (by rw [e]; linarith [gapOf_pos (rankStepPoint r j)])
      (by
        rw [e,step]
        have less := Theorem6.bit_lt (show hmax (rankStepPoint r j)-2 < hmax (rankStepPoint r j)-1 by omega)
        linarith) ((rankStepPoint_ub r (j+1)).trans_le clear)
    have cap := R2.rank_two_height lim.1 one lim.2.2
    rw [←e] at cap
    have h' : hmax (rankStepPoint r (j+1))=hmax r+(j+1) := by omega
    refine ⟨lim',h',?_⟩
    have gg : EnxLimit.Grid (rankStepPoint r j+bit (hmax (rankStepPoint r j)-1))
        (hmax (rankStepPoint r (j+1))-2) :=
      gAdd (gUp grid (by omega)) (gPow _ _ (by omega))
    exact (show rankStepPoint r j+bit (hmax (rankStepPoint r j)-1)=rankStepPoint r (j+1)
      by rw [e,step]) ▸ gg

private theorem affine_window_ref {P v q : ℚ} {n : ℕ} :
    ref q v n = ref P v n+2*(q-P) := by unfold ref partner; ring

private theorem relaxed_window {P v q : ℚ} {n : ℕ} (iv : InIv v (S v) P n)
    (lo : P≤q) (hi : q<S v+1-(S v-v)/2^(n+1)) : InIv v (S v) q n :=
  ⟨iv.1,iv.2.1,iv.2.2.1,iv.2.2.2.1,iv.2.2.2.2.1.trans lo,hi⟩

private theorem canonical_bound {P v : ℚ} {n : ℕ} (iv : InIv v (S v) P n)
    (f : IsFusible (ref P v n)) : hmax (ref P v n)+1≤hmax P := by
  obtain ⟨leg,val⟩ := Theorem6.window_fusion (v := v) (q := P) (n := n)
    (by simpa [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using iv.2.2.2.2.1)
    (by simpa [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using iv.2.2.2.2.2)
  exact (Splits.fuse_lb (Splits.sj_fus iv.1 (n+1)).1 f leg val.symm).2.2

private theorem parent_rank_steps {P v : ℚ} {n : ℕ} (p : Limit P) (r : Limit (ref P v n))
    (iv : InIv v (S v) P n) (h : hmax P=hmax (ref P v n)+1) (ih : IH P)
    (one : 1<ref P v n) (g : EnxLimit.Grid (ref P v n) (hmax (ref P v n)-2))
    (clear : ref P v n+8*gapOf (ref P v n)≤P)
    (room : P+8*gapOf P≤S v+1-(S v-v)/2^(n+1)) (j : ℕ) :
    Limit (rankStepPoint P j) ∧ hmax (rankStepPoint P j)=hmax P+j := by
  let R := ref P v n
  have aff (j : ℕ) : ref (rankStepPoint P j) v n=rankStepPoint R j := by
    rw [affine_window_ref (P := P)]
    change R+2*(rankStepPoint P j-P)=rankStepPoint R j
    unfold rankStepPoint
    rw [SE1.gap_two h.symm]
    ring
  induction j with
  | zero => simpa [rankStepPoint] using p
  | succ j rec =>
    obtain ⟨pl,ph⟩ := rec
    have e := rankStepPoint_next ph
    have rp := reference_rank_steps ih r one g clear (j+1)
    have f : IsFusible (ref (rankStepPoint P (j+1)) v n) := (aff (j+1)).symm ▸ rp.1.1
    have bound := canonical_bound (relaxed_window iv (rankStepPoint_lb P (j+1))
      ((rankStepPoint_ub P (j+1)).trans_le room)) f
    rw [aff,rp.2.1] at bound
    have xp : 1<rankStepPoint P j := by
      have ge := rankStepPoint_lb P j
      linarith [gapOf_pos (ref P v n)]
    have cap := R2.rank_two_height pl.1 xp pl.2.2
    rw [←e] at cap
    exact ⟨e.symm ▸ rank_two_limit pl,by omega⟩

/-- An already priced limit propagates the canonical height identity through
all adjacent rank-two intervals. Every reference step stays below the seed
parent, where the induction hypothesis is available. -/
theorem good_below_limit_cutoff {P v : ℚ} {n : ℕ} (p : Limit P) (r : Limit (ref P v n))
    (iv : InIv v (S v) P n) (h : hmax P=hmax (ref P v n)+1) (ih : IH P)
    (one : 1<ref P v n) (g : EnxLimit.Grid (ref P v n) (hmax (ref P v n)-2))
    (clear : ref P v n+8*gapOf (ref P v n)≤P)
    (room : P+8*gapOf P≤S v+1-(S v-v)/2^(n+1)) : IH (P+8*gapOf P) := by
  intro q fq below
  by_cases earlier : q<P
  · exact ih q fq earlier
  have lo : P≤q := le_of_not_gt earlier
  let R := ref P v n
  let available := rankStepPoint_approach below
  let j := Nat.find available
  have nearest : q<rankStepPoint P j := Nat.find_spec available
  have j0 : j≠0 := by
    intro eq
    rw [eq] at nearest
    simp [rankStepPoint] at nearest
    linarith
  let i := j-1
  have ji : i+1=j := by dsimp [i]; omega
  have ilj : i<j := by omega
  have lower : rankStepPoint P i≤q := le_of_not_gt (Nat.find_min available ilj)
  let X := rankStepPoint P i
  let Y := rankStepPoint R i
  obtain ⟨lx,hx⟩ := parent_rank_steps p r iv h ih one g clear room i
  obtain ⟨ly,hy,_⟩ := reference_rank_steps ih r one g clear i
  have upper : q<X+4*gapOf X := by
    change q<rankStepPoint P i+4*gapOf (rankStepPoint P i)
    rw [←rankStepPoint_next hx,ji]
    exact nearest
  change hmax X=hmax P+i at hx
  change hmax Y=hmax R+i at hy
  have height : hmax X=hmax Y+1 := by
    change hmax P=hmax R+1 at h
    omega
  obtain ⟨s,t,eq,hq⟩ := SE1.chain_mem lx.1 lx.2.1 lx.2.2 fq lower upper
  let A := X+4*gapOf X-4*gapOf X/2^s
  let B := Y+4*gapOf Y-4*gapOf Y/2^s
  change q=A+2*(gapOf X/2^s)*(1-1/2^t) at eq
  change hmax q=hmax X+s+t at hq
  obtain ⟨fB,_,_,hB⟩ := SE1.chain_pts ly.1 ly.2.1 ly.2.2 s
  change IsFusible B at fB
  change hmax B=hmax Y+s at hB
  have child := Splits.sj_fus fB t
  have balance : Y=R+2*(X-P) := by
    dsimp only [X,Y,rankStepPoint]
    rw [SE1.gap_two h.symm]
    ring
  have val : ref q v n=Splits.sj B t := by
    rw [affine_window_ref (P := P),eq,Splits.sj_eq,← Splits.two_gap,SE1.gap_pow s hB]
    change R+2*(A+2*(gapOf X/2^s)*(1-1/2^t)-P)=B+2*(gapOf Y/2^s)-(2*(gapOf Y/2^s))/2^t
    unfold A B
    rw [SE1.gap_two height.symm,balance]
    ring
  intro a b m im
  rw [←T_eq im,T_eq (relaxed_window iv lo (below.trans_le room))]
  change IsFusible (ref q v n) ∧ hmax q=hmax (ref q v n)+1
  rw [val,child.2,hB,hq]
  exact ⟨child.1,by omega⟩

/-- The enlarged right cutoff is itself a limit. Its own height may need a
new comparison, but its membership uses only heights strictly below it. -/
theorem limit_cutoff_is_limit {P v : ℚ} {n : ℕ} (p : Limit P) (r : Limit (ref P v n))
    (iv : InIv v (S v) P n) (h : hmax P=hmax (ref P v n)+1) (ih : IH P)
    (one : 1<ref P v n) (g : EnxLimit.Grid (ref P v n) (hmax (ref P v n)-2))
    (clear : ref P v n+8*gapOf (ref P v n)≤P)
    (room : P+8*gapOf P≤S v+1-(S v-v)/2^(n+1)) : Limit (P+8*gapOf P) := by
  have pos : 0<P+8*gapOf P := by linarith [p.2.1,gapOf_pos P]
  have here (j : ℕ) := (parent_rank_steps p r iv h ih one g clear room j).1.1
  have occ : IsFusible (P+8*gapOf P) := by
    obtain ⟨a,fa,ale,largest⟩ := exists_pred pos.le
    rcases ale.eq_or_lt with e | lt
    · exact e ▸ fa
    · obtain ⟨j,jp⟩ := rankStepPoint_approach lt
      exact (not_le_of_gt jp (largest _ (here j) (rankStepPoint_ub P j).le)).elim
  refine ⟨occ,pos,?_⟩
  rintro ⟨a,fa,eq⟩
  obtain ⟨j,jp⟩ := rankStepPoint_approach (show a<P+8*gapOf P by linarith [gapOf_pos a])
  exact (succ_eq fa).2 _ (here j) ⟨jp,eq ▸ rankStepPoint_ub P j⟩

/-- At an arbitrary strip bottom over a base greater than one, all grid
and clearance conditions are automatic once the bottom's height is priced. -/
theorem strip_bottom_limit_cutoff {v : ℚ} (fv : IsFusible v) (v1 : 1<v) (n : ℕ) :
    let P := Theorem6.edge v n
    let Q := P+8*gapOf P
    IH P → hmax P=hmax (ref P v n)+1 → Limit Q ∧ IH Q := by
  intro P Q ih height
  let k := hmax v+n+1
  let r := ref P v n
  have pv : Limit P := Theorem6.edge_limit fv (by linarith) n
  have iv : InIv v (S v) P n := Theorem6.iv_of_edges fv le_rfl
    (Theorem6.edge_strict v (Nat.lt_succ_self _))
  have g : gapOf v/2^n=bit k := by
    dsimp only [k,gapOf,bit]
    rw [show hmax v+n+1=hmax v+1+n by omega,pow_add]
    ring
  have left : P=S v+1-bit k := by
    dsimp only [P,Theorem6.edge,Theorem6.S,S]
    rw [g]
  have rv : r=v+1-bit k := by
    have eq : S v-v=gapOf v := by dsimp only [S]; ring
    unfold r ref partner
    rw [eq,left,←g]
    dsimp only [S]
    ring
  have tree : FusH r (hmax v+k) := by
    rw [rv]
    exact fusH_window (fusH_hmax fv) k
  have fr := tree.isFusible
  have hr := le_hmax tree
  have hv : 2≤hmax v := by
    by_contra! bad
    have b := low_height (fusH_hmax fv) (by omega)
    linarith
  have gr : EnxLimit.Grid r k := by
    rw [rv]
    exact gSub (gAdd (Splits.gridF fv (by dsimp [k]; omega)) (gOne k)) (gPow _ _ le_rfl)
  have rk : hmax v+1≤k := by dsimp [k]; omega
  have bitBound : bit k≤gapOf v := Theorem6.bit_le rk
  have halfGap : gapOf v≤1/2 := Splits.inv_pow_le_half (by omega)
  have r1 : 1<r := by rw [rv]; linarith
  have lim : Limit r := ⟨fr,by linarith,RunLow32.not_succ_of_grid (q := hmax r-1)
    (by omega) (gUp gr (by omega))⟩
  have spare : EnxLimit.Grid r (hmax r-2) := gUp gr (by omega)
  have eq : P=r+gapOf v := by rw [left,rv]; dsimp only [S]; ring
  have rg : 8*gapOf r=bit (hmax r-2) := by
    unfold gapOf bit
    rw [show hmax r+1=(hmax r-2)+3 by omega,pow_add]
    field_simp; ring
  have hh : hmax P=hmax r+1 := height
  have pg : 8*gapOf P=bit (hmax r-1) := by
    unfold gapOf bit
    rw [hh,show hmax r+1+1=(hmax r-1)+3 by omega,pow_add]
    field_simp; ring
  have clear : r+8*gapOf r≤P := by
    rw [eq,rg]
    have hb : bit (hmax r-2)≤gapOf v := Theorem6.bit_le (by dsimp [k] at *; omega)
    linarith
  have w : (S v-v)/2^(n+1)=bit (k+1) := by
    rw [show S v-v=gapOf v by dsimp only [S]; ring,pow_succ,div_mul_eq_div_div,g]
    exact (Theorem6.bit_succ k).symm
  have room : P+8*gapOf P≤S v+1-(S v-v)/2^(n+1) := by
    rw [pg,left,w]
    have sm : bit (hmax r-1)≤bit (k+1) := Theorem6.bit_le (by omega)
    rw [Theorem6.bit_succ k] at sm ⊢
    linarith
  exact ⟨limit_cutoff_is_limit pv lim iv height ih r1 spare clear room,
    good_below_limit_cutoff pv lim iv height ih r1 spare clear room⟩

/-- Partner membership reaches the enlarged right cutoff inclusively. -/
theorem partner_through_strip_bottom_cutoff {v x y q : ℚ} {n m : ℕ}
    (fv : IsFusible v) (v1 : 1<v)
    (ih : IH (Theorem6.edge v n))
    (height : hmax (Theorem6.edge v n)=hmax (ref (Theorem6.edge v n) v n)+1)
    (iv : InIv x y q m) (fq : IsFusible q)
    (whereQ : q≤Theorem6.edge v n+8*gapOf (Theorem6.edge v n)) :
    IsFusible (partner x y q m) :=
  membership fq iv fun t ft lt => (strip_bottom_limit_cutoff fv v1 n ih height).2 t ft (lt.trans_le whereQ)

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_below_limit_cutoff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.limit_cutoff_is_limit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strip_bottom_limit_cutoff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.partner_through_strip_bottom_cutoff
