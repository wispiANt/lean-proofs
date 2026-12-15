module

public import Fusible.EndpointCases

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section
set_option maxHeartbeats 800000

private theorem bottom_window {v : ℚ} (fv : IsFusible v) (n : ℕ) :
    InIv v (S v) (Theorem6.edge v n) n :=
  Theorem6.iv_of_edges fv le_rfl (Theorem6.edge_strict v (Nat.lt_succ_self _))

/-- The bottom over a successor has its canonical partner at the next
index over the predecessor, independently of any height conjecture. -/
theorem successor_bottom_reference {v : ℚ} (fv : IsFusible v) (n : ℕ) :
    ref (Theorem6.edge (S v) n) (S v) n = Theorem6.edge v (n+1) := by
  have fs : IsFusible (S v) := (succ_eq fv).1
  change partner (S v) (S (S v)) (Theorem6.edge (S v) n) n=_
  rw [←T_eq (bottom_window fs n)]
  change T (cellR (S v) n)=cellR v (n+1)
  have hs : hmax (S v)=hmax v+1 := hmax_succ fv
  rw [T_cellR fs,SE1.gap_half hs]
  unfold S cellR
  ring

/-- On a single successor run, the canonical partner traverses one
predecessor and one increase of the window index. -/
theorem successor_run_bottom_reference {x : ℚ} (fx : IsFusible x) (b n : ℕ) :
    ref (Theorem6.edge (Splits.sj x (b+1)) n) (Splits.sj x (b+1)) n =
      Theorem6.edge (Splits.sj x b) (n+1) := by
  rw [RunWords.sj_succ fx]
  exact successor_bottom_reference (Splits.sj_fus fx b).1 n

/-- Smaller Good evaluates every earlier bottom on a successor run.
The height at the terminal index is the only remaining quantity. -/
theorem earlier_run_bottom_height {P x : ℚ} (ih : IH P) (fx : IsFusible x) (x0 : 0<x)
    (b n : ℕ) (bound : Theorem6.edge (Splits.sj x b) n<P) :
    hmax (Theorem6.edge (Splits.sj x b) n)=hmax (Theorem6.edge x (n+b))+b := by
  induction b generalizing n with
  | zero => simp [RunWords.sj_zero]
  | succ b rec =>
    let v := Splits.sj x (b+1)
    let q := Theorem6.edge v n
    have fv : IsFusible v := (Splits.sj_fus fx (b+1)).1
    have xv : x≤v := (UpperWire.sj_bounds (R := x) (b+1)).1
    have hq : IsFusible q := (Theorem6.edge_limit fv (x0.trans_le xv) n).1
    have iv := bottom_window fv n
    have e := successor_run_bottom_reference fx b n
    change ref q v n=Theorem6.edge (Splits.sj x b) (n+1) at e
    have once := (ih q hq bound _ _ _ iv).2
    change hmax q=hmax (ref q v n)+1 at once
    rw [e] at once
    have less : Theorem6.edge (Splits.sj x b) (n+1)<P := by
      rw [←e]
      exact ((descent_value iv).2.2.2.2).trans bound
    have many := rec (n+1) less
    change hmax q=hmax (Theorem6.edge x (n+(b+1)))+(b+1)
    rw [once,many,show n+1+b=n+(b+1) by omega]
    omega

/-- At any bottom based at or above two, the bottom's own dyadic grid
already prices every split with a grid-aligned operand. -/
theorem bottom_coarse_split_priced {v F G : ℚ} {n : ℕ}
    (fv : IsFusible v) (v2 : 2≤v) (ih : IH (Theorem6.edge v n))
    (sp : Split (Theorem6.edge v n) F G)
    (grid : EnxLimit.Grid F (hmax v+n+1)) :
    max (hmax F) (hmax G) ≤ hmax (ref (Theorem6.edge v n) v n) := by
  let P := Theorem6.edge v n
  let k := hmax v+n+1
  let r := ref P v n
  let Z := v+2*gapOf v
  have iv := bottom_window fv n
  have zval : z P=Z := by unfold z Z; rw [(Barrier.spec iv).1]
  have eT : T P=r := T_eq iv
  have hq : IsFusible P := (Theorem6.edge_limit fv (by linarith) n).1
  have P3 : (21/8:ℚ)≤P := by linarith [Band.base_add_one_le iv]
  by_cases lowF : F<Z
  · have cap := nonHighBounds hq ih P3 sp (zval.symm ▸ lowF)
    rw [eT] at cap
    exact max_le cap.1 cap.2
  by_cases lowG : G<Z
  · have cap := nonHighBounds hq ih P3 sp.swap (zval.symm ▸ lowG)
    rw [eT] at cap
    exact max_le cap.2 cap.1
  have unit : gapOf v/2^n=bit k := by unfold gapOf bit k; rw [pow_add]; ring
  have val : P=v+gapOf v+1-bit k := by unfold P Theorem6.edge Theorem6.S; rw [unit]
  have rval : r=v+1-bit k := by rw [←eT]; change T (cellR v n)=_; rw [T_cellR fv,unit]
  have gp : EnxLimit.Grid P k := by
    rw [val]
    change EnxLimit.Grid (v+bit (hmax v+1)+1-bit k) k
    exact gSub (gAdd (gAdd (Splits.gridF fv (by dsimp [k]; omega)) (gPow _ _ (by dsimp [k]; omega)))
      (gOne _)) (gPow _ _ le_rfl)
  have gg : EnxLimit.Grid G k := by
    convert gSub (gSub (gAdd gp gp) (gOne _)) grid using 1
    linarith [sp.value]
  obtain ⟨head,_,resolves⟩ := bottom_ref_head fv (by linarith) n
  change v+1-bit k = cellR (base (v+1-bit k)) (idx (v+1-bit k)) at head
  change k ≤ hmax (base (v+1-bit k))+idx (v+1-bit k)+1 at resolves
  rw [←rval] at head resolves
  have bu : bit k≤1 := (Theorem6.bit_le (Nat.zero_le k)).trans_eq (by norm_num [bit])
  have fb := (base_spec (v := r) (by linarith)).1
  have rp : r<P := (descent_value iv).2.2.2.2
  have sum := sp.value
  change (F+G+1)/2=P at sum
  have nonF := le_of_not_gt lowF
  have nonG := le_of_not_gt lowG
  unfold Z at nonF nonG
  have price {W : ℚ} (fw : IsFusible W) (two : 2≤W) (endp : W≤r)
      (gw : EnxLimit.Grid W k) : hmax W≤hmax r := by
    have b := (pure_grid_price ih fb (idx r) fw two (endp.trans head.le)
      (head.symm.le.trans_lt rp) (gUp gw resolves)).1
    exact head.symm ▸ b
  exact max_le
    (price sp.left (by linarith [gapOf_pos v]) (by linarith [bit_pos k]) grid)
    (price sp.right (by linarith [gapOf_pos v]) (by linarith [bit_pos k]) gg)

/-- The diagonal at a bottom has this exact range of geometrically
possible ordered roof indices before occupancy is checked. -/
theorem bottom_roof_index_iff (v : ℚ) (n j : ℕ) :
    2*(Z v+(j:ℚ)*bit (hmax v+n+1)) ≤
      2*Theorem6.edge v n-1+bit (hmax v+n+1) ↔
    j+2^n<2^(hmax v+n) := by
  let k := hmax v+n+1
  have unit : gapOf v/2^n=bit k := by unfold gapOf bit k; rw [pow_add]; ring
  have scale : gapOf v=(2:ℚ)^n*bit k := by
    have endp := (div_eq_iff (show (2:ℚ)^n ≠ 0 by positivity)).mp unit
    rw [endp,mul_comm]
  have full : (2*(2:ℚ)^(hmax v+n))*bit k=1 := by
    rw [mul_comm (2:ℚ),←pow_succ]
    unfold k bit
    field_simp
  have geometry :
      2*(Z v+(j:ℚ)*bit k)≤2*Theorem6.edge v n-1+bit k ↔
        (2*((j:ℚ)+2^n)+1)*bit k≤1 := by
    unfold Z Theorem6.edge Theorem6.S
    rw [unit,scale]
    constructor <;> intro h <;> linarith
  rw [geometry]
  calc
    _ ↔ (2*((j:ℚ)+2^n)+1)*bit k≤(2*(2:ℚ)^(hmax v+n))*bit k := by rw [full]
    _ ↔ 2*((j:ℚ)+2^n)+1≤2*(2:ℚ)^(hmax v+n) := mul_le_mul_iff_left₀ (bit_pos k)
    _ ↔ _ := by
      constructor
      · intro cmp
        have cnt : 2*(j+2^n)+1≤2*2^(hmax v+n) := by exact_mod_cast cmp
        omega
      · intro cmp
        have cnt : 2*(j+2^n)+1≤2*2^(hmax v+n) := by omega
        exact_mod_cast cnt

private theorem bottom_anchor_lower {v : ℚ} (fv : IsFusible v) (n : ℕ) :
    hmax v+n+2≤hmax (Theorem6.edge v n) := by
  let P := Theorem6.edge v n
  let k := hmax v+1+n
  have iv := bottom_window fv n
  have e : partner v (S v) P n=v+1-bit k := by
    rw [←T_eq iv]
    change T (cellR v n)=_
    rw [T_cellR fv]
    congr 1
    unfold gapOf bit k
    rw [pow_add]
    ring
  have fr : IsFusible (partner v (S v) P n) := by
    rw [e]
    exact (GapA2.fusH_window (fusH_hmax fv) k).isFusible
  obtain ⟨leg,val⟩ := Theorem6.window_fusion (v := v) (q := P) (n := n) le_rfl
    (Theorem6.edge_strict v (Nat.lt_succ_self _))
  have fs := Splits.sj_fus fv (n+1)
  have hb := (Splits.fuse_lb fs.1 fr leg val.symm).2.1
  change hmax (Splits.sj v (n+1))+1≤hmax P at hb
  rw [fs.2] at hb
  change hmax v+n+2≤hmax P
  omega

/-- In every limit-base successor run above two, the bottom above its
second successor admits a legal high split whose larger operand has a
missing reflections at both the canonical reference and its successor.
Its own canonical partner can be moved below the reference by fusing with the run base. -/
theorem successor_run_reflection_obstruction {x : ℚ} (lim : Limit x) (x2 : 2≤x) :
    let v := S (S x)
    let P := Theorem6.edge v 0
    let r := ref P v 0
    let F := x+1+gapOf x/4
    let G := S (S (Z x))
    Split P F G ∧ Z v≤F ∧ Z v≤G ∧ G<F ∧
      ¬ IsFusible (2*r-1-F) ∧ ¬ IsFusible (2*S r-1-F) ∧
      T r=Theorem6.edge x 2 ∧ T F=x+1-gapOf x/2 ∧
      (∀ c : ℚ, ¬ |(2*F-c)-(2*G-c)|<1) := by
  intro v P r F G
  let a := Z x
  let g := gapOf x
  have gx : 0<g := gapOf_pos x
  have small : g≤1/16 := by
    have h := R2.three_le_hmax lim.1 lim.2.1 lim.2.2 (by linarith)
    have le : g≤bit 4 := Theorem6.bit_le (by omega)
    exact le
  have fx1 : IsFusible (S x) := (succ_eq lim.1).1
  have fx2 : IsFusible v := (succ_eq fx1).1
  have hx1 : hmax (S x)=hmax x+1 := hmax_succ lim.1
  have hx2 : hmax (S (S x))=hmax (S x)+1 := hmax_succ fx1
  have fa : IsFusible a := (SE1.runlim_ns lim.1).1
  have ha : gapOf a=g/2 := SE1.gap_half (SE1.lim_full lim.1 lim.2.1 lim.2.2)
  have hv : gapOf v=g/4 := by
    change gapOf (S (S x))=g/4
    rw [SE1.gap_half hx2,SE1.gap_half hx1]
    change g/2/2=g/4
    ring
  have va : v=x+3*g/2 := by
    dsimp only [v,S]
    rw [SE1.gap_half hx1]
    change x+g+g/2=x+3*g/2
    ring
  have pa : P=v+1 := Theorem6.edge_zero v
  have fa1 : IsFusible (S a) := (succ_eq fa).1
  have fg : IsFusible G := (succ_eq fa1).1
  have ha1 : hmax (S a)=hmax a+1 := hmax_succ fa
  have Fval : F=x+1+g/4 := rfl
  have edge0 : Theorem6.edge x 0≤F := by rw [Theorem6.edge_zero,Fval]; linarith
  have edge1 : F<Theorem6.edge x 1 := by
    change F<x+g+1-g/(2:ℚ)^1
    rw [Fval]
    norm_num
    linarith
  have Fwin := Theorem6.iv_of_edges lim.1 edge0 edge1
  have Fref : T F=x+1-g/2 := by
    rw [T_of Fwin,Fval]
    change 2*(x+1+g/4)-1-x-(2-1/2^(0:ℕ))*g=x+1-g/2
    norm_num
    ring
  have fref : IsFusible (T F) := by
    rw [Fref]
    have u : g/2=bit (hmax x+2) := by
      unfold g bit gapOf
      rw [show hmax x+2=hmax x+1+1 by omega,pow_succ]
      ring
    rw [u]
    exact (GapA2.fusH_window (fusH_hmax lim.1) (hmax x+2)).isFusible
  have ff : IsFusible F := Theorem6.inverse_window lim.1 edge0 edge1 (T_eq Fwin ▸ fref)
  have Gval : G=a+3*g/4 := by
    change a+gapOf a+gapOf (S a)=a+3*g/4
    rw [SE1.gap_half ha1,ha]
    ring
  have aval : a=x+2*g := rfl
  have zval : Z v=a := by unfold Z; rw [hv,va,aval]; ring
  have iv := bottom_window fx2 0
  have rmate : r=P-gapOf v := by
    change partner v (S v) P 0=P-gapOf v
    rw [← T_eq iv]
    change T (cellR v 0)=P-gapOf v
    rw [T_cellR fx2,pa]; norm_num
  have legal : |F-G|<1 := by rw [abs_lt]; constructor <;> linarith
  have eq : (F+G+1)/2=P := by rw [Fval,Gval,pa,va,aval]; ring
  have reflection : 2*r-1-F=a+g/4 := by rw [rmate,Fval,hv,pa,va,aval]; ring
  have vacant : ¬IsFusible (2*r-1-F) := by
    rw [reflection]
    intro f
    exact (succ_eq fa).2 _ f ⟨by linarith,by change a+g/4<a+gapOf a; rw [ha]; linarith⟩
  have rwin : r=Theorem6.edge (S x) 1 := successor_bottom_reference fx1 0
  have ri := bottom_window fx1 1
  have highR : hmax x+4≤hmax r := by
    rw [rwin]
    have h := bottom_anchor_lower fx1 1
    rw [hx1] at h
    omega
  have gap : 2*gapOf r<g/4 := by
    rw [Splits.two_gap]
    have u : g/4=bit (hmax x+3) := by
      unfold g gapOf bit
      rw [show hmax x+3=(hmax x+1)+2 by omega,pow_add]
      norm_num
      ring
    rw [u]
    exact Theorem6.bit_lt (by omega)
  have nextVacant : ¬IsFusible (2*S r-1-F) := by
    have eqS : 2*S r-1-F=a+g/4+2*gapOf r := calc
      _ = (2*r-1-F)+2*gapOf r := by unfold S; ring
      _ = _ := by rw [reflection]
    rw [eqS]
    intro f
    exact (succ_eq fa).2 _ f ⟨by linarith [gapOf_pos r],by
      change a+g/4+2*gapOf r<a+gapOf a
      rw [ha]
      linarith⟩
  refine ⟨⟨ff,fg,legal,eq⟩,by rw [zval]; linarith,by rw [zval]; linarith,
    by linarith,vacant,nextVacant,?_,Fref,?_⟩
  · rw [rwin]
    exact (T_eq ri).trans (successor_bottom_reference lim.1 1)
  · intro c impossible
    exact (not_lt_of_ge (by linarith : (1:ℚ)≤(2*F-c)-(2*G-c))) (abs_lt.mp impossible).2

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_run_bottom_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.bottom_coarse_split_priced
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.successor_run_reflection_obstruction
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.bottom_roof_index_iff
