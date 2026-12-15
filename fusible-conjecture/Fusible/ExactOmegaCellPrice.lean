module

public import Fusible.ExactOmegaRightGap

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

private theorem omega_cell_not_bottom {x : ℚ} (nb : ¬Theorem6.Bottom x) : ¬Bottom x := by
  rintro ⟨a,b,j,h,eq⟩
  have bval : b=S a := succ_unique h.1 h.2.1 h.2.2.1 h.2.2.2.1
  subst b
  exact nb ⟨a,j,h.1,by simpa [Theorem6.edge,TheoremC.edge,S] using eq⟩

private theorem omega_cell_seed_exponent {n d : ℕ} (pos : 0<n) (g : LeastGrid (Theorem6.edge 1 n) d) :
    d=3+n := by
  have expected := edge_one_grid n pos
  rcases lt_trichotomy d (3+n) with lt|eq|gt
  · exact (expected.2 _ lt g.1).elim
  · exact eq
  · exact (g.2 _ gt expected.1).elim

private theorem omega_offset_double (n m : ℕ) (mp : 0<m) :
    2*((n:ℚ)/2^m)=(n:ℚ)/2^(m-1) := by
  conv_lhs => rw [show m=m-1+1 by omega,pow_succ]
  ring

private theorem omega_bit_double {m : ℕ} (mp : 0<m) : 2*bit m=bit (m-1) := by
  exact omega_offset_double 1 m mp

/-- The height at an occupied odd deficit inside the left least-grid cell
of an earlier exact-omega point, when the deficit has at least two ones. -/
theorem exact_omega_cell_height {P V : ℚ} {d m N : ℕ} (ih : IH P) (v2 : 2<V)
    (vp : V<P) (rank : ExactOmega V) (grid : LeastGrid V d) (fine : d<m)
    (odd : N%2=1) (big : 3≤N) (inside : (N:ℚ)/2^m<bit d)
    (occupied : IsFusible (V-(N:ℚ)/2^m)) :
    hmax (V-(N:ℚ)/2^m)+pc N+Nat.log 2 N+2=hmax V+2*(m-d) := by
  suffices aux : ∀ x : {z : ℚ // IsFusible z}, 2<x.val → x.val<P → ExactOmega x.val →
      ∀ d, LeastGrid x.val d → ∀ m N : ℕ, d<m → N%2=1 → 3≤N → (N:ℚ)/2^m<bit d →
      IsFusible (x.val-(N:ℚ)/2^m) →
      hmax (x.val-(N:ℚ)/2^m)+pc N+Nat.log 2 N+2=hmax x.val+2*(m-d) by
    exact aux ⟨V,rank.1 0⟩ v2 vp rank d grid m N fine odd big inside occupied
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro x2 xp rank d gx m N fine odd big inside occupied
    let δ : ℚ := (N:ℚ)/2^m
    let y := x.val-δ
    change IsFusible y at occupied
    change δ<bit d at inside
    have positive : 0<δ := by
      have npos : 0<N := by omega
      dsimp only [δ]
      positivity
    have yp : y<P := (sub_lt_self _ positive).trans xp
    have half := omega_offset_double N m (by omega)
    change 2*δ=(N:ℚ)/2^(m-1) at half
    by_cases bot : Theorem6.Bottom x.val
    · obtain ⟨v,n,fv,e⟩ := bot
      have one := bottom_one_of_exact_omega rank x2 fv e
      subst v
      have np : 0<n := by
        by_contra! no
        rw [show n=0 by omega,Theorem6.edge_zero] at e
        linarith
      have dd := omega_cell_seed_exponent np (e ▸ gx)
      have hx := edge_one_height ih np (e ▸ xp) (e ▸ gx)
      rw [←e] at hx
      have ep : n-1+1=n := Nat.sub_add_cancel np
      have tick : bit (3+(n-1))=2*bit d := by
        rw [dd,show 3+n=3+(n-1)+1 by omega,bit_succ]
        ring
      have yl : Theorem6.edge 1 (n-1)<y := by
        dsimp only [y]
        rw [e,edge_one_value,edge_one_value,tick,←dd]
        linarith
      have yh : y<Theorem6.edge 1 (n-1+1) := by rw [ep,←e]; exact sub_lt_self _ positive
      have atEdge : ref x.val 1 (n-1)=2 := by
        change partner 1 (Theorem6.S 1) x.val (n-1)=_
        rw [Theorem6.partner_eq,R2.hmax_one_eq,e,edge_one_value,
          show 2+1+(n-1)=3+(n-1) by omega,tick,←dd]
        unfold Theorem6.Z
        norm_num [R2.gapOf_one]
        ring
      have refEq : ref y 1 (n-1)=2-(N:ℚ)/2^(m-1) := by
        calc ref y 1 (n-1) = ref x.val 1 (n-1)-2*δ := by
               unfold ref partner
               dsimp only [y]
               ring
             _ = _ := by rw [atEdge,half]
      have pay := ih y occupied yp _ _ _ (Theorem6.iv_of_edges fv yl.le yh)
      change IsFusible (ref y 1 (n-1)) ∧ hmax y=hmax (ref y 1 (n-1))+1 at pay
      have h := lemmaH pay.1 (m-1) N odd big (by rw [refEq]; ring)
      change hmax y+pc N+Nat.log 2 N+2=hmax x.val+2*(m-d)
      omega
    · obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2.le bot
      let v := base x.val
      let n := idx x.val
      let r := ref x.val v n
      have iv := Theorem6.iv_of_edges fv lo.le hi
      have rx : r<x.val := (descent_value iv).2.2.2.2
      have ⟨rr,r2⟩ := exact_omega_reference ih fv v1 lo hi xp.le rank
      have step := interior_grid_step x2.le (omega_cell_not_bottom bot) gx
      have gr : LeastGrid r (d-1) := by simpa only [T_eq iv] using step.2
      have idxEq : d-1+1=d := Nat.sub_add_cancel step.1
      have small : δ<bit (d-1+1) := by rwa [idxEq]
      obtain ⟨yl,yh,eq⟩ := strict_left_cell fv lo hi (idxEq.symm ▸ gx.1) gr.1 positive small
      change ref y v n=r-2*δ at eq
      have refEq : ref y v n=r-(N:ℚ)/2^(m-1) := by rw [eq,half]
      have pay := ih y occupied yp _ _ _ (Theorem6.iv_of_edges fv yl.le yh)
      change IsFusible (ref y v n) ∧ hmax y=hmax (ref y v n)+1 at pay
      have hx := (ih x.val x.property xp _ _ _ iv).2
      change hmax x.val=hmax r+1 at hx
      have cap : (N:ℚ)/2^(m-1)<bit (d-1) := by
        rw [←half,←omega_bit_double step.1]
        linarith
      have hr := rec ⟨r,rr.1 0⟩ rx r2 (rx.trans xp) rr (d-1) gr (m-1) N
        (by omega) odd big cap (refEq ▸ pay.1)
      rw [refEq] at pay
      change hmax (r-(N:ℚ)/2^(m-1))+pc N+Nat.log 2 N+2=hmax r+2*((m-1)-(d-1)) at hr
      change hmax y+pc N+Nat.log 2 N+2=hmax x.val+2*(m-d)
      omega

private theorem omega_complement_log {t N M : ℕ} (n0 : 0<N) (sum : N+M=2^t)
    (weight : pc M≤2) : t-2≤Nat.log 2 N := by
  by_contra! short
  let a := t-2
  have indexEq : a+2=t := by dsimp [a] at *; omega
  have small : N<2^a := Nat.lt_pow_of_log_lt (by norm_num) short
  have er : M=2^a*3+(2^a-N) := by
    rw [←indexEq,pow_add,show (2:ℕ)^2=4 by decide] at sum
    omega
  have rem : 2^a-N<2^a := by omega
  have remPos := pc_pos (2^a-N) (by omega)
  rw [er,pc_split a 3 _ rem,show pc 3=2 by decide] at weight
  omega

/-- A complementary odd deficit with at most two ones bounds the price
of a non-singleton deficit by one above its exact-omega anchor. -/
theorem exact_omega_cell_height_of_light_complement {P V : ℚ} {d m N M : ℕ}
    (ih : IH P) (v2 : 2<V) (vp : V<P) (rank : ExactOmega V) (grid : LeastGrid V d)
    (fine : d<m) (odd : N%2=1) (big : 3≤N) (mp : 0<M)
    (sum : (N:ℚ)/2^m+(M:ℚ)/2^m=bit d) (light : pc M≤2)
    (occupied : IsFusible (V-(N:ℚ)/2^m)) : hmax (V-(N:ℚ)/2^m)≤hmax V+1 := by
  have inside : (N:ℚ)/2^m<bit d := by
    have mpos : 0<(M:ℚ)/2^m := by positivity
    linarith
  have h := exact_omega_cell_height ih v2 vp rank grid fine odd big inside occupied
  have scale : (2:ℚ)^m=2^d*2^(m-d) := by rw [←pow_add,Nat.add_sub_of_le fine.le]
  have ns : N+M=2^(m-d) := by
    exact_mod_cast (show (N:ℚ)+M=2^(m-d) from calc
      _ = ((N:ℚ)/2^m+(M:ℚ)/2^m)*2^m := by field_simp
      _ = _ := by rw [sum,scale]; unfold bit; field_simp)
  have log := omega_complement_log (by omega) ns light
  have pop := complementary_odd_numerator_weight odd ns
  omega

/-- The same complementary weight budget allows an extra height level
when the first deficit is a singleton. -/
theorem exact_omega_cell_height_of_light_complement_le_two {P V : ℚ} {d m N M : ℕ}
    (ih : IH P) (v2 : 2<V) (vp : V<P) (rank : ExactOmega V) (grid : LeastGrid V d)
    (fine : d<m) (odd : N%2=1) (mp : 0<M)
    (sum : (N:ℚ)/2^m+(M:ℚ)/2^m=bit d) (light : pc M≤2)
    (occupied : IsFusible (V-(N:ℚ)/2^m)) : hmax (V-(N:ℚ)/2^m)≤hmax V+2 := by
  by_cases one : N=1
  · subst N
    have count := complementary_deficit_weight fine.le odd sum
    rw [pc_one] at count
    have tick := (earlier_exact_omega_one_tick_height ih v2 vp rank grid fine).2
    change hmax (V-bit m)≤hmax V+2
    omega
  · have bound := exact_omega_cell_height_of_light_complement ih v2 vp rank grid fine
      odd (by omega) mp sum light occupied
    omega

/-- Inside the same left cell, an all-ones displacement ending just before
one tick has height one above the single-tick point. -/
theorem exact_omega_shifted_left_tick_height {P V : ℚ} {d w m : ℕ} (ih : IH P)
    (v2 : 2<V) (vp : V<P) (rank : ExactOmega V) (grid : LeastGrid V d)
    (ww : d<w) (fine : w+1<m) (occupied : IsFusible (V-(bit w-bit m))) :
    hmax (V-(bit w-bit m))=hmax (V-bit w)+1 := by
  let t := m-w
  let N := 2^t-1
  have tp : 2≤t := by dsimp [t]; omega
  have two : (2:ℕ)^t=2*2^(t-1) := by
    conv_lhs => rw [show t=t-1+1 by omega,pow_succ]
    ring
  have one : 1≤(2:ℕ)^(t-1) := Nat.one_le_two_pow
  have odd : N%2=1 := by dsimp [N]; omega
  have big : 3≤N := by
    have four := Nat.pow_le_pow_right (by norm_num : 1≤2) tp
    change 4≤2^t at four
    dsimp [N]
    omega
  have log : Nat.log 2 N=t-1 := Nat.log_eq_of_pow_le_of_lt_pow
    (by dsimp [N]; omega) (by rw [show t-1+1=t by omega]; dsimp [N]; omega)
  have scale : (2:ℚ)^m=2^w*2^t := by rw [←pow_add]; congr 1; dsimp [t]; omega
  have offset : (N:ℚ)/2^m=bit w-bit m := by
    have cast : (N:ℚ)=(2:ℚ)^t-1 := by dsimp [N]; rw [Nat.cast_sub Nat.one_le_two_pow]; norm_num
    rw [cast]
    unfold bit
    rw [scale]
    field_simp
  have inside : (N:ℚ)/2^m<bit d := by
    rw [offset]
    linarith [bit_pos m,Theorem6.bit_lt ww]
  have h := exact_omega_cell_height ih v2 vp rank grid (show d<m by omega) odd big
    inside (by rwa [offset])
  rw [offset,show pc N=t from pc_pow_sub_one t,log] at h
  have tick := (earlier_exact_omega_one_tick_height ih v2 vp rank grid ww).2
  dsimp [t] at *
  omega

/-- The successor of an earlier exact-omega point gains two height levels
when the successor itself lies in the range of the Good induction. -/
theorem exact_omega_next_height {P V : ℚ} {d : ℕ} (ih : IH P) (v2 : 2<V)
    (rank : ExactOmega V) (grid : LeastGrid V d) (top : V+bit (d+1)<P) :
    hmax (V+bit (d+1))=hmax V+2 := by
  suffices aux : ∀ x : {z : ℚ // IsFusible z}, 2<x.val → ExactOmega x.val → ∀ d,
      LeastGrid x.val d → x.val+bit (d+1)<P → hmax (x.val+bit (d+1))=hmax x.val+2 by
    exact aux ⟨V,rank.1 0⟩ v2 rank d grid top
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro x2 rank d gx top
    let y := x.val+bit (d+1)
    change y<P at top
    have xp : x.val<P := (lt_add_of_pos_right _ (bit_pos (d+1))).trans top
    by_cases bot : Theorem6.Bottom x.val
    · obtain ⟨v,n,fv,e⟩ := bot
      have one := bottom_one_of_exact_omega rank x2 fv e
      subst v
      have np : 0<n := by
        by_contra! no
        rw [show n=0 by omega,Theorem6.edge_zero] at e
        linarith
      have dd := omega_cell_seed_exponent np (e ▸ gx)
      have yval : y=Theorem6.edge 1 (n+1) := by
        dsimp only [y]
        rw [e,edge_one_value,edge_one_value,dd,show 3+n+1=3+(n+1) by omega,
          show 3+(n+1)=3+n+1 by omega,bit_succ (3+n)]
        ring
      have hx := edge_one_height ih np (e ▸ xp) (e ▸ gx)
      have hy := edge_one_height ih (Nat.succ_pos n) (yval ▸ top) (edge_one_grid _ (Nat.succ_pos n))
      rw [←e] at hx
      rw [←yval] at hy
      change hmax y=hmax x.val+2
      omega
    · obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2.le bot
      let v := base x.val
      let n := idx x.val
      let r := ref x.val v n
      change IsFusible v at fv
      have iv := Theorem6.iv_of_edges fv lo.le hi
      have rx : r<x.val := (descent_value iv).2.2.2.2
      have ⟨rr,r2⟩ := exact_omega_reference ih fv v1 lo hi xp.le rank
      have step := interior_grid_step x2.le (omega_cell_not_bottom bot) gx
      have gr : LeastGrid r (d-1) := by simpa only [T_eq iv] using step.2
      have scale : hmax v+1+n<d-1 := by
        have q := interior_deficit_geometry lo hi
        change 0<v+1-r ∧ v+1-r<bit (hmax v+1+n) ∧ _ at q
        by_contra! big
        have gv : EnxLimit.Grid (v+1) (hmax v+1+n) := gAdd (gridF fv (by omega)) (gOne _)
        have gap := gStep (gUp gr.1 big) gv (by linarith [q.1] : r<v+1)
        change r+bit (hmax v+1+n)≤v+1 at gap
        linarith [q.2.1]
      have edgeHi : EnxLimit.Grid (Theorem6.edge v (n+1)) d := by
        rw [Theorem6.edge_eq]
        unfold Theorem6.Z
        rw [two_gap]
        exact gSub (gSub (gAdd (gAdd (gridF fv (by omega)) (gPow _ _ (by omega))) (gOne _))
          (gPow _ _ (by omega))) (gPow _ _ (by omega))
      have room := gStep gx.1 edgeHi hi
      change x.val+bit d≤Theorem6.edge v (n+1) at room
      have yl : Theorem6.edge v n<y := lo.trans (lt_add_of_pos_right _ (bit_pos (d+1)))
      have yh : y<Theorem6.edge v (n+1) := by
        have tick : bit (d+1)<bit d := Theorem6.bit_lt (Nat.lt_succ_self d)
        change x.val+bit (d+1)<Theorem6.edge v (n+1)
        linarith
      have ey : ref y v n=r+bit (d-1+1) := by
        rw [Nat.sub_add_cancel step.1]
        change ref (x.val+bit (d+1)) v n=ref x.val v n+bit d
        unfold ref partner
        rw [bit_succ]
        ring
      have pr : r+bit (d-1+1)<P := by
        rw [←ey]
        exact ((descent_value (Theorem6.iv_of_edges fv yl.le yh)).2.2.2.2).trans top
      have next := infinite_rank_finer_neighbor rank.1 gx
      have hy := (ih y (next 0) top _ _ _ (Theorem6.iv_of_edges fv yl.le yh)).2
      change hmax y=hmax (ref y v n)+1 at hy
      rw [ey] at hy
      have hx := (ih x.val x.property xp _ _ _ iv).2
      change hmax x.val=hmax r+1 at hx
      have hrec := rec ⟨r,rr.1 0⟩ rx r2 rr (d-1) gr pr
      change hmax (r+bit (d-1+1))=hmax r+2 at hrec
      change hmax y=hmax x.val+2
      omega

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_cell_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_cell_height_of_light_complement
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_shifted_left_tick_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_next_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_cell_height_of_light_complement_le_two
