module

public import Fusible.RankThreeAudit

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos Digits Ordered Point value Word)
noncomputable section

private theorem rank_tree_value {x : ℚ} {n : ℕ} (t : FusH x n) : x ≤ (n:ℚ)/2 := by
  induction t with
  | zero => norm_num
  | fuse a b i j _ _ _ ha hb =>
    have il : (i:ℚ)≤(max i j:ℕ) := by exact_mod_cast le_max_left i j
    have jl : (j:ℚ)≤(max i j:ℕ) := by exact_mod_cast le_max_right i j
    push_cast at il jl ⊢
    linarith

private theorem rank_bit_near (δ : ℚ) (pos : 0<δ) (b : ℕ) :
    ∃ j, b<j ∧ bit j<δ := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1/2:ℚ)<1)
  rw [one_div_pow] at hm
  exact ⟨m+b+1,by omega,(Theorem6.bit_le (show m≤m+b+1 by omega)).trans_lt hm⟩

private theorem digits_left_rank {a : ℕ} {r : Word} (w : Digits (a::r)) {i : ℕ}
    (slack : (a::r).length+i≤a+2) : HasLeftRank i (Point 1 (a::r)) := by
  have f := (Theorem6.level_one_height w).1.mpr (by omega)
  induction i generalizing r with
  | zero => exact f
  | succ i rec =>
    refine ⟨f,?_⟩
    intro z lo
    obtain ⟨t,late,small⟩ := rank_bit_near _ (sub_pos.mpr lo) (Theorem6.endBit (a::r))
    have dw : Digits ((a::r)++[t]) := by
      refine ⟨List.pairwise_append.mpr ⟨w.1,by simp,?_⟩,?_⟩
      · intro m hm n hn
        simp only [List.mem_singleton] at hn
        subst n
        exact (Theorem6.endBit_bound w.1 m hm).trans_lt late
      · intro m hm
        rcases List.mem_append.mp hm with initial|final
        · exact w.2 m initial
        · simp only [List.mem_singleton] at final
          omega
    have shift : Point 1 ((a::r)++[t])=Point 1 (a::r)-bit t := by
      unfold Point
      rw [Theorem6.value_append]
      simp [value]
      ring
    have rank : HasLeftRank i (Point 1 ((a::r)++[t])) := by
      have sl : (a::(r++[t])).length+i≤a+2 := by
        simp only [List.length_cons,List.length_append,List.length_nil] at *
        omega
      exact rec (r := r++[t]) dw sl ((Theorem6.level_one_height (r := r++[t]) dw).1.mpr (by omega))
    exact ⟨_,by linarith,by linarith [bit_pos t],rank⟩

private theorem below_two_left_rank_of_height {x : ℚ} {k n : ℕ}
    (f : IsFusible x) (lo : 15/8≤x) (hi : x<2) (g : EnxLimit.Grid x k)
    (n3 : n≤3) (tall : k+n<hmax x) : HasLeftRank (n+1) x := by
  obtain ⟨w,ord,ev,bits⟩ := Theorem6.digits_of_grid k 0 (2-x)
    (by simpa using gSub (gUp (n := 0) ⟨2,by norm_num⟩ (Nat.zero_le k)) g)
    (by linarith) (by norm_num [bit]; linarith)
  cases w with
  | nil => norm_num [Theorem6.value] at ev; linarith
  | cons a r =>
    have dw : Digits (a::r) := ⟨ord,fun j jmem => (bits j jmem).1⟩
    have eq : Point 1 (a::r)=x := by change (1:ℚ)+1-value (a::r)=x; linarith
    have first : 3≤a := by
      by_contra! bad
      have lb : bit 2≤bit a := Theorem6.bit_le (by omega)
      have tail : 0≤value r := Theorem6.value_nonneg r
      rw [Theorem6.value_cons] at ev
      change (1/4:ℚ)≤bit a at lb
      linarith
    rw [← eq]
    apply digits_left_rank dw
    cases r with
    | nil => simp; omega
    | cons b r =>
      have hv := (Theorem6.level_one_height dw).2.2 (eq.symm ▸ f)
      simp only [List.length_cons,show Nat.succ (Nat.succ r.length) ≠ 1 by omega, if_false] at hv
      have last : Theorem6.endBit (a::b::r)≤k := by
        simpa only [Nat.zero_add] using (bits _ (Theorem6.endBit_mem (by simp))).2
      rw [eq] at hv
      simp only [List.length_cons]
      omega

private theorem rank_pull_reference {v : ℚ} {n : ℕ} (fv : IsFusible v) (i : ℕ) :
    ∀ {x : ℚ}, Theorem6.edge v n<x → x<Theorem6.edge v (n+1) →
      HasLeftRank i (ref x v n) → HasLeftRank i x := by
  induction i with
  | zero =>
    intro x lo hi rank
    exact Theorem6.inverse_window fv lo.le hi rank
  | succ i rec =>
    intro x lo hi rank
    refine ⟨Theorem6.inverse_window fv lo.le hi rank.1,?_⟩
    intro z zl
    have h (a : ℚ) : ref a v n = ref x v n+2*(a-x) := by unfold ref partner; ring
    let z₀ := max z (Theorem6.edge v n)
    have zlt : z₀<x := max_lt zl lo
    obtain ⟨w,wl,wh,rw⟩ := rank.2 (ref z₀ v n) (by rw [h]; linarith)
    let y := x+(w-ref x v n)/2
    have eq : ref y v n=w := by rw [h]; unfold y; ring
    have zl' : z₀<y := by rw [h] at wl; unfold y; linarith
    have yu : y<x := by unfold y; linarith
    have yl : Theorem6.edge v n<y := (le_max_right _ _).trans_lt zl'
    exact ⟨y,(le_max_left _ _).trans_lt zl',yu,rec yl (yu.trans hi) (eq.symm ▸ rw)⟩

private theorem interior_reference_grid {v x : ℚ} {n k : ℕ} (fv : IsFusible v)
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (g : EnxLimit.Grid x k) : EnxLimit.Grid (ref x v n) (k-1) ∧ 0<k := by
  have vlo : v+1<x := by
    have start := (Theorem6.edge_strict v).monotone (Nat.zero_le n)
    rw [Theorem6.edge_zero] at start
    exact start.trans_lt lo
  have far : x<S v+1 := by
    have pos := div_pos (gapOf_pos v) (show (0:ℚ)<2^(n+1) by positivity)
    unfold Theorem6.edge Theorem6.S at hi
    change x<v+gapOf v+1
    linarith
  have empty : ¬ IsFusible (x-1) := by
    intro f
    exact (succ_eq fv).2 _ f ⟨by linarith,by change x-1<S v; linarith⟩
  have res : hmax v+1<k := by
    by_contra! notFine
    have short : gapOf v≤bit k := Theorem6.bit_le notFine
    apply empty
    apply Shape.rounded fv (gSub g (gOne k)) (by linarith [fv.nonneg])
    · change x-1-bit k<v
      unfold S at far
      linarith
    · change v<x-1+bit k
      linarith [bit_pos k]
  have gv := Splits.gridF fv (m := k) (by omega)
  have upper : EnxLimit.Grid (S v+1) k :=
    gAdd (gAdd gv (gPow _ _ (by omega : hmax v+1≤k))) (gOne k)
  have stop := gStep g upper far
  change x+bit k≤S v+1 at stop
  have kt : gapOf v/2^n=bit (hmax v+1+n) := by unfold gapOf bit; rw [pow_add]; ring
  have fine : hmax v+1+n<k := by
    by_contra! big
    have b : bit (hmax v+1+n)≤bit k := Theorem6.bit_le big
    unfold Theorem6.edge Theorem6.S at lo
    rw [kt] at lo
    unfold S at stop
    linarith
  have dbl : EnxLimit.Grid (2*x) (k-1) := by
    obtain ⟨m,hm⟩ := g
    have e : (2:ℚ)^k=2^(k-1)*2 := by
      conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
    exact ⟨m,by rw [hm,e]; ring⟩
  refine ⟨?_,by omega⟩
  rw [show ref x v n=2*x-1-(Z v-bit (hmax v+1+n)) from Theorem6.partner_eq v x n]
  rw [show Z v=v+1/2^hmax v by unfold Z; rw [Splits.two_gap]]
  exact gSub (gSub dbl (gOne _))
    (gSub (gAdd (Splits.gridF fv (by omega)) (gPow _ _ (by omega))) (gPow _ _ (by omega)))

private theorem left_rank_add_one {v : ℚ} (fv : IsFusible v) (v1 : 1≤v)
    (earlier : ∀ q, IsFusible q → 15/8≤q → q<v+1 → ∀ k, EnxLimit.Grid q k →
      k+3<hmax q → HasLeftRank 4 q) : HasLeftRank 4 (v+1) := by
  by_cases sc : IsSucc v
  · by_cases large : 4≤hmax v
    · refine ⟨add_one fv,?_⟩
      intro a ha
      let z := max a (15/8:ℚ)
      have zt : z<v+1 := max_lt ha (by linarith)
      obtain ⟨j,hj,close⟩ := rank_bit_near _ (sub_pos.mpr zt) (hmax v)
      let q := v+1-bit j
      have tree : FusH q (hmax v+j) := GapA2.fusH_window (fusH_hmax fv) j
      have ql : z<q := by unfold q; linarith
      have qu : q<v+1 := by unfold q; linarith [bit_pos j]
      have g : EnxLimit.Grid q j := gSub (gAdd (Splits.gridF fv hj.le) (gOne j)) (gPow j j le_rfl)
      have high : j+3<hmax q := by have := le_hmax tree; omega
      exact ⟨q,(le_max_left _ _).trans_lt ql,qu,(earlier q tree.isFusible
        ((le_max_right _ _).trans_lt ql).le qu j g high).pred⟩
    · obtain ⟨p,fp,ep⟩ := sc
      have hp : hmax v=hmax p+1 := ep ▸ hmax_succ fp
      have pmin : 1≤p := by
        by_contra! bad
        have oneLimit : Limit (1:ℚ) := by simpa using Theorem6.add_one_limit IsFusible.zero
        have le : (1:ℚ)≤S p := v1.trans_eq ep
        change p < 1 at bad
        exact (not_le_of_gt bad) (Theorem6.limit_le_pred oneLimit fp le)
      have pmax : p≤1 := by
        have h : hmax p≤2 := by omega
        have val := rank_tree_value (fusH_hmax fp)
        have h' : (hmax p:ℚ)≤2 := by exact_mod_cast h
        linarith
      have ep' : v=9/8 := by rw [le_antisymm pmax pmin,R2.gapOf_one] at ep; norm_num at ep; exact ep
      have docs : Digits [2,3] := by norm_num [Digits,Ordered]
      have rank : HasLeftRank 2 (13/8:ℚ) := by
        rw [show (13/8:ℚ)=Point 1 [2,3] by norm_num [Point,value,bit]]
        exact digits_left_rank docs (by decide)
      have out := rank.fuse rank (by norm_num : |(13/8:ℚ)-13/8|<1)
      norm_num [ep'] at out ⊢
      exact out
  · have vl : Limit v := ⟨fv,by linarith,sc⟩
    have r := Limit.hasLeftRank vl
    have a := r.fuse r (by simp : |v-v|<1)
    have out := a.fuse a (by simp)
    convert out using 2
    ring

/-- A starting cell edge at or above two has left rank at least four
whenever the small-rank height bounds are known at strictly earlier points. -/
private theorem edge_left_rank_four {v : ℚ} (fv : IsFusible v) (v1 : 1≤v) (n : ℕ)
    (earlier : ∀ q, IsFusible q → 15/8≤q → q<Theorem6.edge v n → ∀ k, EnxLimit.Grid q k →
      k+3<hmax q → HasLeftRank 4 q) : HasLeftRank 4 (Theorem6.edge v n) := by
  have lo : v+1≤Theorem6.edge v n := by
    rw [← Theorem6.edge_zero]
    exact (Theorem6.edge_strict v).monotone (Nat.zero_le _)
  have bottom := left_rank_add_one fv v1 (fun q fq q1 lt => earlier q fq q1 (lt.trans_le lo))
  cases n with
  | zero => rwa [Theorem6.edge_zero]
  | succ n =>
    have eq : Theorem6.edge v (n+1)=(Splits.sj v (n+1)+(v+1)+1)/2 := by
      rw [Theorem6.edge_eq,Theorem6.sj_bit]
      have e : bit (hmax v+(n+1))=2*bit (hmax v+1+(n+1)) := by
        rw [show hmax v+1+(n+1)=(hmax v+(n+1))+1 by omega,Theorem6.bit_succ]; ring
      rw [e]
      unfold Theorem6.Z gapOf bit
      ring
    have legal : |Splits.sj v (n+1)-(v+1)|<1 := by
      rw [Theorem6.sj_bit]
      have small : bit (hmax v+(n+1))≤gapOf v := Theorem6.bit_le (by omega)
      have gap : gapOf v≤1/2 := Theorem6.bit_le (by omega : 1≤hmax v+1)
      rw [abs_lt]
      unfold Theorem6.Z
      constructor <;> linarith [bit_pos (hmax v+(n+1)),gapOf_pos v]
    rw [eq]
    exact HasLeftRank.fuse (i := 0) ((Splits.sj_fus fv (n+1)).1) bottom legal

/-- Under smaller Good, a fusible number above 15/8 with height more than
its grid exponent plus n has finite left rank at least n+1 for n≤3.
The threshold excludes the small one-bit exceptions. -/
theorem low_rank_height_lower_bound {P : ℚ} (ih : IH P) :
    ∀ x, IsFusible x → 15/8≤x → x<P → ∀ k n, EnxLimit.Grid x k →
      n≤3 → k+n<hmax x → HasLeftRank (n+1) x := by
  suffices main : ∀ s : {x : ℚ // IsFusible x}, 15/8≤s.val → s.val<P →
      ∀ k n, EnxLimit.Grid s.val k → n≤3 → k+n<hmax s.val → HasLeftRank (n+1) s.val by
    exact fun x f lo up => main ⟨x,f⟩ lo up
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro lo up k n grid n3 high
    by_cases small : s.val<2
    · exact below_two_left_rank_of_height s.property lo small grid n3 high
    have v1 : 1≤base s.val := (base_spec (by linarith)).2.2 1 R2.one_fus (by linarith)
    let v := base s.val
    let j := idx s.val
    have iv := strip_spec (show 1≤s.val by linarith)
    have ev : Theorem6.edge v j≤s.val := by
      simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
    have eh : s.val<Theorem6.edge v (j+1) := by
      simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2
    rcases ev.eq_or_lt with e|inside
    · rw [← e]
      have four := edge_left_rank_four iv.1 v1 j (fun q fq q1 lt k g h =>
        rec ⟨q,fq⟩ (lt.trans_eq e) q1 ((lt.trans_eq e).trans up) k 3 g le_rfl h)
      interval_cases n <;> first | exact four | exact four.pred | exact four.pred.pred |
        exact four.pred.pred.pred
    · let r := ref s.val v j
      have ivs : InIv v (S v) s.val j := iv
      have h := ih s.val s.property up _ _ _ ivs
      change IsFusible r ∧ hmax s.val=hmax r+1 at h
      have fr := (Splits.setting_of_iniv ivs h.1).1.hrlo
      change v+1-1/2^(hmax v+(j+1))≤r at fr
      have aux := rank_tree_value (fusH_hmax iv.1)
      have hv : 2≤hmax v := by
        by_contra! bad
        have a : (hmax v:ℚ)≤1 := by exact_mod_cast (show hmax v≤1 by omega)
        change 1≤v at v1
        linarith
      have pow : bit (hmax v+(j+1))≤1/8 := Theorem6.bit_le (by omega : 3≤hmax v+(j+1))
      have rlo : 15/8≤r := by change 1≤v at v1; change v+1-bit (hmax v+(j+1))≤r at fr; linarith
      have rlt : r<s.val := (descent_value iv).2.2.2.2
      obtain ⟨gr,kp⟩ := interior_reference_grid iv.1 inside eh grid
      exact rank_pull_reference iv.1 (n+1) inside eh
        (rec ⟨r,h.1⟩ rlt rlo (rlt.trans up) (k-1) n gr n3 (by change k-1+n<hmax r; omega))

theorem rank_weaken {x : ℚ} {i j : ℕ} (ij : i≤j) (r : HasLeftRank j x) :
    HasLeftRank i x := by
  induction j with
  | zero => rw [show i=0 by omega]; exact r
  | succ j rec =>
    rcases eq_or_lt_of_le ij with eq | lt
    · exact eq.symm ▸ r
    · exact rec (by omega) r.pred

private theorem nonempty_append_word (z : ℚ) {x : ℚ} (fz : IsFusible z) (fx : IsFusible x)
    {w : Word} (wd : Digits w) (lo : z<x) (hi : x-z<bit (Theorem6.endBit w)) :
    ∃ t : Word, t≠[] ∧ Digits (w++t) ∧ value t=x-z := by
  let b := Theorem6.endBit w
  let k := hmax x+hmax z
  have gx : EnxLimit.Grid x (b+k) := Splits.gridF fx (by unfold k; omega)
  have gz : EnxLimit.Grid z (b+k) := Splits.gridF fz (by unfold k; omega)
  obtain ⟨t,order,ev,range⟩ := Theorem6.digits_of_grid k b (x-z) (gSub gx gz)
    (sub_nonneg.mpr lo.le) hi
  have nonempty : t≠[] := by rintro rfl; norm_num [value] at ev; linarith
  have dd : Digits (w++t) := by
    refine ⟨List.pairwise_append.mpr ⟨wd.1,order,?_⟩,?_⟩
    · intro i ii j jj
      exact (Theorem6.endBit_bound wd.1 i ii).trans_lt (range j jj).1
    · intro i hi
      rcases List.mem_append.mp hi with p|p
      · exact wd.2 i p
      · exact (Nat.zero_le b).trans_lt (range i p).1
  exact ⟨t,nonempty,dd,ev⟩

private theorem digits_no_excess_rank (i : ℕ) : ∀ {a : ℕ} {r : Word},
    Digits (a::r) → (a::r).length+i=a+2 → ¬HasLeftRank (i+1) (Point 1 (a::r)) := by
  induction i using Nat.strong_induction_on with
  | h n prev =>
    intro a r d slack rank
    let x := Point 1 (a::r)
    have ff : IsFusible x := rank.fusible
    obtain ⟨z,zl,zu,rz⟩ := rank.2 (x-bit (Theorem6.endBit (a::r)))
      (by linarith [bit_pos (Theorem6.endBit (a::r))])
    obtain ⟨t,nt,wd,ev⟩ := nonempty_append_word z rz.fusible ff d zu (by linarith)
    have eq : Point 1 (a::(r++t))=z := by
      change Point 1 ((a::r)++t)=z
      change value t=(1:ℚ)+1-value (a::r)-z at ev
      unfold Point
      rw [Theorem6.value_append,ev]
      ring
    have length := (Theorem6.level_one_height (r := r++t) wd).1.mp (eq.symm ▸ rz.fusible)
    have tp : 0<t.length := by cases t <;> simp_all
    let m := a+2-(a::(r++t)).length
    have less : m<n := by
      simp only [List.length_cons,List.length_append] at slack length ⊢
      unfold m
      simp only [List.length_cons,List.length_append]
      omega
    have exactLen : (a::(r++t)).length+m=a+2 := by unfold m; omega
    have bad := prev m less wd exactLen
    exact bad (eq.symm ▸ rank_weaken (show m+1≤n by omega) rz)

/-- Every occupied point strictly between one and two has finite left rank. -/
theorem finite_left_rank_between_one_two {x : ℚ} (fx : IsFusible x) (lo : 1<x) (hi : x<2) :
    ∃ n, ¬HasLeftRank n x := by
  let d := hmax x
  have g2 : EnxLimit.Grid (2:ℚ) d := by simpa only [one_add_one_eq_two] using gAdd (gOne d) (gOne d)
  obtain ⟨w,ord,ev,bits⟩ := Theorem6.digits_of_grid d 0 (2-x)
    (by simpa only [Nat.zero_add] using gSub g2 (Splits.gridF fx le_rfl))
    (by linarith) (by norm_num [bit]; linarith)
  cases w with
  | nil => norm_num [Theorem6.value] at ev; linarith
  | cons a r =>
    have wd : Digits (a::r) := ⟨ord,fun j hj => (bits j hj).1⟩
    have eq : Point 1 (a::r)=x := by change (1:ℚ)+1-value (a::r)=x; linarith
    have length := (Theorem6.level_one_height wd).1.mp (eq.symm ▸ fx)
    let n := a+2-(a::r).length
    refine ⟨n+1,?_⟩
    rw [←eq]
    exact digits_no_excess_rank n wd (by unfold n; omega)

private theorem below_two_exact_small_rank {x : ℚ} {d i : ℕ} (i3 : i≤3)
    (fx : IsFusible x) (lo : 15/8≤x) (hi : x<2) (gr : EnxLimit.Grid x (d+1))
    (ng : ¬EnxLimit.Grid x d) (rank : HasLeftRank i x) (no : ¬HasLeftRank (i+1) x) :
    hmax x=d+1+i := by
  obtain ⟨w,ord,ev,bits⟩ := Theorem6.digits_of_grid (d+1) 0 (2-x)
    (by simpa using gSub (gUp (n := 0) ⟨2,by norm_num⟩ (Nat.zero_le (d+1))) gr)
    (by linarith) (by norm_num [bit]; linarith)
  cases w with
  | nil => norm_num [Theorem6.value] at ev; linarith
  | cons a r =>
    have dw : Digits (a::r) := ⟨ord,fun j jmem => (bits j jmem).1⟩
    have eq : Point 1 (a::r)=x := by change (1:ℚ)+1-value (a::r)=x; linarith
    have first : 3≤a := by
      by_contra! bad
      have lb : bit 2≤bit a := Theorem6.bit_le (by omega)
      change (1/4:ℚ)≤bit a at lb
      have tail : 0≤value r := Theorem6.value_nonneg r
      rw [Theorem6.value_cons] at ev
      linarith
    have endBit : Theorem6.endBit (a::r)=d+1 := by
      apply le_antisymm
      · simpa only [Nat.zero_add] using (bits _ (Theorem6.endBit_mem (by simp))).2
      · by_contra! small
        have gval : EnxLimit.Grid (value (a::r)) d :=
          Theorem6.value_grid (fun j hj => (Theorem6.endBit_bound ord j hj).trans (by omega))
        have g2 : EnxLimit.Grid (2:ℚ) d := by simpa only [one_add_one_eq_two] using gAdd (gOne d) (gOne d)
        exact ng (by convert gSub g2 gval using 1; linarith)
    cases r with
    | nil =>
      exact (no (eq ▸ digits_left_rank dw (by simp; omega))).elim
    | cons b r =>
      let n := a+2-(a::b::r).length
      have len := (Theorem6.level_one_height dw).1.mp (eq.symm ▸ fx)
      have nEq : (a::b::r).length+n=a+2 := by unfold n; omega
      have nlo : i≤n := by
        by_contra! small
        exact digits_no_excess_rank n dw nEq (eq.symm ▸ rank_weaken (by omega) rank)
      have nhi : n<i+1 := by
        by_contra! large
        exact no (eq ▸ digits_left_rank dw (by omega))
      have h := (Theorem6.level_one_height dw).2.2 (eq.symm ▸ fx)
      rw [eq,endBit] at h
      simp only [List.length_cons,show Nat.succ (Nat.succ r.length) ≠ 1 by omega,if_false] at h
      simp only [List.length_cons] at nEq
      omega

private theorem rank_push_reference {P v : ℚ} {n : ℕ} (fv : IsFusible v) (ih : IH P) (i : ℕ) :
    ∀ {x : ℚ}, Theorem6.edge v n<x → x<Theorem6.edge v (n+1) → x≤P →
      HasLeftRank i x → HasLeftRank i (ref x v n) := by
  have ff : ∀ {x : ℚ}, Theorem6.edge v n<x → x<Theorem6.edge v (n+1) → x≤P →
      IsFusible x → IsFusible (ref x v n) := by
    intro x lo hi xp fx
    exact membership fx (Theorem6.iv_of_edges fv lo.le hi) (fun t ft tlt => ih t ft (tlt.trans_le xp))
  induction i with
  | zero => intro x lo hi xp rank; exact ff lo hi xp rank
  | succ i rec =>
    intro x lo hi xp rank
    refine ⟨ff lo hi xp rank.fusible,?_⟩
    intro z zl
    have h (a : ℚ) : ref a v n = ref x v n+2*(a-x) := by unfold ref partner; ring
    let z₀ := max (x+(z-ref x v n)/2) (Theorem6.edge v n)
    have zlt : z₀<x := max_lt (by linarith) lo
    obtain ⟨w,wl,wh,rw⟩ := rank.2 z₀ zlt
    have wl' := (le_max_left (x+(z-ref x v n)/2) (Theorem6.edge v n)).trans_lt wl
    have wl'' := (le_max_right (x+(z-ref x v n)/2) (Theorem6.edge v n)).trans_lt wl
    exact ⟨ref w v n,by rw [h]; linarith,by rw [h]; linarith,
      rec wl'' (wh.trans hi) (wh.le.trans xp) rw⟩

private theorem interior_inverse_grid {v x : ℚ} {n d : ℕ} (fv : IsFusible v)
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (gr : EnxLimit.Grid (ref x v n) d) : EnxLimit.Grid x (d+1) ∧ 0<d := by
  let k := hmax v+1+n
  let c := Z v-bit k
  let r := ref x v n
  have hq : r=2*x-1-c := Theorem6.partner_eq v x n
  have elo : Theorem6.edge v n=v+gapOf v+1-bit k := by
    rw [Theorem6.edge_eq]
    unfold Theorem6.Z gapOf bit k
    ring
  have ehi : Theorem6.edge v (n+1)=v+gapOf v+1-bit k/2 := by
    rw [Theorem6.edge_eq,show hmax v+1+(n+1)=k+1 by unfold k; omega,Theorem6.bit_succ]
    unfold Theorem6.Z gapOf bit k
    ring
  have cval : c=v+2*gapOf v-bit k := by unfold c Z; rfl
  have inside : v+1-bit k<r ∧ r<v+1 := by
    rw [elo] at lo
    rw [ehi] at hi
    constructor <;> linarith
  have floor : k<d := by
    by_contra! coarse
    have f : EnxLimit.Grid (v+1) k := gAdd (Splits.gridF fv (by unfold k; omega)) (gOne k)
    have sep := gStep (gUp gr coarse) f inside.2
    change r+bit k≤v+1 at sep
    linarith [inside.1]
  have gc : EnxLimit.Grid c d := by
    rw [cval,Splits.two_gap]
    exact gSub (gAdd (Splits.gridF fv (by unfold k at floor; omega)) (gPow _ _ (by unfold k at floor; omega)))
      (gPow k d floor.le)
  have s : EnxLimit.Grid (r+c+1) d := gAdd (gAdd gr gc) (gOne d)
  have e : 2*x=r+c+1 := by linarith
  rw [← e] at s
  obtain ⟨j,hj⟩ := s
  refine ⟨⟨j,?_⟩,by omega⟩
  rw [pow_succ,← div_div]
  linarith

private theorem rank_three_interior {P x : ℚ} (ih : IH P) (x2 : 2≤x) (xp : x≤P)
    (n4 : ¬ HasLeftRank 4 x) :
    ∃ v n, IsFusible v ∧ 1≤v ∧ Theorem6.edge v n<x ∧ x<Theorem6.edge v (n+1) := by
  have iv := strip_spec (by linarith : 1≤x)
  let v := base x
  let n := idx x
  have v1 : 1≤v := (base_spec (by linarith : 1≤x)).2.2 1 R2.one_fus (by linarith)
  have low : Theorem6.edge v n≤x := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
  have high : x<Theorem6.edge v (n+1) := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2
  rcases low.eq_or_lt with eq|lo
  · exact (n4 (eq ▸ edge_left_rank_four iv.1 v1 n (fun q fq qlo qhi k g h =>
      low_rank_height_lower_bound ih q fq qlo (qhi.trans_le (eq.le.trans xp)) k 3 g le_rfl h))).elim
  · exact ⟨v,n,iv.1,v1,lo,high⟩

private theorem rank_three_reference_lower {v x : ℚ} {n : ℕ} (v1 : 1≤v)
    (fv : IsFusible v) (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (fr : IsFusible (ref x v n)) : 15/8≤ref x v n := by
  have aux := rank_tree_value (fusH_hmax fv)
  have hv : 2≤hmax v := by
    by_contra! bad
    have a : (hmax v:ℚ)≤1 := by exact_mod_cast (show hmax v≤1 by omega)
    linarith
  have pow : bit (hmax v+(n+1))≤1/8 := Theorem6.bit_le (by omega : 3≤hmax v+(n+1))
  have rlo := (Splits.setting_of_iniv (Theorem6.iv_of_edges fv lo.le hi) fr).1.hrlo
  change v+1-bit (hmax v+(n+1))≤ref x v n at rlo
  linarith

/-- Before a first obstruction, exact left rank at most three determines height
from the reduced denominator exponent. -/
theorem earlier_exact_small_rank_height {P : ℚ} (ih : IH P) {i : ℕ} (i3 : i≤3) :
    ∀ x, IsFusible x → 15/8≤x → x<P → ∀ d, EnxLimit.Grid x (d+1) → ¬EnxLimit.Grid x d →
      HasLeftRank i x → ¬HasLeftRank (i+1) x → hmax x=d+1+i := by
  suffices aux : ∀ s : {x : ℚ // IsFusible x}, 15/8≤s.val → s.val<P →
      ∀ d, EnxLimit.Grid s.val (d+1) → ¬EnxLimit.Grid s.val d →
      HasLeftRank i s.val → ¬HasLeftRank (i+1) s.val → hmax s.val=d+1+i by
    exact fun x fx => aux ⟨x,fx⟩
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro slo sp d g ng rank no
    by_cases sx : s.val<2
    · exact below_two_exact_small_rank i3 s.property slo sx g ng rank no
    have n4 : ¬HasLeftRank 4 s.val := fun h => no (rank_weaken (by omega) h)
    obtain ⟨v,n,fv,v1,lo,hi⟩ := rank_three_interior ih (le_of_not_gt sx) sp.le n4
    let r := ref s.val v n
    have good := ih s.val s.property sp _ _ _ (Theorem6.iv_of_edges fv lo.le hi)
    change IsFusible r ∧ hmax s.val=hmax r+1 at good
    have rankR : HasLeftRank i r := rank_push_reference fv ih i lo hi sp.le rank
    have noR : ¬HasLeftRank (i+1) r := fun h => no (rank_pull_reference fv (i+1) lo hi h)
    have rlt : r<s.val := (Theorem6.Interior.step fv (by linarith) lo hi).descends
    have rg : EnxLimit.Grid r d := by simpa using (interior_reference_grid fv lo hi g).1
    have rpos : 0<d := (interior_inverse_grid fv lo hi rg).2
    have rnot : ¬EnxLimit.Grid r (d-1) := by
      intro gc
      apply ng
      have hg := (interior_inverse_grid fv lo hi gc).1
      rwa [show d-1+1=d by omega] at hg
    have height := rec ⟨r,good.1⟩ rlt (rank_three_reference_lower v1 fv lo hi good.1) (rlt.trans sp)
      (d-1) (by simpa [show d-1+1=d by omega] using rg) rnot rankR noR
    change hmax r=d-1+1+i at height
    omega

/-- Earlier exact-rank-three heights are their grid exponents plus three. -/
theorem earlier_exact_rank_three_height {P : ℚ} (ih : IH P) :
    ∀ x, IsFusible x → 15/8≤x → x<P → ∀ d, EnxLimit.Grid x (d+1) → ¬EnxLimit.Grid x d →
      HasLeftRank 3 x → ¬HasLeftRank 4 x → hmax x=d+1+3 :=
  earlier_exact_small_rank_height ih (by decide)

/-- At any possible first obstruction of exact left rank at most three above two, the
reference is an earlier point of the same rank of exponent one less. -/
theorem exact_small_rank_reference {q : ℚ} (ih : IH q) (q2 : 2≤q)
    {i : ℕ} (i3 : i≤3) (rank : HasLeftRank i q) (no : ¬ HasLeftRank (i+1) q) {d : ℕ}
    (g : EnxLimit.Grid q (d+1)) (ng : ¬EnxLimit.Grid q d) :
    IsFusible (T q) ∧ hmax (T q)=d+i := by
  have n4 : ¬HasLeftRank 4 q := fun h => no (rank_weaken (by omega) h)
  obtain ⟨v,n,fv,v1,lo,hi⟩ := rank_three_interior ih q2 le_rfl n4
  have iv := Theorem6.iv_of_edges fv lo.le hi
  let r := ref q v n
  have er : T q=r := T_eq iv
  have fr : IsFusible r := membership rank.fusible iv ih
  have rankR : HasLeftRank i r := rank_push_reference fv ih i lo hi le_rfl rank
  have noR : ¬HasLeftRank (i+1) r := fun h => no (rank_pull_reference fv (i+1) lo hi h)
  have rlt : r<q := (Theorem6.Interior.step fv (by linarith) lo hi).descends
  have rg : EnxLimit.Grid r d := by simpa using (interior_reference_grid fv lo hi g).1
  have rp : 0<d := (interior_inverse_grid fv lo hi rg).2
  have rnot : ¬EnxLimit.Grid r (d-1) := by
    intro gc
    apply ng
    have hg := (interior_inverse_grid fv lo hi gc).1
    rwa [show d-1+1=d by omega] at hg
  have h := earlier_exact_small_rank_height ih i3 r fr (rank_three_reference_lower v1 fv lo hi fr)
    rlt (d-1) (by simpa [show d-1+1=d by omega] using rg) rnot rankR noR
  rw [er]
  exact ⟨fr,by omega⟩

/-- A reference of exact left rank three is taller than its reduced
denominator exponent by exactly three. -/
theorem exact_rank_three_reference {q : ℚ} (ih : IH q) (q2 : 2≤q)
    (rank : HasLeftRank 3 q) (n4 : ¬ HasLeftRank 4 q) {d : ℕ}
    (g : EnxLimit.Grid q (d+1)) (ng : ¬EnxLimit.Grid q d) :
    IsFusible (T q) ∧ hmax (T q)=d+3 :=
  exact_small_rank_reference ih q2 (by decide) rank n4 g ng

/-- An occupied point at least two with no fourth left derivative has
a positive exact denominator exponent under smaller Good. -/
theorem no_rank_four_exact_grid {q : ℚ} (fq : IsFusible q) (ih : IH q)
    (q2 : 2≤q) (n4 : ¬HasLeftRank 4 q) :
    ∃ d, EnxLimit.Grid q (d+1) ∧ ¬EnxLimit.Grid q d := by
  classical
  have existsGrid : ∃ k, EnxLimit.Grid q k := ⟨hmax q,Splits.gridF fq le_rfl⟩
  let k := Nat.find existsGrid
  have g : EnxLimit.Grid q k := Nat.find_spec existsGrid
  obtain ⟨v,n,fv,_,lo,hi⟩ := rank_three_interior ih q2 le_rfl n4
  have pos := (interior_reference_grid fv lo hi g).2
  refine ⟨k-1,by simpa only [show k-1+1=k by omega] using g,?_⟩
  apply Nat.find_min existsGrid
  change k-1<k
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.low_rank_height_lower_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_exact_rank_three_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_rank_three_reference
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.no_rank_four_exact_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_small_rank_reference
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_left_rank_between_one_two
