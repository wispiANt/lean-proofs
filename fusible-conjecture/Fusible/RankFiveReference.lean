module

public import Fusible.FiniteRankExceptions
public import Fusible.RankCoarseBudget
public import Fusible.FirstCellGrid

@[expose] public section

/-! Exact finite left ranks through five and their three exceptional
height corrections. The only transport outside the level-one digit
rule is across strict canonical interiors under smaller Good. -/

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

theorem rank_pull_reference {v : ℚ} {n : ℕ} (fv : IsFusible v) (i : ℕ) :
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

theorem rank_push_reference {P v : ℚ} {n : ℕ} (fv : IsFusible v) (ih : IH P) (i : ℕ) :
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

/-- The one-bit seed exceptions and the sole further image through rank five. -/
def rankFiveExceptional (i : ℕ) (x : ℚ) : Prop :=
  (i=4 ∧ x=15/8) ∨ (i=5 ∧ (x=31/16 ∨ x=65/32))

instance (i : ℕ) (x : ℚ) : Decidable (rankFiveExceptional i x) := by
  unfold rankFiveExceptional
  infer_instance

def rankFiveException (i : ℕ) (x : ℚ) : ℕ :=
  if rankFiveExceptional i x then 1 else 0

theorem exact_digit_rank {a : ℕ} {r : Word} {i : ℕ}
    (w : Digits (a::r)) (f : IsFusible (Point 1 (a::r)))
    (rank : HasLeftRank i (Point 1 (a::r))) (no : ¬HasLeftRank (i+1) (Point 1 (a::r))) :
    (a::r).length+i=a+2 := by
  let n := a+2-(a::r).length
  have len := (Theorem6.level_one_height w).1.mp f
  have nEq : (a::r).length+n=a+2 := by unfold n; omega
  have nlo : i≤n := by
    by_contra! small
    exact digits_no_excess_rank n w nEq (rank_weaken (by omega) rank)
  have nhi : n<i+1 := by
    by_contra! large
    exact no (digits_left_rank w (by omega))
  omega

private theorem below_two_exact_rank_five {x : ℚ} {d i : ℕ} (i5 : i≤5)
    (fx : IsFusible x) (lo : 15/8≤x) (hi : x<2) (gr : EnxLimit.Grid x (d+1))
    (ng : ¬EnxLimit.Grid x d) (rank : HasLeftRank i x) (no : ¬HasLeftRank (i+1) x) :
    hmax x=d+1+i+rankFiveException i x := by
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
    have len := exact_digit_rank dw (eq.symm ▸ fx) (eq.symm ▸ rank) (eq.symm ▸ no)
    have height := (Theorem6.level_one_height dw).2.2 (eq.symm ▸ fx)
    rw [eq,endBit] at height
    cases r with
    | nil =>
      have ha : a=d+1 := endBit
      have ix : i=a+1 := by simp at len; omega
      have val : x=2-bit a := by rw [← eq]; norm_num [Point,value]
      have bounds : a=3 ∨ a=4 := by omega
      have hexc : rankFiveException i x=1 := by
        rcases bounds with h|h <;> rw [h] at ix val <;>
          norm_num [rankFiveException,rankFiveExceptional,ix,val,bit]
      rw [hexc]
      simp at height
      omega
    | cons b r =>
      have not_word (m : ℕ) : x≠2-bit m := by
        intro hm
        have he : value (a::b::r)=value [m] := by
          rw [hm] at ev
          calc
            value (a::b::r) = 2-(2-bit m) := ev
            _ = value [m] := by simp only [Theorem6.value_cons,Theorem6.value_nil]; ring
        have same := Theorem6.value_injective ord (by simp [Ordered]) he
        simp at same
      have nx4 : x≠15/8 := by
        rw [show (15/8:ℚ)=2-bit 3 by norm_num [bit]]
        exact not_word 3
      have nx5 : x≠31/16 := by
        rw [show (31/16:ℚ)=2-bit 4 by norm_num [bit]]
        exact not_word 4
      have nimage : x≠65/32 := by linarith
      simp only [rankFiveException,rankFiveExceptional,nx4,nx5,nimage,and_false,or_self,if_false]
      simp only [List.length_cons,show Nat.succ (Nat.succ r.length) ≠ 1 by omega,if_false] at height
      simp only [List.length_cons] at len
      omega

private theorem all_ranks_at_edge {v : ℚ} (fv : IsFusible v) (v1 : 1≤v) (n i : ℕ) :
    HasLeftRank i (Theorem6.edge v n) := by
  have bottom := add_one_every_left_rank fv v1 i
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
    simpa only [Nat.zero_add] using HasLeftRank.fuse (i := 0) ((Splits.sj_fus fv (n+1)).1) bottom legal

theorem finite_rank_not_bottom {x : ℚ} {i : ℕ} (x2 : 2≤x)
    (no : ¬HasLeftRank i x) : ¬Theorem6.Bottom x := by
  rintro ⟨v,n,fv,rfl⟩
  have v1 : 1≤v := by
    by_contra! small
    have s1 : S v≤1 := by
      by_contra! bad
      exact (succ_eq fv).2 1 R2.one_fus ⟨small,bad⟩
    unfold Theorem6.edge at x2
    have p : 0<gapOf v/2^n := div_pos (gapOf_pos v) (by positivity)
    change v+gapOf v≤1 at s1
    linarith
  exact no (all_ranks_at_edge fv v1 n i)

theorem finite_rank_not_canonical_bottom {x : ℚ} {i : ℕ} (x2 : 2≤x)
    (no : ¬HasLeftRank i x) : ¬Bottom x := by
  rintro ⟨v,w,n,iv,eq⟩
  have sw : w=S v := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
  subst w
  apply finite_rank_not_bottom x2 no
  exact ⟨v,n,iv.1,by simpa [Theorem6.edge,TheoremC.edge,S] using eq⟩

theorem strict_canonical_edges {x : ℚ} (x2 : 2≤x) (notBottom : ¬Theorem6.Bottom x) :
    IsFusible (base x) ∧ 1≤base x ∧ Theorem6.edge (base x) (idx x)<x ∧
      x<Theorem6.edge (base x) (idx x+1) := by
  have iv := strip_spec (by linarith : 1≤x)
  have low : Theorem6.edge (base x) (idx x)≤x := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
  refine ⟨iv.1,(base_spec (by linarith : 1≤x)).2.2 1 R2.one_fus (by linarith),?_,?_⟩
  · exact lt_of_le_of_ne low (fun e => notBottom ⟨_,_,iv.1,e.symm⟩)
  · simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2

theorem ref_scale_and_lower {v x : ℚ} {n d : ℕ}
    (fv : IsFusible v) (v1 : 1≤v) (lo : Theorem6.edge v n<x)
    (hi : x<Theorem6.edge v (n+1)) (grid : EnxLimit.Grid (ref x v n) d) :
    0<d ∧ 15/8≤ref x v n := by
  have geom := interior_deficit_geometry lo hi
  change 0<v+1-ref x v n ∧ v+1-ref x v n<bit (hmax v+1+n) ∧ _ at geom
  have g : EnxLimit.Grid (v+1) (hmax v+1+n) :=
    gAdd (Splits.gridF fv (by omega)) (gOne _)
  have pos : hmax v+1+n<d := by
    by_contra! small
    have step := gStep (gUp grid small) g (by linarith [geom.1] : ref x v n<v+1)
    change ref x v n+bit (hmax v+1+n)≤v+1 at step
    linarith [geom.2.1]
  have hv : 2≤hmax v := by
    by_contra! small
    have c : (hmax v:ℚ)≤1 := by exact_mod_cast (show hmax v≤1 by omega)
    linarith [rank_tree_value (fusH_hmax fv)]
  have b : bit (hmax v+1+n)≤1/8 := Theorem6.bit_le (by omega : 3≤hmax v+1+n)
  exact ⟨by omega,by linarith [geom.2.1]⟩

private theorem exception_interior_iff {v x : ℚ} {n i : ℕ} (x2 : 2≤x)
    (fv : IsFusible v) (v1 : 1≤v) (lo : Theorem6.edge v n<x)
    (hi : x<Theorem6.edge v (n+1)) :
    rankFiveExceptional i x ↔ rankFiveExceptional i (ref x v n) := by
  constructor
  · intro h
    rcases h with ⟨_,hx⟩ | ⟨i5,hx|hx⟩
    · linarith
    · linarith
    · refine Or.inr ⟨i5,Or.inl ?_⟩
      have xlo : Theorem6.edge 1 0<(65/32:ℚ) := by rw [Theorem6.edge_zero]; norm_num
      have xhi : (65/32:ℚ)<Theorem6.edge 1 (0+1) := by
        unfold Theorem6.edge Theorem6.S
        rw [R2.gapOf_one]
        norm_num
      have pure : ref (65/32) 1 0=31/16 := by
        unfold ref partner S
        rw [R2.gapOf_one]
        norm_num
      calc
        ref x v n = T x := (T_eq (Theorem6.iv_of_edges fv lo.le hi)).symm
        _ = T (65/32) := congrArg T hx
        _ = ref (65/32) 1 0 := T_eq (Theorem6.iv_of_edges R2.one_fus xlo.le xhi)
        _ = 31/16 := pure
  · intro h
    rcases h with ⟨_,h⟩ | ⟨i5,h|h⟩
    · exact (rank_four_exception_no_interior_image fv v1 lo hi h).elim
    · exact Or.inr ⟨i5,Or.inr (rank_five_exception_interior_image fv v1 lo hi h)⟩
    · exact (rank_five_exception_image_terminal fv lo hi h).elim

private theorem least_of_exact {x : ℚ} {d : ℕ}
    (g : EnxLimit.Grid x (d+1)) (ng : ¬EnxLimit.Grid x d) : LeastGrid x (d+1) := by
  refine ⟨g,?_⟩
  intro j hj gj
  exact ng (gUp gj (by omega))

/-- Exact heights of earlier occupied points of finite left rank at most five. -/
theorem earlier_exact_rank_five_height {P : ℚ} (ih : IH P) {i : ℕ} (i5 : i≤5) :
    ∀ x, IsFusible x → 15/8≤x → x<P → ∀ d, EnxLimit.Grid x (d+1) → ¬EnxLimit.Grid x d →
      HasLeftRank i x → ¬HasLeftRank (i+1) x → hmax x=d+1+i+rankFiveException i x := by
  suffices aux : ∀ s : {x : ℚ // IsFusible x}, 15/8≤s.val → s.val<P →
      ∀ d, EnxLimit.Grid s.val (d+1) → ¬EnxLimit.Grid s.val d →
      HasLeftRank i s.val → ¬HasLeftRank (i+1) s.val →
        hmax s.val=d+1+i+rankFiveException i s.val by
    exact fun x fx => aux ⟨x,fx⟩
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro slo sp d g ng rank no
    by_cases sx : s.val<2
    · exact below_two_exact_rank_five i5 s.property slo sx g ng rank no
    have x2 := le_of_not_gt sx
    have nb := finite_rank_not_bottom x2 no
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2 nb
    let v := base s.val
    let n := idx s.val
    let r := ref s.val v n
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have good := ih s.val s.property sp _ _ _ iv
    change IsFusible r ∧ hmax s.val=hmax r+1 at good
    have rankR : HasLeftRank i r := rank_push_reference fv ih i lo hi sp.le rank
    have noR : ¬HasLeftRank (i+1) r := fun h => no (rank_pull_reference fv (i+1) lo hi h)
    have rlt : r<s.val := (Theorem6.Interior.step fv (by linarith) lo hi).descends
    have gl := (interior_grid_step x2 (finite_rank_not_canonical_bottom x2 no) (least_of_exact g ng)).2
    have gr : LeastGrid r d := by simpa only [T_eq iv,Nat.add_sub_cancel] using gl
    obtain ⟨dp,rlo⟩ := ref_scale_and_lower fv v1 lo hi gr.1
    have rdf : EnxLimit.Grid r (d-1+1) := by simpa only [Nat.sub_add_cancel dp] using gr.1
    have rdg : ¬EnxLimit.Grid r (d-1) := gr.2 _ (by omega)
    have hr := rec ⟨r,good.1⟩ rlt rlo (rlt.trans sp) (d-1) rdf rdg rankR noR
    change hmax r=d-1+1+i+rankFiveException i r at hr
    have e : rankFiveException i s.val=rankFiveException i r := by
      have same : rankFiveExceptional i s.val ↔ rankFiveExceptional i r :=
        exception_interior_iff x2 fv v1 lo hi
      by_cases ex : rankFiveExceptional i s.val
      · simp only [rankFiveException,if_pos ex,if_pos (same.mp ex)]
      · have noRex := fun h => ex (same.mpr h)
        simp only [rankFiveException,if_neg ex,if_neg noRex]
    rw [e]
    omega

/-- A finite-rank occupied point at least two has a positive exact
dyadic denominator exponent. -/
theorem finite_rank_exact_denominator {x : ℚ} {i : ℕ} (fx : IsFusible x) (x2 : 2≤x)
    (no : ¬HasLeftRank i x) : ∃ d, EnxLimit.Grid x (d+1) ∧ ¬EnxLimit.Grid x d := by
  classical
  have eg : ∃ k, EnxLimit.Grid x k := ⟨hmax x,Splits.gridF fx le_rfl⟩
  let k := Nat.find eg
  have grid : LeastGrid x k := ⟨Nat.find_spec eg,fun _ lt => Nat.find_min eg lt⟩
  have kp := (interior_grid_step x2 (finite_rank_not_canonical_bottom x2 no) grid).1
  refine ⟨k-1,?_,grid.2 _ (by omega)⟩
  simpa only [Nat.sub_add_cancel kp] using grid.1

/-- An exact-rank reference of high enough denominator is past all three
exceptional heights, even at a possible first obstruction. -/
theorem exact_rank_five_reference {q : ℚ} (ih : IH q) (q2 : 2≤q)
    {i : ℕ} (i5 : i≤5) (rank : HasLeftRank i q) (no : ¬HasLeftRank (i+1) q) {d : ℕ}
    (d11 : 11≤d) (g : EnxLimit.Grid q (d+1)) (ng : ¬EnxLimit.Grid q d) :
    IsFusible (T q) ∧ hmax (T q)=d+i := by
  have nb := finite_rank_not_bottom q2 no
  obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges q2 nb
  have iv := Theorem6.iv_of_edges fv lo.le hi
  let r := ref q (base q) (idx q)
  have fr : IsFusible r := membership rank.fusible iv ih
  have rankR : HasLeftRank i r := rank_push_reference fv ih i lo hi le_rfl rank
  have noR : ¬HasLeftRank (i+1) r := fun h => no (rank_pull_reference fv (i+1) lo hi h)
  have rlt : r<q := (Theorem6.Interior.step fv (by linarith) lo hi).descends
  have gl := (interior_grid_step q2 (finite_rank_not_canonical_bottom q2 no) (least_of_exact g ng)).2
  have gr : LeastGrid r d := by simpa only [T_eq iv,Nat.add_sub_cancel] using gl
  obtain ⟨dp,rlo⟩ := ref_scale_and_lower fv v1 lo hi gr.1
  have rdf : EnxLimit.Grid r (d-1+1) := by simpa only [Nat.sub_add_cancel dp] using gr.1
  have rdg : ¬EnxLimit.Grid r (d-1) := gr.2 _ (by omega)
  have h := earlier_exact_rank_five_height ih i5 r fr rlo rlt (d-1) rdf rdg rankR noR
  have notEx : ¬rankFiveExceptional i r := by
    intro ex
    apply gr.2 5 (by omega)
    rcases ex with ⟨_,eq⟩ | ⟨_,eq|eq⟩
    · exact eq.symm ▸ (show EnxLimit.Grid (15/8:ℚ) 5 from ⟨60,by norm_num⟩)
    · exact eq.symm ▸ (show EnxLimit.Grid (31/16:ℚ) 5 from ⟨62,by norm_num⟩)
    · exact eq.symm ▸ (show EnxLimit.Grid (65/32:ℚ) 5 from ⟨65,by norm_num⟩)
  rw [T_eq iv]
  refine ⟨fr,?_⟩
  rw [h,rankFiveException,if_neg notEx]
  omega

/-- A sufficiently fine grid absorbs the exceptional extra level in the
uniform earlier height cap. -/
theorem earlier_rank_five_grid_cap {P x : ℚ} (ih : IH P)
    (fx : IsFusible x) (x2 : 2≤x) (xp : x<P) {k i : ℕ}
    (k7 : 7≤k) (i5 : i≤5) (grid : EnxLimit.Grid x k) (no : ¬HasLeftRank (i+1) x) :
    hmax x≤k+i := by
  classical
  have witness : ∃ a, ¬HasLeftRank (a+1) x := ⟨i,no⟩
  let j := Nat.find witness
  have jr : j≤i := Nat.find_min' witness no
  have noJ : ¬HasLeftRank (j+1) x := Nat.find_spec witness
  have exactJ : HasLeftRank j x := by
    by_cases j0 : j=0
    · rw [j0]; exact fx
    · have least := Nat.find_min (show ∃ a, ¬HasLeftRank (a+1) x from ⟨i,no⟩)
        (show j-1<j by omega)
      simpa only [Nat.sub_add_cancel (show 1≤j by omega),not_not] using least
  let e := Nat.find (show ∃ d, EnxLimit.Grid x d from ⟨k,grid⟩)
  have ek : e≤k := Nat.find_min' _ grid
  have ge : EnxLimit.Grid x e := Nat.find_spec _
  have least : LeastGrid x e := ⟨ge,fun _ lt => Nat.find_min _ lt⟩
  have ep := (interior_grid_step x2 (finite_rank_not_canonical_bottom x2 no) least).1
  have e1 : e-1+1=e := Nat.sub_add_cancel ep
  have found := earlier_exact_rank_five_height ih (jr.trans i5) x fx (by linarith) xp
    (e-1) (e1.symm ▸ ge) (least.2 _ (by omega)) exactJ noJ
  rw [e1] at found
  by_cases exc : rankFiveExceptional j x
  · have v : x=65/32 := by
      rcases exc with ⟨_,eq⟩ | ⟨_,eq|eq⟩
      · linarith
      · linarith
      · exact eq
    have e5 : e≤5 := Nat.find_min' _ (v.symm ▸ (show EnxLimit.Grid (65/32:ℚ) 5 from ⟨65,by norm_num⟩))
    rw [found,rankFiveException,if_pos exc]
    omega
  · rw [found,rankFiveException,if_neg exc]
    omega

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_exact_rank_five_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_rank_five_reference
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_rank_five_grid_cap
