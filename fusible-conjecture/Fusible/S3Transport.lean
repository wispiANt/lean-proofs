module

public import Fusible.S3Project
public import Fusible.S3Amplify
public import Fusible.InfiniteRankGridRoof
public import Fusible.FiniteRankExceptions

@[expose] public section

/-! Transport beyond lag zero.

Conclusions are stated as `S3Amplify.Transport B Y m' s ν`, the input that
`S3Amplify` consumes at (`reset_larger`), including its
third clause (precision does not drop). Projection data come from
`S3Project` (`S3Project.Projection`); nothing there is reproved.

The walk uses only occupied points, the projection and grid alignment: no
attainment, original parent or smaller-parent price enters. -/

namespace FusibleNumber.TheoremC.HeightBridge.EB.S3Transport
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
open S3Project (Projection Lag First)
noncomputable section

private theorem grid_div_pow {u : ℚ} {k : ℕ} (h : EnxLimit.Grid u k) (j : ℕ) :
    EnxLimit.Grid (u / 2^j) (k + j) := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U, by rw [div_div, pow_add]⟩

/-- The projected midpoint is on grid m'+ν+1 when the lagged point x = T^s a
stays aligned (on grid m'−s, s ≤ m'). -/
theorem midpoint_grid {b : OmegaBase} {a N : ℚ} {s m' nb : ℕ}
    (pr : Projection b a s N) (ga : EnxLimit.Grid a m') (gb : EnxLimit.Grid b.val nb)
    (sm : s ≤ m') (gx : EnxLimit.Grid (T^[s] a) (m' - s)) :
    EnxLimit.Grid ((a + N) / 2) (m' + nb + 1) := by
  have form := pr.2.2.2.2.1
  have hY : (a + N) / 2 = a + (b.val + 1 - T^[s] a) / 2^(s+1) := by
    have : N = a + (b.val + 1 - T^[s] a) / 2^s := by linarith
    rw [this, pow_succ]; field_simp; ring
  have g1 : EnxLimit.Grid (b.val + 1 - T^[s] a) (m' + nb + 1 - (s+1)) :=
    gSub (gAdd (gUp gb (by omega)) (gOne _)) (gUp gx (by omega))
  have g2 := grid_div_pow g1 (s+1)
  rw [show m' + nb + 1 - (s+1) + (s+1) = m' + nb + 1 by omega] at g2
  rw [hY]
  exact gAdd (gUp ga (by omega)) g2

/-- Transport while the lag stays aligned ("If J < m' the
images are aligned at m'−1", iterated s times; lag zero is the case s = 0).
Under these hypotheses the midpoint is on grid m'+ν+1 ≤ K, so a grid visit
reaches Y at precision at least K ≥ m'+L ≥ s+L. -/
theorem transport_aligned {b : OmegaBase} {a B N : ℚ} {s m' nb : ℕ}
    (fB : IsFusible B) (pr : Projection b a s N) (NB : N ≤ B)
    (ga : EnxLimit.Grid a m') (gb : EnxLimit.Grid b.val nb)
    (sm : s ≤ m') (gx : EnxLimit.Grid (T^[s] a) (m' - s)) :
    S3Amplify.Transport B ((a + N) / 2) m' s nb := by
  refine ⟨fun n L L1 K => ?_⟩
  have gY := midpoint_grid pr ga gb sm gx
  have fY : IsFusible ((a + N) / 2) := pr.2.2.2.2.2.1
  have aN : a < N := pr.2.1.1
  obtain ⟨d, m, tr, prec, -⟩ := grid_visit_trace fY fB fY.nonneg (by linarith) n
    (m' + nb + 1) gY (by omega)
  exact ⟨d, m, tr, by omega, by omega⟩

/-! ### Stage preservation under upward rounding

The ordered-stage analogue: the right neighbour on the
reduced grid keeps the stage, and hence so does rounding up to a containing grid roof
at most P. Stage transport across charts uses the existing
`orderedOmegaDerivative_window_iff`, `orderedOmegaDerivative_bottom(_iff)`,
`orderedOmegaDerivative_translate` and `orderedOmegaDerivative_first`. -/

section rounding
open Splits
open Theorem6 (bit_pos bit_le bit_succ)

private theorem ih_le {P Q : ℚ} (ih : IH P) (QP : Q ≤ P) : IH Q :=
  fun t ft tq => ih t ft (tq.trans_le QP)

private theorem grid_step_occupied' {x : ℚ} {k : ℕ} (fx : IsFusible x)
    (g : EnxLimit.Grid x k) (cap : k≤hmax x) : IsFusible (x+bit k) := by
  have gg := gAdd g (gPow k k le_rfl)
  have b : gapOf x≤bit k := bit_le (by omega : k≤hmax x+1)
  exact Shape.rounded (succ_eq fx).1 gg (by linarith [fx.nonneg,bit_pos k])
    (by change x+bit k-bit k<x+gapOf x; linarith [gapOf_pos x])
    (by change x+gapOf x<x+bit k+bit k; linarith [bit_pos k])

private theorem grid_next_on_previous' {x : ℚ} {d : ℕ} (g : EnxLimit.Grid x (d+1))
    (ng : ¬ EnxLimit.Grid x d) : EnxLimit.Grid (x+bit (d+1)) d := by
  obtain ⟨j,eq⟩ := g
  rcases Int.emod_two_eq_zero_or_one j with even|odd
  · exfalso
    apply ng
    have e : (j:ℚ)=2*((j/2:ℤ):ℚ) := by exact_mod_cast (show j=2*(j/2) by omega)
    exact ⟨j/2,by rw [eq,e,pow_succ]; ring⟩
  · have e : (j:ℚ)=2*((j/2:ℤ):ℚ)+1 := by exact_mod_cast (show j=2*(j/2)+1 by omega)
    refine ⟨j/2+1,?_⟩
    rw [eq,e,pow_succ]
    unfold bit
    rw [pow_succ]
    push_cast
    ring

/-- At a window bottom on exact grid d+1, the next grid point is the translate
of an occupied point at or above the window's base. -/
private theorem bottom_neighbor_translate {x : ℚ} {d : ℕ} (v : ℚ) (n : ℕ) (fv : IsFusible v)
    (e : x = Theorem6.edge v n) (g : EnxLimit.Grid x (d+1)) (ng : ¬EnxLimit.Grid x d) :
    ∃ w, IsFusible w ∧ v ≤ w ∧ x+bit (d+1) = w+1 := by
  cases n with
  | zero =>
    rw [Theorem6.edge_zero] at e
    have gv : EnxLimit.Grid v (d+1) := by
      convert gSub g (gOne (d+1)) using 1
      linarith
    have cap : d+1≤hmax v := by
      by_contra! bad
      exact ng (by rw [e]; exact gAdd (gridF fv (by omega)) (gOne d))
    exact ⟨v+bit (d+1), grid_step_occupied' fv gv cap,
      le_add_of_nonneg_right (bit_pos _).le, by linarith⟩
  | succ n =>
    let M := hmax v+1+(n+1)
    have edge : x=S v+1-bit M := by
      rw [e,Theorem6.edge_eq]
      unfold Theorem6.Z
      change v+2*gapOf v+1-gapOf v-bit M=S v+1-bit M
      dsimp only [S]; ring
    have gs : EnxLimit.Grid (S v+1) (M-1) := by
      have h : hmax (S v)=hmax v+1 := hmax_succ fv
      exact gAdd (gridF (succ_eq fv).1 (by change hmax (S v)≤M-1; rw [h]; dsimp [M]; omega)) (gOne _)
    have gM : EnxLimit.Grid x M := by
      rw [edge]
      exact gSub (gUp gs (by omega)) (gPow _ _ le_rfl)
    have nM : ¬EnxLimit.Grid x (M-1) := by
      intro gc
      have hEq : (S v+1)-x=bit (M-1+1) := by
        rw [edge,show M-1+1=M by dsimp [M]; omega]
        ring
      exact not_grid_half _ (hEq ▸ gSub gs gc)
    have eqM : M=d+1 := by
      apply le_antisymm
      · by_contra! tooSmall; exact nM (gUp g (by omega))
      · by_contra! tooLarge; exact ng (gUp gM (by omega))
    refine ⟨S v, (succ_eq fv).1, le_add_of_nonneg_right (gapOf_pos v).le, ?_⟩
    rw [← eqM,edge]; ring

/-- The stage analogue of `infinite_rank_exact_grid_neighbor`: under IH P, a point of
stage at least b on exact grid d+1 has its right neighbour x+b_{d+1} ≤ P of stage at
least b. -/
theorem stage_exact_grid_neighbor {P : ℚ} (ih : IH P) (b : OmegaBase) :
    ∀ x : ℚ, OrderedOmegaDerivative b x → ∀ d, EnxLimit.Grid x (d+1) →
      ¬ EnxLimit.Grid x d → x+bit (d+1)≤P → OrderedOmegaDerivative b (x+bit (d+1)) := by
  suffices aux : ∀ s : {z : ℚ // IsFusible z}, OrderedOmegaDerivative b s.val → ∀ d,
      EnxLimit.Grid s.val (d+1) → ¬EnxLimit.Grid s.val d →
      s.val+bit (d+1)≤P → OrderedOmegaDerivative b (s.val+bit (d+1)) by
    exact fun x r => aux ⟨x,r.infinite 0⟩ r
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro stage d gx ng cap
    let x := s.val
    let z := x+bit (d+1)
    change OrderedOmegaDerivative b x at stage
    change z≤P at cap
    change OrderedOmegaDerivative b z
    have xz : x<z := by dsimp only [z]; linarith [bit_pos (d+1)]
    by_cases bottom : Theorem6.Bottom x
    · obtain ⟨v,n,fv,e⟩ := bottom
      have bv : b.val≤v := (orderedOmegaDerivative_bottom_iff b n fv
        (ih_le ih (by rw [← e]; exact xz.le.trans cap))).mp (by rw [← e]; exact stage)
      obtain ⟨w,fw,vw,ew⟩ := bottom_neighbor_translate v n fv e gx ng
      change OrderedOmegaDerivative b (x+bit (d+1))
      rw [ew]
      exact orderedOmegaDerivative_translate b fw (bv.trans vw)
    have x2 := infinite_left_rank_ge_two stage.infinite
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2 bottom
    let v := base x
    let n := idx x
    change IsFusible v at fv
    let r := ref x v n
    let M := hmax v+1+n
    let c := sj v (n+1)
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have notB : ¬Bottom x := by
      rintro ⟨a,b',j,h,eq⟩
      have eb : b'=S a := succ_unique h.1 h.2.1 h.2.2.1 h.2.2.2.1
      subst b'
      exact bottom ⟨a,j,h.1,by simpa [Theorem6.edge,TheoremC.edge,S] using eq⟩
    have ls : LeastGrid x (d+1) := ⟨gx,fun k hk g => ng (gUp g (by omega))⟩
    have rg : LeastGrid r d := by
      have rr := (interior_grid_step x2 notB ls).2
      simpa only [T_eq iv,Nat.add_sub_cancel] using rr
    obtain ⟨dp,_⟩ := ref_scale_and_lower fv v1 lo hi rg.1
    have geo := interior_deficit_geometry lo hi
    change 0<v+1-r ∧ v+1-r<bit M ∧ S v+1-x=(bit M+(v+1-r))/2 at geo
    have mc : M<d := by
      by_contra! bad
      have gv : EnxLimit.Grid (v+1) M := gAdd (gridF fv (by dsimp [M]; omega)) (gOne _)
      have step := gStep (gUp rg.1 bad) gv (by linarith [geo.1] : r<v+1)
      change r+bit M≤v+1 at step
      linarith [geo.2.1]
    have vgrid : EnxLimit.Grid (v+1) d := gAdd (gridF fv (by dsimp [M] at mc; omega)) (gOne _)
    have rs : r+bit d≤v+1 := gStep rg.1 vgrid (by linarith [geo.1] : r<v+1)
    have cr : c=v+2*gapOf v-bit M := by
      dsimp only [c,M]
      rw [Theorem6.sj_bit,show hmax v+(n+1)=hmax v+1+n by omega]
    have eq := (Theorem6.window_fusion lo.le hi).2
    change (c+r+1)/2=x at eq
    have zdef : z=(c+(r+bit d)+1)/2 := by dsimp only [z]; rw [bit_succ d]; linarith
    have ht := bit_le (by dsimp [M]; omega : hmax v+1≤M)
    change bit M≤gapOf v at ht
    have edgeRight : Theorem6.edge v (n+1)=(c+(v+1)+1)/2 := by
      rw [Theorem6.edge_eq,show hmax v+1+(n+1)=M+1 by omega,bit_succ M]
      unfold Theorem6.Z
      change v+2*gapOf v+1-gapOf v-bit M/2=(c+(v+1)+1)/2
      linarith
    have xl : x≤P := xz.le.trans cap
    have stager : OrderedOmegaDerivative b r :=
      (orderedOmegaDerivative_window_iff b ih fv lo hi xl).mp stage
    have rlt : r<x := (Theorem6.Interior.step fv (by linarith) lo hi).descends
    rcases rs.eq_or_lt with atTop|under
    · have e : z=Theorem6.edge v (n+1) := by rw [zdef,atTop,edgeRight]
      have br : b.val+1≤r := orderedOmegaDerivative_first b (ih_le ih (rlt.le.trans xl)) stager
      rw [e]
      exact orderedOmegaDerivative_bottom b (n+1) fv (by linarith [geo.1])
    · have behind : r+bit d<z := by rw [zdef]; linarith [gapOf_pos v]
      have rgrid : EnxLimit.Grid r (d-1+1) := by simpa only [Nat.sub_add_cancel dp] using rg.1
      have rmiss : ¬EnxLimit.Grid r (d-1) := rg.2 _ (by omega)
      have rec_r := rec ⟨r,stager.infinite 0⟩ rlt stager (d-1) rgrid rmiss
        (by rw [Nat.sub_add_cancel dp]; exact behind.le.trans cap)
      rw [Nat.sub_add_cancel dp] at rec_r
      have ez : ref z v n=r+bit d := by
        change ref (x+bit (d+1)) v n=ref x v n+bit d
        unfold ref partner
        rw [bit_succ]
        ring
      have zlo : Theorem6.edge v n<z := lo.trans xz
      have zhi : z<Theorem6.edge v (n+1) := by rw [zdef,edgeRight]; linarith
      exact (orderedOmegaDerivative_window_iff b ih fv zlo zhi cap).mpr (ez.symm ▸ rec_r)

/-- **Rounding a witness**: under IH P a stage survives upward
rounding to a containing grid roof at most P. Only upward rounding is asserted. -/
theorem stage_round_up_to_grid_roof {P roof : ℚ} {d : ℕ} (ih : IH P) (b : OmegaBase)
    (gy : EnxLimit.Grid roof d) (top : roof≤P) {x : ℚ}
    (lo : roof-bit d<x) (hi : x≤roof) (stage : OrderedOmegaDerivative b x) :
    OrderedOmegaDerivative b roof := by
  suffices key : ∀ k x, EnxLimit.Grid x k → roof-bit d<x → x≤roof →
      OrderedOmegaDerivative b x → OrderedOmegaDerivative b roof by
    exact key _ x (gridF (stage.infinite 0) le_rfl) lo hi stage
  intro k
  induction k with
  | zero =>
    intro x g lo le r
    rcases le.eq_or_lt with e|lt
    · exact e ▸ r
    · have bb := gStep (gUp g (Nat.zero_le d)) gy lt
      change x+bit d≤roof at bb
      linarith
  | succ k rec =>
    intro x g lo le r
    rcases le.eq_or_lt with eq|lt
    · exact eq ▸ r
    by_cases coarse : EnxLimit.Grid x k
    · exact rec _ coarse lo le r
    have dk : d≤k+1 := by
      by_contra! bad
      have bb := gStep (gUp g bad.le) gy lt
      change x+bit d≤roof at bb
      linarith
    have next : x+bit (k+1)≤roof := gStep g (gUp gy dk) lt
    have nr := stage_exact_grid_neighbor ih b x r k g coarse (next.trans top)
    exact rec _ (grid_next_on_previous' g coarse) (lo.trans (lt_add_of_pos_right _ (bit_pos _))) next nr

end rounding

end

#print axioms midpoint_grid
#print axioms transport_aligned
#print axioms stage_exact_grid_neighbor
#print axioms stage_round_up_to_grid_roof

end FusibleNumber.TheoremC.HeightBridge.EB.S3Transport
