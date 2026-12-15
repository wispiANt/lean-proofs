module

public import Fusible.OrderedOmegaDerivative
public import Fusible.CellErasure

@[expose] public section

/-! Projection and the lag-zero
case of transport.

The local walk uses only IH P, occupied ordered arguments a ≥ b ≥ 1 and an
occupied stage-b witness B with a < B ≤ P. No attainment, original sum,
failure, normalization or price at a smaller parent enters. The threshold
lag of (10) is a first-passage condition on actual T iterates, separate
from the strict lags of the shared module -/

namespace FusibleNumber.TheoremC.HeightBridge.EB.S3Project
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section

/-- N is the first point of stage at least b strictly above a. -/
def First (b : OmegaBase) (a N : ℚ) : Prop :=
  a < N ∧ OrderedOmegaDerivative b N ∧ ∀ y, a < y → OrderedOmegaDerivative b y → N ≤ y

/-- The threshold lag of (10): s is the least i with T^i a < b+1. -/
def Lag (b : OmegaBase) (a : ℚ) (s : ℕ) : Prop :=
  T^[s] a < b.val+1 ∧ ∀ i < s, b.val+1 ≤ T^[i] a

/-- The conclusion of (10) at a with lag s and first witness N:
x = T^s a is occupied with b ≤ x < b+1, N−a = (b+1−x)/2^s, and the
midpoint Y = (a+N)/2 is occupied with both height bounds. -/
def Projection (b : OmegaBase) (a : ℚ) (s : ℕ) (N : ℚ) : Prop :=
  Lag b a s ∧ First b a N ∧ IsFusible (T^[s] a) ∧ b.val ≤ T^[s] a ∧
    N-a = (b.val+1-T^[s] a)/2^s ∧ IsFusible ((a+N)/2) ∧
    hmax a+1 ≤ hmax ((a+N)/2) ∧
    s+1+max (hmax (T^[s] a)) (hmax b.val) ≤ hmax ((a+N)/2)

theorem First.unique {b : OmegaBase} {a N N' : ℚ} (h : First b a N) (h' : First b a N') :
    N = N' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem Lag.unique {b : OmegaBase} {a : ℚ} {s s' : ℕ} (h : Lag b a s) (h' : Lag b a s') :
    s = s' := by
  rcases lt_trichotomy s s' with lt|eq|gt
  · exact absurd (h'.2 s lt) (not_le.mpr h.1)
  · exact eq
  · exact absurd (h.2 s' gt) (not_le.mpr h'.1)

/-- Any stage-b point above a bounds the first one; the first exists. -/
theorem first_exists (b : OmegaBase) {a B : ℚ} (aB : a<B) (wB : OrderedOmegaDerivative b B) :
    ∃ N, First b a N ∧ N ≤ B := by
  let s : Set {x : ℚ // IsFusible x} := {y | a<y.val ∧ OrderedOmegaDerivative b y.val}
  have ne : s.Nonempty := ⟨⟨B,(wB.infinite 0).fusible⟩,aB,wB⟩
  obtain ⟨⟨N,fN⟩,⟨aN,wN⟩,least⟩ := wellFounded_lt.has_min s ne
  refine ⟨N,⟨aN,wN,fun y ay wy => ?_⟩,?_⟩
  · exact le_of_not_gt fun yN => least ⟨y,(wy.infinite 0).fusible⟩ ⟨ay,wy⟩ (by exact yN)
  · exact le_of_not_gt fun BN => least ⟨B,(wB.infinite 0).fusible⟩ ⟨aB,wB⟩ (by exact BN)

private theorem ref_affine (v x y : ℚ) (n : ℕ) : ref y v n=ref x v n+2*(y-x) := by
  unfold ref partner; ring

private theorem z_eq (v : ℚ) : Theorem6.Z v=v+2*bit (hmax v+1) := by
  unfold Theorem6.Z gapOf bit; ring

/-- The affine image of the upper edge is the translate v+1. -/
private theorem ref_upper (v : ℚ) (n : ℕ) : ref (Theorem6.edge v (n+1)) v n=v+1 := by
  have r : ref (Theorem6.edge v (n+1)) v n=
      2*Theorem6.edge v (n+1)-1-(Theorem6.Z v-bit (hmax v+1+n)) := Theorem6.partner_eq v _ n
  rw [r,Theorem6.edge_eq,show hmax v+1+(n+1)=(hmax v+1+n)+1 by omega,Theorem6.bit_succ,z_eq]
  ring

private theorem ref_lower (v : ℚ) (n : ℕ) :
    ref (Theorem6.edge v n) v n=v+1-bit (hmax v+1+n) := by
  have r : ref (Theorem6.edge v n) v n=
      2*Theorem6.edge v n-1-(Theorem6.Z v-bit (hmax v+1+n)) := Theorem6.partner_eq v _ n
  rw [r,Theorem6.edge_eq,z_eq]
  ring

private theorem bit_lt_one {k : ℕ} (k1 : 1 ≤ k) : bit k<1 := by
  have := Theorem6.bit_lt (show 0<k by omega)
  simpa using this

private theorem ih_le {P Q : ℚ} (ih : IH P) (QP : Q ≤ P) : IH Q :=
  fun t ft tq => ih t ft (tq.trans_le QP)

/-- Lag zero: the first stage-b point above a < b+1 is b+1. -/
theorem first_low {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} (first : First b a N)
    (NP : N ≤ P) (low : a<b.val+1) : N=b.val+1 :=
  le_antisymm (first.2.2 _ low (orderedOmegaDerivative_translate b b.2.1 le_rfl))
    (orderedOmegaDerivative_first b (ih_le ih NP) first.2.1)

/-- (10) with all guards: under IH P, an occupied ordered pair a ≥ b ≥ 1 and an
occupied stage-b witness a < B ≤ P give the least threshold lag s, the first
stage-b point N ≤ B above a, the identity N−a = (b+1−x)/2^s with x = T^s a,
b ≤ x < b+1, and the occupied midpoint Y = (a+N)/2 with
hmax Y ≥ hmax a+1 and hmax Y ≥ s+1+max(hmax x, hmax b). -/
theorem projection {P : ℚ} (ih : IH P) (b : OmegaBase) {a B : ℚ} (fa : IsFusible a)
    (ba : b.val ≤ a) (aB : a<B) (BP : B ≤ P) (wB : OrderedOmegaDerivative b B) :
    ∃ s N, Projection b a s N ∧ N ≤ B := by
  suffices aux : ∀ c : {x : ℚ // IsFusible x}, ∀ {B : ℚ}, b.val ≤ c.val → c.val<B → B ≤ P →
      OrderedOmegaDerivative b B → ∃ s N, Projection b c.val s N by
    obtain ⟨s,N,pr⟩ := aux ⟨a,fa⟩ ba aB BP wB
    exact ⟨s,N,pr,pr.2.1.2.2 B aB wB⟩
  intro c
  induction c using wellFounded_lt.induction with
  | h c rec =>
  intro B ba aB BP wB
  have fa := c.property
  obtain ⟨N,first,NB⟩ := first_exists b aB wB
  have NP := NB.trans BP
  by_cases low : c.val<b.val+1
  · have Neq := first_low ih first NP low
    have tree := FusH.fuse c.val b.val _ _ (fusH_hmax fa) (fusH_hmax b.2.1)
      (abs_sub_lt_iff.mpr ⟨by linarith,by linarith [b.2.2]⟩)
    have Yeq : (c.val+N)/2=(c.val+b.val+1)/2 := by rw [Neq]; ring
    have hY := le_hmax tree
    rw [← Yeq] at hY tree
    refine ⟨0,N,⟨low,fun i hi => absurd hi (Nat.not_lt_zero _)⟩,first,fa,ba,?_,tree.isFusible,
      ?_,?_⟩
    · change N-c.val=(b.val+1-c.val)/2^0
      rw [Neq]; ring
    · change hmax c.val+1 ≤ _
      have := le_max_left (hmax c.val) (hmax b.val)
      omega
    · change 0+1+max (hmax c.val) (hmax b.val) ≤ _
      omega
  · push_neg at low
    have a1 : 1 ≤ c.val := by linarith [b.2.2]
    have iv := strip_spec a1
    set v := base c.val with hv
    set n := idx c.val with hn
    have fv : IsFusible v := iv.1
    have lo : Theorem6.edge v n ≤ c.val := by
      simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
    have hi : c.val<Theorem6.edge v (n+1) := by
      simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2
    have bv : b.val ≤ v := (base_spec a1).2.2 _ b.2.1 (by linarith)
    have aP : c.val<P := aB.trans_le BP
    have good := ih c.val fa aP v _ n iv
    have Tdef : T c.val=ref c.val v n := rfl
    have hTa : hmax c.val=hmax (T c.val)+1 := good.2
    have fTa : IsFusible (T c.val) := good.1
    have aff : ∀ y, ref y v n=T c.val+2*(y-c.val) := fun y => by
      rw [Tdef]; exact ref_affine v c.val y n
    have refE := ref_upper v n
    have Ta_lt : T c.val<v+1 := by have := aff (Theorem6.edge v (n+1)); linarith
    have Ta_gt : v<T c.val := by
      have e1 := aff (Theorem6.edge v n)
      rw [ref_lower] at e1
      have := bit_lt_one (show 1 ≤ hmax v+1+n by omega)
      linarith
    have v1a : v+1 ≤ c.val := by
      have := (Theorem6.edge_strict v).monotone (Nat.zero_le n)
      rw [Theorem6.edge_zero] at this
      linarith
    have wv1 := orderedOmegaDerivative_translate b fv bv
    obtain ⟨s',N',pr'⟩ := rec ⟨T c.val,fTa⟩ (by change T c.val<c.val; exact T_lt a1)
      (B := v+1) (bv.trans Ta_gt.le) Ta_lt (by linarith) wv1
    obtain ⟨lag',first',fx,bx,form',fY',hA',hB'⟩ := pr'
    change First b (T c.val) N' at first'
    change hmax (T c.val)+1 ≤ hmax ((T c.val+N')/2) at hA'
    change s'+1+max (hmax (T^[s'] (T c.val))) (hmax b.val) ≤ hmax ((T c.val+N')/2) at hB'
    have N'v : N' ≤ v+1 := first'.2.2 _ Ta_lt wv1
    have wE := orderedOmegaDerivative_bottom b (n+1) fv bv
    have NE : N ≤ Theorem6.edge v (n+1) := first.2.2 _ hi wE
    set y := c.val+(N'-T c.val)/2 with hy
    have refy : ref y v n=N' := by rw [aff y, hy]; ring
    have ay : c.val<y := by have := first'.1; rw [hy]; linarith
    have yE : y ≤ Theorem6.edge v (n+1) := by
      have := aff (Theorem6.edge v (n+1)); rw [hy]; linarith
    have stage_y : y<Theorem6.edge v (n+1) → y ≤ P → OrderedOmegaDerivative b y :=
      fun yl yP => (orderedOmegaDerivative_window_iff b ih fv (lo.trans_lt ay) yl yP).mpr
        (refy ▸ first'.2.1)
    have Ny : N=y := by
      rcases NE.lt_or_eq with NlE|NeE
      · have wr := (orderedOmegaDerivative_window_iff b ih fv (lo.trans_lt first.1) NlE NP).mp
          first.2.1
        have rN := aff N
        have := first'.2.2 _ (by rw [rN]; linarith [first.1]) wr
        have yN : y ≤ N := by rw [hy]; linarith
        exact le_antisymm (first.2.2 _ ay (stage_y (yN.trans_lt NlE) (yN.trans NP))) yN
      · rcases yE.lt_or_eq with ylt|yeq
        · have := first.2.2 _ ay (stage_y ylt (by linarith))
          exact le_antisymm this (by linarith)
        · rw [NeE,yeq]
    have Nform : N-c.val=(N'-T c.val)/2 := by rw [Ny,hy]; ring
    set Y := (c.val+N)/2 with hYdef
    have refY : ref Y v n=(T c.val+N')/2 := by rw [aff Y,hYdef]; linarith
    have loY : Theorem6.edge v n<Y := by rw [hYdef]; linarith [first.1]
    have hiY : Y<Theorem6.edge v (n+1) := by rw [hYdef]; linarith [first.1]
    have fY : IsFusible Y := Theorem6.inverse_window fv loY.le hiY (by
      change IsFusible (ref Y v n); rw [refY]; exact fY')
    have goodY := ih Y fY (by rw [hYdef]; linarith [first.1]) v _ n
      (Theorem6.iv_of_edges fv loY.le hiY)
    have hY : hmax Y=hmax ((T c.val+N')/2)+1 := by
      have g2 : hmax Y=hmax (ref Y v n)+1 := goodY.2
      rw [g2,refY]
    refine ⟨s'+1,N,⟨?_,?_⟩,first,fx,bx,?_,fY,?_,?_⟩
    · exact lag'.1
    · intro i hi
      cases i with
      | zero => exact low
      | succ j => exact lag'.2 j (by omega)
    · change N-c.val=(b.val+1-T^[s'] (T c.val))/2^(s'+1)
      rw [Nform,form',pow_succ,div_div]
    · change hmax c.val+1 ≤ hmax Y
      omega
    · change s'+1+1+max (hmax (T^[s'] (T c.val))) (hmax b.val) ≤ hmax Y
      omega

/-- The case a = b, and the test a = b = 1 with Y = 3/2. -/
theorem projection_diag {P : ℚ} (ih : IH P) (b : OmegaBase) (bP : b.val+1 ≤ P) :
    Lag b b.val 0 ∧ First b b.val (b.val+1) := by
  have w := orderedOmegaDerivative_translate b b.2.1 le_rfl
  obtain ⟨N,first,NB⟩ := first_exists b (show b.val<b.val+1 by linarith) w
  have low : b.val<b.val+1 := by linarith
  refine ⟨⟨low,fun i hi => absurd hi (Nat.not_lt_zero _)⟩,?_⟩
  rw [← first_low ih first (NB.trans bP) low]
  exact first

theorem projection_one {P : ℚ} (ih : IH P) (P2 : 2 ≤ P) :
    Lag omegaBaseOne 1 0 ∧ First omegaBaseOne 1 2 ∧ ((1:ℚ)+2)/2=3/2 := by
  have d := projection_diag ih omegaBaseOne (by change (1:ℚ)+1 ≤ P; linarith)
  change Lag omegaBaseOne 1 0 ∧ First omegaBaseOne 1 (1+1) at d
  rw [one_add_one_eq_two] at d
  exact ⟨d.1,d.2,by norm_num⟩

/-- The first witness increases with a (strictly at the midpoint). -/
theorem First.mono_left {b : OmegaBase} {a a' N N' : ℚ} (h : First b a N) (h' : First b a' N')
    (aa : a ≤ a') : N ≤ N' :=
  h.2.2 _ (aa.trans_lt h'.1) h'.2.1

theorem midpoint_strict_left {b : OmegaBase} {a a' N N' : ℚ} (h : First b a N)
    (h' : First b a' N') (aa : a<a') : (a+N)/2<(a'+N')/2 := by
  have := h.mono_left h' aa.le
  linarith

/-- Cofinality of lower stages in a higher stage makes N strictly increasing in b. -/
theorem First.stage_lt {b c : OmegaBase} {a N N' : ℚ} (bc : b.val<c.val) (h : First b a N)
    (h' : First c a N') : N<N' := by
  obtain ⟨y,ay,yN',wy⟩ := h'.2.1.cofinal bc a h'.1
  exact (h.2.2 y ay wy).trans_lt yN'

theorem midpoint_strict_stage {b c : OmegaBase} {a N N' : ℚ} (bc : b.val<c.val)
    (h : First b a N) (h' : First c a N') : (a+N)/2<(a+N')/2 := by
  have := First.stage_lt bc h h'
  linarith

/-- Transport at lag zero (grid visit). With a on grid m', b on grid nb,
L ≥ nb+1 and a pure visit at the occupied witness B of precision
hmax B+n0+1 ≥ m'+L, an actual trace reaches Y = (a+N)/2 at precision at
least the starting precision, hence at least L = s+L. -/
theorem transport_zero {P : ℚ} (ih : IH P) (b : OmegaBase) {a B N : ℚ} (fa : IsFusible a)
    (fB : IsFusible B) (ba : b.val ≤ a) (lag : Lag b a 0) (first : First b a N) (NB : N ≤ B)
    (BP : B ≤ P) {m' nb L n0 : ℕ} (ga : EnxLimit.Grid a m') (gb : EnxLimit.Grid b.val nb) (L1 : nb+1 ≤ L)
    (K : m'+L ≤ hmax B+n0+1) :
    ∃ d m, CellTrace ((a+N)/2+1) (cellR B n0) d (cellR ((a+N)/2) m) ∧
      hmax B+n0+1 ≤ hmax ((a+N)/2)+m+1 ∧ 0+L ≤ hmax ((a+N)/2)+m+1 := by
  have low : a<b.val+1 := lag.1
  have Neq := first_low ih first (NB.trans BP) low
  have Yeq : (a+N)/2=(a+b.val+1)/2 := by rw [Neq]; ring
  have tree := FusH.fuse a b.val _ _ (fusH_hmax fa) (fusH_hmax b.2.1)
    (abs_sub_lt_iff.mpr ⟨by linarith,by linarith [b.2.2]⟩)
  rw [← Yeq] at tree
  have gY : EnxLimit.Grid ((a+N)/2) (max m' nb+1) := by
    rw [Yeq]; exact gFuse (gUp ga (le_max_left _ _)) (gUp gb (le_max_right _ _))
  have Y0 : 0 ≤ (a+N)/2 := by rw [Yeq]; linarith [b.2.2, fa.nonneg]
  have YB : (a+N)/2 ≤ B := by linarith [first.1]
  obtain ⟨d,m,trace,prec,_⟩ := grid_visit_trace tree.isFusible fB Y0 YB n0 (max m' nb+1) gY
    (by have := max_le (show m' ≤ hmax B+n0 by omega) (show nb ≤ hmax B+n0 by omega); omega)
  exact ⟨d,m,trace,prec,by omega⟩

end

#print axioms First.unique
#print axioms Lag.unique
#print axioms first_exists
#print axioms first_low
#print axioms projection
#print axioms projection_diag
#print axioms projection_one
#print axioms First.mono_left
#print axioms midpoint_strict_left
#print axioms First.stage_lt
#print axioms midpoint_strict_stage
#print axioms transport_zero

end FusibleNumber.TheoremC.HeightBridge.EB.S3Project
