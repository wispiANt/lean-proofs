-- `LeafDatum`: the exact StrictLag datum in Cut case 2,
-- carried through shorten/pull to VisitBT, and the common endpoint Z+1-b_{H-p} through
-- BoundVisit, VisitAStage and Fixed; LagAtZ adapted to it.
module

public import Fusible.LeafExactB
public import Fusible.LeafCutCells
public import Fusible.LeafVisitAStage
public import Fusible.PureChart

@[expose] public section

/-! New module; `CutPull`, `BoundVisit` and `PureChart` unchanged.

* `endpoint`: for any strict lag (p, a, j) of V−b_H, with Z the exact stage
  of V (Z > 1), the lag ends at the common endpoint `cellR a j = Z+1−b_{H−p}`, Z is on grid
  H−p, and p ≤ H. From `Leaf_visitastage.finer_tick`; no hypothesis.
* `lagAtZ_fails_succ`: at a successor stage with h(Z) < H−p (the j* > h(Z))
  the lag index is positive, so the old `Leaf_purechart.LagAtZ` (base Z−b_{H−p}, index 0) fails.
* Cut case 2 with the datum `StrictLag (V−b_H) p (Z−b_j) 0`: `CaseCutT`, `CutCellsT`, `CutT`,
  `MakeCutT`; `shortenT`/`pullT` emit `Leaf_exactb.VisitBT`.
* `BoundVisitE`, `VisitAStageE`, `FixedE`: the old statements plus the endpoint equality.
* `lagAtZE_proved`, `chartTransport_of_inner`, `pureMatch_of_inner`: LagAtZ adapted and proved;
  PureMatch then needs only `InnerScale`. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration (Normal tail VisitA)
noncomputable section
set_option maxHeartbeats 1600000

variable {C n D l K H : ℕ} {P v F g X V θ r : ℚ}

/-! ## The common endpoint -/

/-- Every strict lag of V−b_H ends at Z+1−b_{H−p}, where Z > 1 is V's exact stage: on the
predecessor a of Z = S a at index H−p−h(Z) (positive when h(Z) < H−p), or the translate on
Z−b_{H−p} for a limit Z. Z is on grid H−p. -/
theorem endpoint {P V a : ℚ} {H l p j : ℕ} (ih : IH P) (vp : V < P) (gv : EnxLimit.Grid V l)
    (lH : l < H) {B : OmegaBase} (ex : ExactOrderedOmegaDerivative B V) (B1 : 1 < B.val)
    (lag : StrictLag (V-bit H) p a j) :
    cellR a j = B.val+1-bit (H-p) ∧ EnxLimit.Grid B.val (H-p) ∧ p ≤ H := by
  obtain ⟨p0, a0, j0, pH, lag0, cases⟩ := Leaf_visitastage.finer_tick ih vp gv lH ex B1
  obtain ⟨e1, e2, e3⟩ := lag_unique lag0 lag
  refine ⟨?_, ?_, by omega⟩
  · rcases cases with ⟨-, hS, hp⟩ | ⟨-, -, hj, ha⟩
    · rw [e2] at hS
      rw [e1, e2, e3] at hp
      rw [Leaf_visitastage.cell_bit, hS, ← hp]
    · rw [← e3, hj, ← e2, ha, e1, Leaf_visitastage.cell_zero]
      ring
  · rcases cases with ⟨fa, hS, hp⟩ | ⟨-, gB, -, -⟩
    · have hB : hmax B.val = hmax a0+1 := by rw [← hS]; exact hmax_succ fa
      exact Splits.gridF B.2.1 (by omega)
    · rw [← e1]; exact gB

/-- MISMATCH witness for `Leaf_purechart.LagAtZ`. At a successor stage Z with h(Z) < H−p
("positive on a at precision j* > h(Z)") the lag index is positive, so V−b_H has no
strict lag ending on base Z−b_{H−p} at index 0. -/
theorem lagAtZ_fails_succ {P V a : ℚ} {H l p j : ℕ} (ih : IH P) (vp : V < P)
    (gv : EnxLimit.Grid V l) (lH : l < H) {B : OmegaBase} (ex : ExactOrderedOmegaDerivative B V)
    (B1 : 1 < B.val) (succ : IsSucc B.val) (deep : hmax B.val < H-p)
    (lag : StrictLag (V-bit H) p a j) :
    0 < j ∧ ¬ StrictLag (V-bit H) p (B.val-bit (H-p)) 0 := by
  have pos : 0 < j := by
    obtain ⟨p0, a0, j0, -, lag0, cases⟩ := Leaf_visitastage.finer_tick ih vp gv lH ex B1
    obtain ⟨e1, e2, e3⟩ := lag_unique lag0 lag
    rcases cases with ⟨fa, hS, hp⟩ | ⟨ns, -⟩
    · have hB : hmax B.val = hmax a0+1 := by rw [← hS]; exact hmax_succ fa
      omega
    · exact absurd succ ns
  exact ⟨pos, fun lag' => by have := (lag_unique lag lag').2.2; omega⟩

/-! ## Cut case 2 with the datum -/

/-- `Leaf_cutcells.CaseCut` with case 2 carrying `StrictLag (V−b_H) p (Z−b_j) 0` (j = H−p)
in place of `∃ A i, StrictLag (V−b_H) p A i`. This is the exact extra field CaseCut needs. -/
def CaseCutT : Prop := ∀ {C n K k l D : ℕ} {P v F g θ X V ξ a ρ : ℚ} {f p q : ℕ},
  Integration.Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = Integration.tail P v g n →
  Integration.Proper θ ξ (hmax g) k → 0 < ξ → InfiniteLeftRank (V-bit (hmax g)+ξ) →
  Integration.VisitA (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) →
  StrictLag (V-bit (hmax g)+ξ) p a 0 → InteriorPrefix (ref P v n-θ+ξ) q (a+1+ρ) → q < p →
  EnxLimit.Grid a f → p+f ≤ k → 0 < ρ → ρ < bit (f+1) →
  ∃ (Z : ℚ) (j : ℕ), IsFusible Z ∧ a < Z ∧ EnxLimit.Grid Z j ∧ j < f ∧ Z-a < bit j ∧
    Z+1 ≤ ref P v n-θ+ξ ∧
    (∃ b : OmegaBase, b.val = Z ∧
      OrderedOmegaDerivative b (ref P v n-θ+(ξ-bit p*(bit j-(Z-a))))) ∧
    ((hmax g ≤ p+j ∧ 0 ≤ ξ-bit p*(bit j-(Z-a)) ∧
        EnxLimit.Grid (ξ-bit p*(bit j-(Z-a))) (p+j) ∧
        InfiniteLeftRank (V-bit (hmax g)+(ξ-bit p*(bit j-(Z-a)))) ∧
        ∃ i, j = hmax Z+1+i ∧
          CellTrace 1 (V-bit (hmax g)+(ξ-bit p*(bit j-(Z-a)))) (p-1) (cellR Z i)) ∨
      (p+j = hmax g ∧ ξ = bit p*(bit j-(Z-a)) ∧ StrictLag (V-bit (hmax g)) p (Z-bit j) 0 ∧
        ∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b V))

theorem caseCut_of_T (cut : CaseCutT) : Leaf_cutcells.CaseCut := by
  intro C n K k l D P v F g θ X V ξ a ρ f p q z h eq proper pos inf visit s t o ga pf r rl
  obtain ⟨Z, j, fZ, aZ, gZ, jf, small, top, stage, cases⟩ :=
    cut z h eq proper pos inf visit s t o ga pf r rl
  refine ⟨Z, j, fZ, aZ, gZ, jf, small, top, stage, cases.imp id ?_⟩
  rintro ⟨c, x, lag, st⟩
  exact ⟨c, x, ⟨_, _, lag⟩, st⟩

/-- `L_cutpull.CutCells` with the same case-2 datum. -/
def CutCellsT : Prop := ∀ {C n K k l D : ℕ} {P v F g θ X V ξ : ℚ},
  Integration.Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = Integration.tail P v g n →
  Integration.Proper θ ξ (hmax g) k → 0 < ξ → InfiniteLeftRank (V-bit (hmax g)+ξ) →
  Integration.VisitA (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) →
  ∃ (Z a ρ δ : ℚ) (f p q j : ℕ),
    StrictLag (V-bit (hmax g)+ξ) p a 0 ∧
    InteriorPrefix (ref P v n-θ+ξ) q (a+1+ρ) ∧ q < p ∧
    EnxLimit.Grid a f ∧ 0 < ρ ∧ ρ < bit (f+1) ∧
    EnxLimit.Grid Z f ∧ a < Z ∧ Limit Z ∧ EnxLimit.Grid Z j ∧ Z-a < bit j ∧
    Z+1 ≤ ref P v n-θ+ξ ∧
    δ = bit p*(bit j-(Z-a)) ∧
    EnxLimit.Grid (ref P v n-θ+(ξ-δ)) (p+j) ∧
    (∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b (ref P v n-θ+(ξ-δ))) ∧
    ((p+j < k ∧ Integration.Proper θ (ξ-δ) (hmax g) (p+j) ∧
        InfiniteLeftRank (V-bit (hmax g)+(ξ-δ)) ∧
        ∃ i, j = hmax Z+1+i ∧ CellTrace 1 (V-bit (hmax g)+(ξ-δ)) (p-1) (cellR Z i)) ∨
      (p+j = hmax g ∧ ξ = δ ∧ StrictLag (V-bit (hmax g)) p (Z-bit j) 0 ∧
        ∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b V))

theorem cutCells_of_T (cells : CutCellsT) : L_cutpull.CutCells := by
  intro C n K k l D P v F g θ X V ξ z h eq proper pos inf visit
  obtain ⟨Z, a, ρ, δ, f, p, q, j, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
    s15, cases⟩ := cells z h eq proper pos inf visit
  refine ⟨Z, a, ρ, δ, f, p, q, j, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
    s15, cases.imp id ?_⟩
  rintro ⟨c, x, lag, st⟩
  exact ⟨c, x, ⟨_, _, lag⟩, st⟩

/-- `Leaf_cutcells.cutCells_proved`, word for word, for the strengthened forms: it goes
through unchanged (case 2 is passed on as is). -/
theorem cutCellsT_proved (first : Leaf_cutcells.FirstCells) (cut : CaseCutT) : CutCellsT := by
  intro C n K k l D P v F g θ X V ξ z h eq proper pos inf visit
  obtain ⟨a, ρ, f, p, q, source, target, order, ga, pf, rise, ρlt⟩ :=
    first z h eq proper pos inf visit
  obtain ⟨Z, j, fZ, aZ, gZ, jf, small, top, stage, cases⟩ :=
    cut z h eq proper pos inf visit source target order ga pf rise ρlt
  have gZf : EnxLimit.Grid Z f := gUp gZ jf.le
  have lim : Limit Z := Leaf_cutcells.limit_by_adjacency source.1 source.2.1 fZ aZ gZ small
  obtain ⟨gap, -⟩ := PullBack.gap_exceeds_two_rho ga gZf aZ ρlt
  have Rg := h.R_grid
  have aligned : EnxLimit.Grid (ref P v n-θ+(ξ-bit p*(bit j-(Z-a)))) (p+j) := by
    rcases cases with ⟨Hj, -, gξ, -⟩ | ⟨Hj, xd, -⟩
    · exact gAdd (gUp Rg Hj) gξ
    · rw [← xd, sub_self, add_zero, Hj]; exact Rg
  refine ⟨Z, a, ρ, bit p*(bit j-(Z-a)), f, p, q, j, source, target, order, ga, rise, ρlt,
    gZf, aZ, lim, gZ, small, top, rfl, aligned, stage, ?_⟩
  rcases cases with ⟨Hj, nn, gξ, inf', walk⟩ | c2
  · left
    obtain ⟨-, -, -, ξθ, room⟩ := proper
    have dpos : 0 < bit p*(bit j-(Z-a)) := mul_pos (bit_pos p) (by linarith)
    have e1 : bit p*(bit j-(Z-a)) = bit (p+j) - bit p*(Z-a) := by
      rw [PullBack.bit_add]; ring
    have e2 : bit (p+f) = bit p * bit f := PullBack.bit_add p f
    have bk : bit k ≤ bit (p+f) := bit_le pf
    have m : bit p * bit f ≤ bit p * (Z-a) := mul_le_mul_of_nonneg_left gap (bit_pos p).le
    refine ⟨by omega, ⟨Hj, gξ, nn, by linarith, by linarith⟩, inf', walk⟩
  · exact .inr c2

/-- The cases of `Integration.Cut` with the case-2 datum. -/
def CasesT (V θ ξ Z δ : ℚ) (H k p j : ℕ) : Prop :=
  (p+j < k ∧ Integration.Proper θ (ξ-δ) H (p+j) ∧ InfiniteLeftRank (V-bit H+(ξ-δ)) ∧
      ∃ i, j = hmax Z+1+i ∧ CellTrace 1 (V-bit H+(ξ-δ)) (p-1) (cellR Z i)) ∨
    (p+j = H ∧ ξ = δ ∧ StrictLag (V-bit H) p (Z-bit j) 0 ∧
      ∃ b : OmegaBase, b.val = Z ∧ OrderedOmegaDerivative b V)

/-- `Integration.Cut` whose `cases` field carries the datum (integration may instead replace
the field `cases` by `CasesT`). -/
def CutT (P V R θ ξ Z a ρ δ : ℚ) (H k p q j : ℕ) : Prop :=
  Integration.Cut P V R θ ξ Z a ρ δ H k p q j ∧ CasesT V θ ξ Z δ H k p j

def MakeCutT : Prop := ∀ {C n K k l D : ℕ} {P v F g θ X V ξ : ℚ},
  Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = tail P v g n →
  Integration.Proper θ ξ (hmax g) k → 0 < ξ → InfiniteLeftRank (V-bit (hmax g)+ξ) →
  VisitA (V-bit (hmax g)+ξ) (ref P v n-θ+ξ) →
  ∃ Z a ρ δ p q j, CutT P V (ref P v n-θ) θ ξ Z a ρ δ (hmax g) k p q j

theorem makeCut_of_T (mk : MakeCutT) : Integration.MakeCut := by
  intro C n K k l D P v F g θ X V ξ z h eq proper pos inf visit
  obtain ⟨Z, a, ρ, δ, p, q, j, u, -⟩ := mk z h eq proper pos inf visit
  exact ⟨Z, a, ρ, δ, p, q, j, u⟩

/-- MakeCut with the datum, from `CutCellsT` (L_cutpull.makeCut_proved's construction). -/
theorem makeCutT_proved (cells : CutCellsT) : MakeCutT := by
  intro C n K k l D P v F g θ X V ξ z h eq proper pos inf visit
  obtain ⟨Z, a, ρ, δ, f, p, q, j, source, target, order, ga, rise, ρlt, gZf, aZ, lim, gZ,
    small, top, delta, aligned, stage, cases⟩ := cells z h eq proper pos inf visit
  obtain ⟨gap, two⟩ := PullBack.gap_exceeds_two_rho ga gZf aZ ρlt
  have ξθ := proper.2.2.2.1
  have below : ref P v n - θ + ξ < P := by linarith [h.ref_lt]
  refine ⟨Z, a, ρ, δ, p, q, j,
    { ih := h.failed.ih
      below := below
      aligned := aligned
      stage := stage
      old := proper
      pos := pos
      source := source
      target := target
      order := order
      lim := lim
      grid := gZ
      small := small
      wide := by linarith
      rise := rise
      top := top
      delta := delta
      cases := cases.imp id fun ⟨c, x, lag, st⟩ => ⟨c, x, ⟨_, _, lag⟩, st⟩ }, cases⟩

/-- `Integration.shorten` for `CutT`: the Visit B exit carries the datum (`VisitBT`). -/
theorem shortenT (lower : Integration.LowerFirst)
    {R ξ Z a ρ δ : ℚ} {k p q j : ℕ} (u : CutT P V R θ ξ Z a ρ δ H k p q j) :
    Leaf_exactb.VisitBT V R H ∨ ∃ ξ' k', k' < k ∧ Integration.Proper θ ξ' H k' ∧
      InfiniteLeftRank (V-bit H+ξ') ∧ Integration.Early (V-bit H+ξ') (R+ξ') := by
  obtain ⟨u, cs⟩ := u
  obtain ⟨t,e,tq,zb,lo,hi,b1,b2,b3,lt,eq,tr⟩ := lower u
  obtain ⟨lead,same⟩ := Walk6.crossing_visits_Z e zb lo hi u.rise (tq.trans_lt u.order) u.grid
    u.small (eq.trans_eq u.delta)
  unfold StrictRankEdge.scale at lt lead
  rw [same] at lt lead tr
  rcases cs with ⟨sm,good,inf,i,prec,walk⟩ | ⟨cut,zero,lag,b,hb,stage⟩
  · have early := PullBack.case_one_meeting (p := p) (t := t+1) (j := j)
      (M := hmax Z+1+e.idx) (Nat.succ_pos _) lt
    have z1 : 1 ≤ Z := by linarith [u.source.2.1,u.wide,u.rise]
    exact .inr ⟨ξ-δ,p+j,sm,good,inf,Z,i,e.idx,p-1,t,u.lim.1,z1,walk,tr,by omega,by omega⟩
  · subst zero
    rw [sub_self,add_zero] at tr
    have hj : H-p = j := by omega
    rw [← hj] at lag
    exact .inl ⟨Z,p,t,e.idx,b,lag,u.lim,hb,stage,tr,by omega,by omega⟩

/-- `Integration.pull` with `MakeCutT`: the exits are Visit A or Visit B with the datum. -/
theorem pullT (prior : Integration.PriorVisit) (stage : Integration.PrefixStage)
    (makeCut : MakeCutT) (lower : Integration.LowerFirst)
    (z : Normal C P v F g n D l X V) (h : Tail C P v F g n θ X V K)
    (eq : θ = tail P v g n) (k : ℕ) (ξ : ℚ) (proper : Integration.Proper θ ξ (hmax g) k)
    (inf : InfiniteLeftRank (V-bit (hmax g)+ξ))
    (early : Integration.Early (V-bit (hmax g)+ξ) (ref P v n-θ+ξ)) :
    VisitA (V-bit (hmax g)) (ref P v n-θ) ∨ Leaf_exactb.VisitBT V (ref P v n-θ) (hmax g) := by
  induction k using Nat.strong_induction_on generalizing ξ with
  | h k rec =>
    have st := Integration.prefix_order stage h proper inf
    have first := Integration.first_meeting prior h.failed.ih inf
      (by linarith [h.FV,h.F_lt_ref] : V-bit (hmax g)+ξ < ref P v n-θ+ξ)
      (by linarith [h.ref_lt,proper.2.2.2.1]) st early
    rcases proper.2.2.1.eq_or_lt with zero | pos
    · rw [← zero,add_zero,add_zero] at first
      exact .inl first
    obtain ⟨Z,a,ρ,δ,p,q,j,u⟩ := makeCut z h eq proper pos inf first
    rcases shortenT lower u with b | ⟨η,k',lt,next,rank,visit⟩
    · exact .inr b
    exact rec k' lt η next rank visit

/-! ## The endpoint through Visit A, BoundVisit and Fixed -/

/-- `L_boundvisit.VisitAStage` plus the endpoint equality of the Visit A lag. -/
def VisitAStageE : Prop := ∀ {C n K l D : ℕ} {P v F g θ X V : ℚ},
  Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = tail P v g n →
  ¬ InfiniteLeftRank (ref P v n) → F+bit (K+1) < V →
  VisitA (V-bit (hmax g)) (ref P v n-θ) →
  ∀ {a : ℚ} {p j : ℕ} {B : OmegaBase},
    StrictLag (V-bit (hmax g)) p a j → ExactOrderedOmegaDerivative B V → 1 < B.val →
    cellR a j = B.val+1-bit (hmax g-p) ∧
    ∃ t i, CellTrace 1 (ref P v n-θ) t (cellR B.val i) ∧ hmax g-p < hmax B.val+1+i ∧
      t+1+(hmax B.val+1+i) < hmax g

theorem visitAStage_of_E (visitA : VisitAStageE) : L_boundvisit.VisitAStage := by
  intro C n K l D P v F g θ X V z h eq fin lt vA a p j B lag ex b1
  exact (visitA z h eq fin lt vA lag ex b1).2

theorem visitAStageE_of (visitA : L_boundvisit.VisitAStage) : VisitAStageE := by
  intro C n K l D P v F g θ X V z h eq fin lt vA a p j B lag ex b1
  have lH : l < hmax g := by have := z.deep; omega
  exact ⟨(endpoint h.failed.ih z.belowV z.gridV lH ex b1 lag).1,
    visitA z h eq fin lt vA lag ex b1⟩

theorem visitAStageE_proved (base : Leaf_visitastage.PureBaseGe) : VisitAStageE :=
  visitAStageE_of (Leaf_visitastage.VisitAStage_proved base)

/-- `Leaf_exactb.BoundVisitT` with the endpoint equality on the lag it returns. -/
def BoundVisitE : Prop := ∀ {C n K l D : ℕ} {P v F g θ X V : ℚ},
  Normal C P v F g n D l X V → Tail C P v F g n θ X V K → θ = tail P v g n →
  ¬ InfiniteLeftRank (ref P v n) → F+bit (K+1) < V →
  VisitA (V-bit (hmax g)) (ref P v n-θ) ∨ Leaf_exactb.VisitBT V (ref P v n-θ) (hmax g) →
  ∃ (Z b : ℚ) (p q k s i : ℕ),
    (∃ a j, StrictLag (V-bit (hmax g)) p a j ∧ cellR a j = Z+1-bit (hmax g-p)) ∧
    1 < Z ∧ (∃ B : OmegaBase, B.val = Z ∧ ExactOrderedOmegaDerivative B V) ∧
    StrictLag (ref P v n-θ) q b k ∧ CellTrace 2 (cellR b k) s (cellR Z i) ∧
    hmax g+1 ≤ hmax Z+1+i+p ∧ q+s+(hmax Z+1+i)+2 ≤ hmax g

theorem boundVisitT_of_E (bv : BoundVisitE) : Leaf_exactb.BoundVisitT := by
  intro C n K l D P v F g θ X V z h eq fin lt R visit
  obtain ⟨Z, b, p, q, k, s, i, ⟨a, j, lag, -⟩, rest⟩ := bv z h eq fin lt visit
  exact ⟨Z, b, p, q, k, s, i, ⟨a, j, lag⟩, rest⟩

theorem boundVisitE_of (bv : Leaf_exactb.BoundVisitT) : BoundVisitE := by
  intro C n K l D P v F g θ X V z h eq fin lt visit
  obtain ⟨Z, b, p, q, k, s, i, ⟨a, j, lag⟩, Z1, ⟨B, hB, ex⟩, rest⟩ := bv z h eq fin lt visit
  have lH : l < hmax g := by have := z.deep; omega
  obtain ⟨e, -, -⟩ := endpoint h.failed.ih z.belowV z.gridV lH ex (by rw [hB]; exact Z1) lag
  rw [hB] at e
  exact ⟨Z, b, p, q, k, s, i, ⟨a, j, lag, e⟩, Z1, ⟨B, hB, ex⟩, rest⟩

/-- BoundVisit with the endpoint, under VisitAStage only (ExactB is proved in Leaf_exactb). -/
theorem boundVisitE_proved (visitA : L_boundvisit.VisitAStage) : BoundVisitE :=
  boundVisitE_of (Leaf_exactb.boundVisitT_proved visitA)

/-- The swap in `Integration.finite_case`: `pullT` then `BoundVisitE` give the old
`BoundVisit` conclusion with the endpoint on the lag. -/
theorem bound_of_pullT (prior : Integration.PriorVisit) (stage : Integration.PrefixStage)
    (makeCut : MakeCutT) (lower : Integration.LowerFirst) (bv : BoundVisitE)
    (z : Normal C P v F g n D l X V) (h : Tail C P v F g n θ X V K)
    (eq : θ = tail P v g n) (fin : ¬ InfiniteLeftRank (ref P v n)) (lt : F+bit (K+1) < V)
    (k : ℕ) (ξ : ℚ) (proper : Integration.Proper θ ξ (hmax g) k)
    (inf : InfiniteLeftRank (V-bit (hmax g)+ξ))
    (early : Integration.Early (V-bit (hmax g)+ξ) (ref P v n-θ+ξ)) :
    ∃ (Z b : ℚ) (p q k s i : ℕ),
      (∃ a j, StrictLag (V-bit (hmax g)) p a j ∧ cellR a j = Z+1-bit (hmax g-p)) ∧
      1 < Z ∧ (∃ B : OmegaBase, B.val = Z ∧ ExactOrderedOmegaDerivative B V) ∧
      StrictLag (ref P v n-θ) q b k ∧ CellTrace 2 (cellR b k) s (cellR Z i) ∧
      hmax g+1 ≤ hmax Z+1+i+p ∧ q+s+(hmax Z+1+i)+2 ≤ hmax g :=
  bv z h eq fin lt (pullT prior stage makeCut lower z h eq k ξ proper inf early)

/-- `Integration.Fixed` with the endpoint on its lag (integration may instead strengthen the
field `Fixed.lag` to this). -/
def FixedE (P v X V R Z : ℚ) (n l H p : ℕ) : Prop :=
  Integration.Fixed P v X V R Z n l H p ∧
    ∃ a j, StrictLag (V-bit H) p a j ∧ cellR a j = Z+1-bit (H-p)

theorem fixed_of_E {R Z : ℚ} {p : ℕ} (f : FixedE P v X V R Z n l H p) :
    Integration.Fixed P v X V R Z n l H p := f.1

/-- The endpoint is already determined by `Fixed` and `Column`: V < P, V on grid l < H, Z the
exact stage above 1, and `Fixed.lag`. -/
theorem fixed_endpoint {R Z Y b : ℚ} {p L q k s i : ℕ}
    (f : Integration.Fixed P v X V R Z n l H p)
    (u : Integration.Column X V R Z Y v b n l H p L q k s i) :
    ∃ a j, StrictLag (V-bit H) p a j ∧ cellR a j = Z+1-bit (H-p) ∧
      EnxLimit.Grid Z (H-p) ∧ p ≤ H := by
  obtain ⟨B, hB, ex⟩ := f.stage
  obtain ⟨a, j, lag⟩ := f.lag
  have vp : V < P := (lt_of_lt_of_le u.order u.upper).trans f.below
  have lH : l < H := by have := f.deep; omega
  obtain ⟨e, gZ, pH⟩ :=
    endpoint f.ih vp (gUp u.gv u.length) lH ex (by rw [hB]; exact f.major) lag
  rw [hB] at e gZ
  exact ⟨a, j, lag, e, gZ, pH⟩

theorem fixedE_of {R Z Y b : ℚ} {p L q k s i : ℕ}
    (f : Integration.Fixed P v X V R Z n l H p)
    (u : Integration.Column X V R Z Y v b n l H p L q k s i) :
    FixedE P v X V R Z n l H p := by
  obtain ⟨a, j, lag, e, -⟩ := fixed_endpoint f u
  exact ⟨f, a, j, lag, e⟩

/-! ## LagAtZ adapted -/

/-- `Leaf_purechart.LagAtZ` adapted to a successor stage: the strict lag of V−b_H ends at the
common endpoint Z+1−b_{H−p}, on base Z−b_{H−p} at index 0 (limit Z) or on the predecessor at a
positive index (successor Z). -/
def LagAtZE : Prop := ∀ {P v X V R Z Y b : ℚ} {n l H p L q k s i : ℕ},
  Integration.Fixed P v X V R Z n l H p → Integration.Column X V R Z Y v b n l H p L q k s i →
  ∃ a j, StrictLag (V-bit H) p a j ∧ cellR a j = Z+1-bit (H-p)

/-- From the carried datum (`FixedE`). -/
theorem lagAtZE_of_fixedE {R Z : ℚ} {p : ℕ} (f : FixedE P v X V R Z n l H p) :
    ∃ a j, StrictLag (V-bit H) p a j ∧ cellR a j = Z+1-bit (H-p) := f.2

/-- Proved outright: Fixed and Column already carry what `endpoint` needs. -/
theorem lagAtZE_proved : LagAtZE := by
  intro P v X V R Z Y b n l H p L q k s i f u
  obtain ⟨a, j, lag, e, -⟩ := fixed_endpoint f u
  exact ⟨a, j, lag, e⟩

/-- `Leaf_purechart.chartTransport_of` with the adapted lag: ChartTransport from `InnerScale`
alone. -/
theorem chartTransport_of_inner (h2 : Leaf_purechart.InnerScale) :
    Leaf_purechart.ChartTransport := by
  intro P v X V R Z Y b n l H p L q k s i f u q0
  obtain ⟨a, j, lag, e, gZ, -⟩ := fixed_endpoint f u
  refine ⟨V - bit H, cellR a j, lag.2.2, ?_, ?_, ?_⟩
  · linarith [bit_pos H, u.order]
  · rw [e]; linarith [bit_pos (H-p)]
  · intro hp
    have sc := h2 f u q0 hp
    refine ⟨?_, sc⟩
    have Cc := Leaf_purechart.charts_of_prefix lag.2.2
    have xs := Cc.pos (p-1) (by omega)
    change T^[p-1+1] (V - bit H) - 1 < base (T^[p-1] (V - bit H)) at xs
    rw [Nat.sub_add_cancel hp, lag.2.2.to_trace.at_end, e] at xs
    have ga : EnxLimit.Grid (Z - bit (H-p)) (H-p) := gSub gZ (grid_bit (H-p))
    have fc : IsFusible (base (T^[p-1] (V - bit H))) := Cc.fus (p-1) (by omega)
    have gc : EnxLimit.Grid (base (T^[p-1] (V - bit H))) (H-p) :=
      Splits.gridF fc (by have := u.length; have := f.deep; omega)
    have st := gStep ga gc (by linarith)
    change Z - bit (H-p) + bit (H-p) ≤ _ at st
    linarith

theorem pureChartVisits_of_inner (h2 : Leaf_purechart.InnerScale) :
    L_columncompare.PureChartVisits :=
  Leaf_purechart.pureChartVisits_proved (chartTransport_of_inner h2)

/-- Integration's PureMatch slot under `InnerScale` only (the LagAtZ binder is dropped). -/
theorem pureMatch_of_inner (h2 : Leaf_purechart.InnerScale) : Integration.PureMatch :=
  L_columncompare.pureMatch_proved (pureChartVisits_of_inner h2)

end

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.endpoint
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.lagAtZ_fails_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.caseCut_of_T
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.cutCells_of_T
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.cutCellsT_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.makeCut_of_T
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.makeCutT_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.shortenT
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.pullT
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.visitAStage_of_E
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.visitAStageE_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.boundVisitT_of_E
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.boundVisitE_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.bound_of_pullT
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.fixed_endpoint
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.fixedE_of
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.lagAtZE_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.chartTransport_of_inner
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_datum.pureMatch_of_inner
