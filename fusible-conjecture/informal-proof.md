# Conjecture 7.1 of Erickson, Nivasch and Xu: the proof the Lean development follows

**Theorem.** Let $x$ be a fusible number, $y=s(x)$ its successor and $m=y-x$. For
$n\ge1$ put $\ell_n=y+1-2^{1-n}m$ and $I_{x,n}=[\ell_n,\ell_{n+1})$. Every fusible number
in $I_{x,n}$ can be written as $s^{(n)}(x)\sim z$ for some fusible
$z\in[x+1-2^{1-n}m,\,x+1)$.

This is Conjecture 7.1 of J. Erickson, G. Nivasch and J. Xu, *Fusible numbers and Peano
Arithmetic*, Logical Methods in Computer Science 18(3) (2022), article 6,
[doi:10.46298/lmcs-18(3:6)2022](https://doi.org/10.46298/lmcs-18(3:6)2022)
([arXiv:2003.14342v9](https://arxiv.org/abs/2003.14342v9), §7); below, ENX. In ENX's words
the conjecture states that every fusible number is *meek*. The Lean statement is
`FusibleNumber.conj_7_1` from `google-deepmind/formal-conjectures` (commit `9097e2f9`,
`FormalConjectures/Paper/FusibleNumber.lean`), restated in `Challenge.lean`.

**What this document is.** It walks through the argument that the Lean proof follows,
section by section, and names the Lean modules (all under `Fusible/`) where each step is
proved. Several steps are long case analyses or walk-counting inductions. For those we
state the claim and the idea; their complete form exists only in Lean. The proof is the
Lean development, checked by the Lean kernel and Comparator. AI readers checked an earlier
written version of §§4–9 below. They found no error in any step they could recompute but
could not confirm every step from the text alone. The steps they marked as sketched
(stopped synchronization, the distance to the next infinite point, and the identification
with the catalog statement) are now proved in Lean, in `StoppedSync` and `Distance`;
Comparator checks that the proved declaration in `Solution.lean` has the same statement as
the declaration in `Challenge.lean`.

## 1. The statement in Lean and its equivalence with ENX

A rational is *fusible* if it lies in the least set containing $0$ and closed under
$a\sim b=(a+b+1)/2$ whenever $|a-b|<1$ (`FusibleNumber.IsFusible`, `Challenge.lean` and
`Fusible/FusBase.lean`; the two definitions are the same inductive type, character for
character). The catalog statement quantifies over rationals $x<y$, both fusible, with no
fusible number strictly between them, so $y=s(x)$. With $m=y-x$ and
$\ell(n)=y+1-m/2^n$, it says: if $q$ is fusible and $\ell(n)\le q<\ell(n+1)$, then
$2q-1-x-(2-2^{-n})m$ is fusible.

Four bookkeeping differences separate it from ENX (they are listed in the docstring of
`conj_7_1`). Catalog index $n\ge0$ is ENX index $n+1\ge1$. By ENX Corollary 2.13,
$s^{(n+1)}(x)=x+(2-2^{-n})m$, which the catalog writes explicitly. Adjacency replaces
"$y$ is the successor of $x$". The catalog names the partner
$z=2q-1-s^{(n+1)}(x)$, the unique solution of $q=s^{(n+1)}(x)\sim z$, instead of asking
for some $z$. The range of $z$ and the legality of the fusion are automatic: with
$d=m/2^n$ and $c=s^{(n+1)}(x)=x+2m-d$, the window bounds give
$1-2m\le z-c<1-2m+d$, hence $x+1-d\le z<x+1$ and $|c-z|<1$ (`Framework.iv_facts`).
So the Lean theorem is ENX Conjecture 7.1 for every $n\ge1$, nothing weakened.

The Lean statement is reached as follows. `Solution.lean` proves `FusibleNumber.conj_7_1`
by `FusibleNumber.Main.conj_7_1` (module `Main`), which unpacks
`Integration.partner_final : PartnerMembership` (module `IntegrationFinal`).
`PartnerMembership` (`ResidualEquivalence`) is the same statement with adjacency and window
membership bundled as `InIv x y q n` (`Framework`); it still takes `IsFusible q` separately.

## 2. Facts taken from ENX, proved in Lean

Write $h(z)$ for the maximum height of a fusion tree of $z$ (`FusBase.hmax`; leaves have
height $0$), $b_k=2^{-k}$, $G_k=b_k\mathbb Z$, and $\nu(z)$ for the least $k$ with
$z\in G_k$. The table summarizes the main results from ENX §2 used in Lean. `FusBase` also includes
elementary fusion and dyadic facts and the construction in Lemma 2.2. Some proofs and
intermediate statements differ from ENX.

| ENX | Statement used | Lean |
|---|---|---|
| Lemma 2.3 | The fusible numbers are well-ordered (part of Theorem 1.1; the Lean proof uses partially well-ordered sums) | `FusBase.wellFounded_lt` |
| Lemma 2.4 | The fusible set is closed. With Lemma 2.3, every rational $t\ge0$ has a largest fusible number at most $t$ | `EnxClosed.closed`, `EnxClosed.exists_pred` |
| Corollary 2.7 | A tree of height $n$ for $z$ gives $z\in G_n$ | `FusBase.FusH.dyadic_self` |
| Lemmas 2.8, 2.9 | A tree of height $n$ for $z$ gives a tree of height $n+1$ for $z+2^{-(n+1)}$. If $n>0$, then $z-2^{-n}$ has a tree of height at least $n-1$, so it is fusible. Well-ordering and Lemma 2.8 bound the heights for fixed $z$, so $h(z)$ is finite | `FusBase.FusH.add`, `FusBase.FusH.sub_high`, `FusBase.heights_bdd` |
| Lemma 2.12 | $s(z)=z+2^{-(h(z)+1)}$ and $h(s(z))=h(z)+1$ | `FusBase.succ_eq`, `FusBase.hmax_succ` |
| Corollary 2.13 | The fusible numbers in $[z,z+2m(z))$ are exactly the iterated successors | `EnxRun`, `FusBase` |
| Lemmas 2.11, 2.15, 2.16 and the forward implication of Corollary 2.17 | For a limit $z$: $h(z)>\nu(z)$, and $z\in G_q$ implies that $z-2^{-q}$ is fusible. Lean adapts the proof of Lemma 2.11, keeping both cases $z=x+1$ and $z=x\sim y$ with $y$ a limit, for fusible operands | `EnxLimit` |

Here a *limit* is a positive fusible number that is not a successor. Write $m(z)=s(z)-z$.
The steps below are not taken from ENX.

## 3. The induction statement and the canonical descent

For $q\ge1$ let the *base* $v$ be the largest fusible number at most $q-1$ (it exists by
closedness) and $n$ the index of the window $[\ell(n),\ell(n+1))$ over $v$ that contains
$q$. The *canonical descent* $Tq$ is the partner $2q-1-c$, with $c=s^{(n+1)}(v)$.
The proof proves more than the conjecture. **Good$(q)$** (`Framework.Good`) says: for
every window containing $q$, the partner is fusible and
$$h(q)=h(\text{partner})+1 .$$

Good is proved for every fusible $q$ by well-founded induction
(`TallestResidual.good_of_tallest_residual`). Write IH$(P)$ for Good below $P$.

* **Membership from IH** (`Framework.membership`). If the partner were not fusible, take
  the largest fusible point below it. It is at least the fusible lower end of the
  partner range. Fusing it with $c$ gives an earlier point of the window. IH there halves
  the gap above that point, which puts $q$ strictly inside a gap: a contradiction. Fusing
  back gives $h(Tq)+1\le h(q)$. Only the reverse inequality needs work: no split
  $q=a\sim b$ may have a child taller than $Tq$.
* **Below 3** (`Band.below3_inv`). The bound holds outright for fusible numbers below 3.
  Its proof encodes points as binary words relative to a run and compares the
  transcripts of two walks down the levels (`Theorem6`, `LevelTwo`, `Transcript`, `WDL`,
  `Star`, `StarFinal`, `UpperBands`, `Rows`, `Final`).
* **Successors $q=s(p)\ge3$** (`EveryBand.good_succ`). The base is positive, and under
  IH$(q)$ we have $Tq=s(Tp)$ and Good$(q)$.
* **Limits $P\ge3$** (`TallestResidual.good_limit_of_tallest`). It suffices to control the
  splits of the first successor $s(P)$ (`EveryBand.good_of_upper`). At an integer base,
  $s(P)$ has a split with one child below $v+2m(v)$ (`IntBaseProof.intBase_holds`). Such a
  *non-HIGH* split rolls back to a split of $P$ that is priced directly
  (`EveryBand.upper_of_nonHigh`, `NonHigh`). Otherwise take a tallest split of $s(P)$
  with both children at least $v+2m(v)$ (*HIGH*). Lowering a child of height $h(P)$ to
  its predecessor gives a split $P=F\sim g$ with $h(F)+1=h(P)$ (`EveryBand.normalizeN`,
  `LowRows`). What remains is the inequality $h(F)\le h(r)$ for $r=TP$.

## 4. The residual inequality

The remaining inequality is stated as `DyadicPrice.PrecisionResidual`. Several cases are
paid immediately:

* a *price certificate*: a grid checkpoint, a record above, ordered cells, a word
  checkpoint, or a fusible reflected mate $2r-1-F$ or $2s(r)-1-F$
  (`TallestResidual.PriceCertificate`, `FusibleResidual`, `WordPrice`, `GridPrice`);
* $F\in G_{h(g)-1}$, or $F<r<F+b_k$ for some $k$ with $F\in G_k$.
  In a successor tie the latter test also applies after swapping the operands.
  A tie can survive both tests (`DyadicPrice.tallest_of_precision`).

The basic pricing tool is *prefix height credit*. Under IH$(P)$,
`DyadicPrice.right_grid_bits` gives $h(y)\ge h(x)+\operatorname{popcount}(a)$ for $x\ge1$ on
$G_k$ and fusible $y=x+a/2^{k+j}<P$, with integers $j\ge0$ and $0\le a<2^j$.

`ResidualEquivalence.successor_member_iff_price` shows that the residual at such a split is
exactly the conjecture's membership claim at $s(P)$. The reduction loses nothing, and the
proof must not assume that claim. `ResidualEquivalence.precision_iff_catalog` gives the
equivalence of the whole residual with `PartnerMembership`.

## 5. A minimal failure and its normal form

Suppose the residual fails at some $(C,P,v,F,g,n)$ with $h(r)<t=h(F)$
(`MinimalFailure.Failed`). Fix $C,P,v,n$ and choose the failing pair with the least
$H=h(g)$ (`MinimalFailure.Minimal`). Then $r$ and $t$ are fixed. Put $m=m(v)$,
$M=h(v)+1+n$, $d=b_M$, $u=b_H$, $c=v+2m-d$, and let $f=r-(v+1-d)$ be the offset of $r$
in its window. Then $F+g=c+r=2P-1$.

* **Rollback** (`PredecessorRollback`). Replace $g$ by its predecessor $g-u$ and $P$ by
  $Q=P-u/2$. IH at $Q$ prices $F$ against a point near $r$. Prefix credit then pays every
  case except three *width* rows: a carry row, an edge row and a bottom row
  (`Integration.Surv`, `Integration.Missing`, `Integration.selectWidth_proved`).
  Coarser mates are handled by `CoarseMate`. Write $D$ for the selected width depth
  and $\theta=f-u\lfloor f/u\rfloor$.
* **Infinite roofs** (`RoofMoves`, `Counts`, `UpperPrice`, `Left`).
  The roof of $g$ at depth $D$ has infinite left rank (`Integration.initial`).
  The successor tie is impossible (`Integration.no_tie`). In the remaining case
  $F$ is a limit and $H<t$. The transition estimate rules out both roofs becoming
  finite. At the last infinite roof of $g$, of depth $l\ge D$, put
  $X=b_l\lfloor g/b_l\rfloor$, $U=X+b_l$ and $V=2P-1-X-\theta$.
  Then $g=X+u$, $F=V-u+\theta$, $U$ is *exact omega* (it has every finite rank but is not
  a left limit of such points), $V$ has infinite rank and $U,V<P$ (`Floor`,
  `HalfRollbackProof`). The next roof $X+b_{l+1}$ lacks infinite rank.
* **Gap and stages** (`GapProof`, `Big`, `Individual`, `JointWalk`, `Gain`, `Gain2`,
  `StageTransfer`, `CompetingCreditProof`). There is no fusible point in
  $(r-1,r-1+u]$. Rounding $F$ and $g$ up to multiples of $\max(b_D,d)$ gives
  at least one point of stage $\ge3/2$ (*Big*). If $l+12\le5M$, both $V$ and $r-\theta$
  have stage $\ge3/2$.

This gives `Integration.Normal` by `Integration.normalize`, applied in
`LeafExitHead.no_minimalH`. The cases are $\theta=0$ (§7) and $0<\theta<u$
with $r$ of infinite (§8) or finite (§9) left rank.

## 6. Ranks, stages, cells and walks

These notions are used in §§7–9.

* **Ranks.** Rank $\ge0$ means fusible. Rank $\ge i+1$ means fusible and a left limit of
  points of rank $\ge i$. *Infinite rank* means every finite rank, and *exact omega* means
  infinite rank without left accumulation of such points (modules `InfiniteLeftRank`,
  `ExactOmegaHeight`). Rounding up to a dyadic grid preserves infinite rank
  (`InfiniteRankRounding`). If $x$ has infinite rank and $k=\nu(x)$, then $x+b_{k+1}$ has
  infinite rank, as does $x-b_k$ when $x>2$ (`UnconditionalOmegaNeighbors`).
* **Stages.** The ordered derivatives are indexed by fusible bases $a\ge1$. The stage of
  an infinite-rank point is the largest base whose derivative contains it
  (`OrderedOmegaDerivative`). Stage $1$ is exact omega. At a legal fusion, stage $a$ on
  one child and rank $\ge k$ on the other give stage $\ge s^{(k)}(a)$ at the parent
  (`StageTransfer`).
* **Cells and visits.** For $z\ge1$ and $i\ge0$ the *pure cell* is
  $\mathcal C(z,i)=s(z)+1-b_K$, with precision $K=h(z)+1+i$ (`CellLemma`, `COrbit`). Iterate
  $T$ from a fusible point below $P$. Each step at or above $1$ costs exactly one unit of
  height (IH). In a strict window, ranks and stages transfer through $T$ and the least
  grid drops by one (`StrictCharts`, `StrictChartRanks`, `StrictChartGeometry`). The
  height of a starting point is therefore at least the number of steps its walk takes
  before reaching a cell, plus the price of that cell.
* **Synchronization.** Two walks that meet a common base keep their precision lead.
  Counting the limit bases departed before a cut gives the height gain
  (`CellSync`, `StoppedSync`, `CellErasure`, `GradeClock`). The *distance lemma*
  (`Distance`) bounds the distance from an infinite-rank point $z\in[2,P)$ to the next
  infinite-rank point above it under IH$(P)$, in terms of the walk.

## 7. Zero tail: $\theta=0$

Here $F=V-u$ and $g=X+u$, and the two arms sum to $c+r$. The proof locates the exit cell on
the walk with one step prepended before $r$. A rank bound alone would allow the walk to skip
the required base.

* **Column walk** (`CWStart`, `ColumnWalkCore`, `ColumnWalk2`, `CWSingle`, `CWDouble`,
  `CWCarryTop`, `ReferenceBit`, `S3Core`, `S3Project`, `S3Link`, `S3Transport`). Track the
  roofs of both arms column by column, from the width depth $D$ to $l$. At each column
  the positive residues of the two arms add to one tick, because $c+r$ is aligned there.
* **Head walk** (the `Leaves…` and `Leaf…` modules, ending in `Leaves21`; `BottomTransport`,
  `Translate`). Consider projections $Y(z,c)=(c+N(z,c))/2$ of the two roofs onto a
  common stage, where $N(z,c)$ is the first point of stage at least $z$ above $c$. Two
  orders of removing the runs (first the run of one arm, then the other, or the reverse)
  give two decreasing lists of fusible projections with nondecreasing lag. Both lists end
  at the same point $Y\le v$. The proof carries the actual cell index and time between
  intermediate limits, not only removal counts. This is needed because a rise from above
  the head enters through an edge that may sit on a coarser grid. The entry window has
  four possible columns (bottom, edge with or without carry), each with its own list of
  possible tops. The walk gives either a visit from $r$ to the exit cell at time $d_0\ge0$
  or a head certificate at $Y=v$ with a one-step trace from that cell to $r$
  ($d_0=-1$, $K\ge l+1$). Write $p$ for the strict lag of $V$ to its first cell of index $i$ over $\alpha$.
  In the exit witness, $\alpha$ is the $j_A$-th successor of the limit $a$.
  Let $s$ be the first iteration at which $T^s(a)<2$ and set
  $m_A=\max(0,l+1-p-\mathbf{1}_{i\ne0})$. For exit cell index $k$ over $Y$,
  put $K=h(Y)+1+k$. The witness supplies nonnegative integer losses
  $\delta_A,\delta_B$. Both cases satisfy
  $$K\ge m_A+1-\delta_A,\qquad K-s\ge\sigma-1+j_A-\delta_B,\qquad d_0+K\ge l-1,$$
  where $\sigma=H-l\ge6$ and $\delta_A+\delta_B\le1$
  (`IntegrationFinal.walk_of_leaves`, `LeafExitHead.WalkH`).
  The carry below the head is `Leaves21.carryBelow`.
* **Exit at $l$** (`LeafExitHead.zero_tailH`, `LeafReverse`, `HigherVisitProof`). If $V$ is
  exact omega, set $Y_0=V-b_l$. The legal split of $P$ into $s(Y_0)$ and $U-m(Y_0)$ gives
  $t\le l+3\sigma-1$ (`LeafReverse`). The head certificate is impossible.
  The visit over $3/2$ gives $h(r)\ge d_0+5K+4>l+3\sigma-1\ge t$.
  For higher-stage $V$, `LeafExitHead.higherVisitH_proved` and
  `StoppedSync.replacement_row` give $h(F)\le h(r)$ directly.

## 8. Positive tail, and $r$ of infinite rank

**Common reduction** (`PositiveCommon`, `PositiveImports`). Let $N=\nu(\theta)>H$ and
$\epsilon=b_N$. For each proper binary truncation $\xi<\theta$, the pair
$F_\xi=V-u+\xi$, $g$ is a legal split of $P_\xi=P-(\theta-\xi)/2$ in the same window. So
IH gives $h(F_\xi)\le h(R+\xi)$ with $R=r-\theta$, and $R$ has infinite rank. Comparing
the last truncation with $r$ yields $h(F-\epsilon)$ and $h(r-\epsilon)$ in terms of the
exact rank of the endpoints.

**$r$ of infinite rank** (`LMiddle`, `LMiddleArith`, `LeafHighWalk`, `LeafHighPrice`,
`LeafHighCross`, `LeafMiddleWalk`, `LeafLowCross`, `LeafEntryCross`). A last-tick
subtraction costs at least two, so $h(r)-h(r-\epsilon)\ge2$. This pays a finite $F$. For
an infinite $F$, the stage of $F$ transfers through the fusion to $r$, so the stage $b$ of
$r$ is at least the stage $a$ of $F$. The cases $a<3/2$, $3/2\le a<7/4$ and $a\ge7/4$
each lead to a counting inequality between the two walks that cannot hold.

## 9. Positive tail, and $r$ of finite rank

If $r$ has finite rank, so does $F$: otherwise the fusion and strict transfer at $P$ would
make $r$ infinite. The common reduction then forces a loss of exactly one level,
$h(F-\epsilon)=h(r-\epsilon)=t-2$ and $h(r)=t-1$, and fixes the exact finite rank of $r$.

* **Stage transfer and the last run** (`StageTransfer`, `LeafLegalSplits`,
  `LeafStageColumns`, `LeafStageCount`, `LeafStageVisits`, `InfiniteRankRounding`,
  `ExceptionalRoofCharacterization`). Put $A=F+\epsilon$. It is exact omega, lies in
  $(V-u,V]$, and $r+\epsilon$ has finite rank. The case $A=V$ is excluded as follows. The §7 walk, applied to a local tuple with the same
  IH, gives a visit to $3/2$ from the rounded reference $R$ (when $A=V$, the
  head-certificate alternative is impossible by `LeafExitHead.bind_visitH`). By the distance lemma the next
  infinite point above $R$ lies within $u$, and rounding up makes $r+\epsilon$ infinite.
  That contradicts the finite rank of $r+\epsilon$. For $A<V$ the
  neighbour lemmas give the starting inequality for the next two steps.
* **Early meeting and pull-back** (`Meeting`, `PullBack`, `CutPull`, `Walk6`,
  `LeafCutCells`, `LeafEarlyEdge`, `LeafLowerEdge`, `LeafCaseCutCore`). For $A<V$ the
  walks of the two arms meet early. The meeting is pulled back to the grid $G_H$, which
  leaves two visits, A and B.
* **Common visit bound and comparison** (`BoundVisit`, `ColumnCompare`, `ComparisonEnds`,
  `Shifts`, `LeafShiftedWalk`, `LeafVisitAStage`, `LeafExactB`). Both visits satisfy one
  lower bound on precision. In `twiceW` (`LeafSplitWindow`), the first comparison
  (`compare_columnW`) at column $l$ gives $\nu(R)=l$. Let $Z$ be the stage of $V$ and
  $j$ the number of steps from the first pure cell of the walk from $R$ to the visited
  cell over $Z$. Rigidity identifies the base of that first cell as $s^{(j)}(Z)$.
  Put $E=\nu(U)$ and $e=\nu(V)$.
  * If $e=E$, `Shifts.equalLiftN_proved` uses the legal split of $P-\theta/2$ into $V+b_E-b_l$
    and $U-b_E$. The first arm retains stage at least $Z$ and the second has infinite
    rank. Stage transfer thus puts $R$ in the ordered derivative at $s^{(j+1)}(Z)$.
    But the strict walk to the first cell gives $R$ exact stage $s^{(j)}(Z)$
    (`lag_stage`), excluding that next derivative.
  * If $e\ne E$, put $J=\max(E,e)$. Then `Shifts.shift_proved` gives $J<l$ and
    $\nu(R+b_l)=J$. Subtracting one tick $b_J$ from this odd multiple of $b_J$
    puts $Y=R+b_l-b_J$ on a coarser grid. Since $U+V=c+Y+b_J$, the walk
    supplied by `Shifts.newTrace_proved` allows a second comparison at column $J$ on the same
    row. It forces $\nu(Y)=J$, contradicting $\nu(Y)<J$.

Each branch contradicts $h(r)<t$. So `Integration.no_minimal_final` (module `IntegrationFinal`) shows that no
minimal failure exists, `MinimalFailure.partner_of_no_minimal` gives `PartnerMembership`,
and `Main.conj_7_1` restates it as the catalog theorem.

## 10. Provenance

The statement and the facts in §2 are from ENX. ENX §7 states Conjecture 7.1 and reports
computational evidence for it. It first appeared, in shifted notation, as the Main
Conjecture of Xu's 2012 survey (arXiv:1202.5614). The steps from §3 on are not taken from
ENX: the induction with exact heights, the residual and its certificates, the
minimal-failure normal form, the rank and stage calculus with cells and walks, the head
walk, and the three tail branches. AI agent sessions under human direction developed and
formalized them (see `formalization.yaml`). Two independent Lean projects, listed in
`formalization.yaml`, reported proofs of the conjecture on 2026-12-12 and 2026-12-13,
shortly before this proof was complete (2026-12-14). We found them only after this proof
was complete, and neither was used.
