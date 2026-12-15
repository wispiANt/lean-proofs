module

public import Fusible.FiniteRankExceptions
public import Fusible.CellRankWeights
public import Fusible.LevelTwo

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_le bit_lt bit_succ)
noncomputable section

/-- A strict canonical image over a base at least one. This is the forward
relation that transports a finite-rank exceptional height. -/
structure StrictRankEdge (r q : ℚ) where
  base : ℚ
  idx : ℕ
  occupied : IsFusible base
  one : 1≤base
  lower : Theorem6.edge base idx<q
  upper : q<Theorem6.edge base (idx+1)
  reference : ref q base idx=r

def StrictRankEdge.scale {r q : ℚ} (e : StrictRankEdge r q) : ℕ :=
  hmax e.base+1+e.idx

def StrictRankEdge.deficit {r q : ℚ} (e : StrictRankEdge r q) : ℚ :=
  e.base+1-r

theorem StrictRankEdge.deficit_bounds {r q : ℚ} (e : StrictRankEdge r q) :
    0<e.deficit ∧ e.deficit<bit e.scale ∧ S e.base+1-q=(bit e.scale+e.deficit)/2 := by
  have out := interior_deficit_geometry e.lower e.upper
  simp only [StrictRankEdge.scale,StrictRankEdge.deficit,e.reference] at out ⊢
  exact out

private theorem StrictRankEdge.output_above_base {r q : ℚ} (e : StrictRankEdge r q) :
    e.base+1<q := by
  have h : bit e.scale≤gapOf e.base := bit_le (by dsimp [StrictRankEdge.scale]; omega)
  obtain ⟨_,lo,eq⟩ := e.deficit_bounds
  change e.base+gapOf e.base+1-q=(bit e.scale+e.deficit)/2 at eq
  linarith

/-- Successive strict images have nondecreasing input deficits and
nondecreasing shell widths. If the width stays fixed then the next base
is exactly the successor of the current base and the shell index drops. -/
theorem StrictRankEdge.step {r q s : ℚ} (e : StrictRankEdge r q) (f : StrictRankEdge q s) :
    e.deficit<f.deficit ∧ f.scale≤e.scale ∧
    (f.scale=e.scale → f.base=S e.base ∧ f.idx+1=e.idx) := by
  obtain ⟨_,elo,ee⟩ := e.deficit_bounds
  obtain ⟨fp,flo,_⟩ := f.deficit_bounds
  have qlt : q<f.base+1 := by dsimp [StrictRankEdge.deficit] at fp; linarith
  have lt : e.base<f.base := by linarith [e.output_above_base]
  have next : S e.base≤f.base := by
    by_contra! bad
    exact (succ_eq e.occupied).2 _ f.occupied ⟨lt,bad⟩
  have nextDef : (bit e.scale+e.deficit)/2≤f.deficit := by
    change (bit e.scale+e.deficit)/2≤f.base+1-q
    linarith only [ee,next]
  have escale : f.scale≤e.scale := by
    by_contra! bad
    have le : bit f.scale≤bit (e.scale+1) := bit_le (by omega)
    rw [bit_succ] at le
    linarith [e.deficit_bounds.1]
  refine ⟨by linarith,escale,?_⟩
  intro eq
  have base_eq : f.base=S e.base := by
    by_contra! no
    have sn : S e.base<f.base := lt_of_le_of_ne next (Ne.symm no)
    have own : hmax (S e.base)=hmax e.base+1 := hmax_succ e.occupied
    have gs : EnxLimit.Grid (S e.base) e.scale := gridF (succ_eq e.occupied).1 (by
      change hmax (S e.base)≤e.scale
      rw [own]; dsimp [StrictRankEdge.scale]; omega)
    have gf : EnxLimit.Grid f.base e.scale := gridF f.occupied (by
      rw [← eq]; dsimp [StrictRankEdge.scale]; omega)
    have width := gStep gs gf sn
    change S e.base+bit e.scale≤f.base at width
    rw [eq] at flo
    have dp := e.deficit_bounds.1
    have bs := bit_pos e.scale
    dsimp only [StrictRankEdge.deficit] at flo
    linarith
  refine ⟨base_eq,?_⟩
  dsimp only [StrictRankEdge.scale] at eq
  have hs : hmax (S e.base)=hmax e.base+1 := hmax_succ e.occupied
  rw [base_eq,hs] at eq
  omega

/-- An exact denominator acquires one digit at each strict canonical image,
independently of the height comparison. -/
theorem StrictRankEdge.exact_grid_step {r q : ℚ} {k : ℕ} (e : StrictRankEdge r q)
    (gr : EnxLimit.Grid r k) (nr : ¬EnxLimit.Grid r (k-1)) :
    EnxLimit.Grid q (k+1) ∧ ¬EnxLimit.Grid q k := by
  have vb : EnxLimit.Grid (e.base+1) e.scale :=
    gAdd (gridF e.occupied (by dsimp [StrictRankEdge.scale]; omega)) (gOne _)
  obtain ⟨pos,small,_⟩ := e.deficit_bounds
  have cap : e.scale<k := by
    by_contra! le
    have step := gStep (gUp gr le) vb (by dsimp [StrictRankEdge.deficit] at pos; linarith)
    change r+bit e.scale≤e.base+1 at step
    change e.base+1-r<bit e.scale at small
    linarith
  let c := sj e.base (e.idx+1)
  have gc : EnxLimit.Grid c (k-1) := gridF (sj_fus e.occupied _).1 (by
    rw [(sj_fus e.occupied _).2]
    dsimp [StrictRankEdge.scale] at cap
    omega)
  have val := (Theorem6.window_fusion e.lower.le e.upper).2
  change (c+ref q e.base e.idx+1)/2=q at val
  rw [e.reference] at val
  refine ⟨val ▸ gFuse (gUp gc (by omega)) gr,?_⟩
  intro gq
  have dbl : EnxLimit.Grid (2*q) (k-1) := by
    obtain ⟨j,eq⟩ := gq
    have dd : (2:ℚ)^k=2^(k-1)*2 := by rw [← pow_succ,show k-1+1=k by omega]
    exact ⟨j,by rw [eq,dd]; ring⟩
  have rr := gSub (gSub dbl (gOne (k-1))) gc
  apply nr
  convert rr using 1
  linarith


/-- A numeric potential for a strict exceptional path. The bound on the
starting scale also bounds every subsequent scale. -/
def StrictRankEdge.budget {r q : ℚ} (B : ℕ) (e : StrictRankEdge r q) : ℕ :=
  B*e.scale+e.idx

theorem StrictRankEdge.budget_decreases {r q s : ℚ} {B : ℕ} (e : StrictRankEdge r q)
    (f : StrictRankEdge q s) (cap : e.scale≤B) :
    f.scale≤B ∧ f.budget B<e.budget B := by
  obtain ⟨_,sc,finish⟩ := e.step f
  refine ⟨sc.trans cap,?_⟩
  unfold StrictRankEdge.budget
  rcases sc.eq_or_lt with eq|lt
  · rw [eq]
    have h := (finish eq).2
    omega
  · have fi : f.idx<B := by
      have p := sc.trans cap
      dsimp only [StrictRankEdge.scale] at p
      omega
    calc
      B*f.scale+f.idx < B*f.scale+B := Nat.add_lt_add_left fi _
      _ = B*(f.scale+1) := by rw [Nat.mul_succ]
      _ ≤ B*e.scale := Nat.mul_le_mul_left _ lt
      _ ≤ B*e.scale+e.idx := Nat.le_add_right _ _

/-- Finite continuation after a specified strict edge. -/
inductive StrictRankTail : {r q : ℚ} → StrictRankEdge r q → ℕ → ℚ → Prop where
  | stop {r q : ℚ} (e : StrictRankEdge r q) : StrictRankTail e 0 q
  | next {r q s t : ℚ} {n : ℕ} (e : StrictRankEdge r q) (f : StrictRankEdge q s) :
      StrictRankTail f n t → StrictRankTail e (n+1) t

theorem StrictRankTail.snoc {r q t s : ℚ} {n : ℕ} {e : StrictRankEdge r q}
    (path : StrictRankTail e n t) (f : StrictRankEdge t s) : StrictRankTail e (n+1) s := by
  induction path with
  | stop e => exact .next e f (.stop f)
  | next e g _ rec => exact .next e g (rec f)

/-- Explicit exponent cutoff for rank-p exceptions transported from their
one-bit seed. -/
def rankExceptionGridBound (p : ℕ) : ℕ :=
  (p-1)+(p-2)*(p-2)+(p-2)

theorem rankExceptionGridBound_mono {p q : ℕ} (le : p≤q) :
    rankExceptionGridBound p≤rankExceptionGridBound q := by
  have a := Nat.sub_le_sub_right le 1
  have b := Nat.sub_le_sub_right le 2
  exact Nat.add_le_add (Nat.add_le_add a (Nat.mul_le_mul b b)) b

theorem StrictRankTail.length_le_budget {r q t : ℚ} {n B : ℕ} {e : StrictRankEdge r q}
    (path : StrictRankTail e n t) (cap : e.scale≤B) : n≤e.budget B := by
  induction path with
  | stop => omega
  | @next r q s t n e f _ rec =>
    obtain ⟨c,l⟩ := e.budget_decreases f cap
    have h := rec c
    omega

/-- Starting at the one-bit seed for rank p, the number of strict forward
steps has a quadratic bound in p, independent of the numerical height of
any candidate output. -/
theorem StrictRankTail.exception_seed_length {p n : ℕ} {q t : ℚ}
    {e : StrictRankEdge (2-bit (p-1)) q} (path : StrictRankTail e n t) :
    n+1≤(p-2)*(p-2)+(p-2) := by
  obtain ⟨_,ed,_⟩ := e.deficit_bounds
  have lo : bit (p-1)≤e.deficit := by dsimp [StrictRankEdge.deficit]; linarith [e.one]
  have sc : e.scale<p-1 := by
    by_contra! no
    exact (not_lt_of_ge ((bit_le no).trans lo)) ed
  let B := p-2
  have eB : e.scale≤B := by dsimp [B]; omega
  have h := path.length_le_budget eB
  have ei : e.idx<B := by dsimp only [StrictRankEdge.scale] at eB; omega
  unfold StrictRankEdge.budget at h
  change n+1≤B*B+B
  have mul := Nat.mul_le_mul_left B eB
  omega

/-- The strict exceptional-path length controls the reduced denominator,
not merely the height of its base sequence. -/
theorem StrictRankTail.exact_grid_of_seed {r q t : ℚ} {n k : ℕ} {e : StrictRankEdge r q}
    (path : StrictRankTail e n t) (gr : EnxLimit.Grid r k) (nr : ¬EnxLimit.Grid r (k-1)) :
    EnxLimit.Grid t (k+n+1) ∧ ¬ EnxLimit.Grid t (k+n) := by
  induction path generalizing k with
  | stop edge => simpa using edge.exact_grid_step gr nr
  | @next r q s t n e f _ rec =>
    obtain ⟨g,nog⟩ := e.exact_grid_step gr nr
    have result := rec (k := k+1) g (by simpa using nog)
    simpa only [show k+1+n=k+(n+1) by omega] using result

theorem StrictRankTail.exception_seed_grid_bound {p n : ℕ} {q t : ℚ}
    {e : StrictRankEdge (2-bit (p-1)) q} (path : StrictRankTail e n t) (p2 : 2≤p) :
    EnxLimit.Grid t (rankExceptionGridBound p) := by
  have eg : EnxLimit.Grid ((2:ℚ)-bit (p-1)) (p-1) := by
    have two : EnxLimit.Grid (2:ℚ) (p-1) := by simpa only [one_add_one_eq_two] using gAdd (gOne (p-1)) (gOne (p-1))
    exact gSub two (gPow _ _ le_rfl)
  have neg : ¬ EnxLimit.Grid ((2:ℚ)-bit (p-1)) (p-1-1) := by
    intro g
    have two : EnxLimit.Grid (2:ℚ) (p-1-1) := by simpa only [one_add_one_eq_two] using gAdd (gOne (p-1-1)) (gOne (p-1-1))
    have diff := gSub two g
    have cast_eq : (2:ℚ)-((2:ℚ)-bit (p-1))=bit (p-1-1+1) := by
      rw [show p-1-1+1=p-1 by omega]
      ring
    change EnxLimit.Grid ((2:ℚ)-((2:ℚ)-bit (p-1))) (p-1-1) at diff
    rw [cast_eq] at diff
    exact not_grid_half _ diff
  have g := (path.exact_grid_of_seed eg neg).1
  have len := path.exception_seed_length
  exact gUp g (by unfold rankExceptionGridBound; omega)

/-- Without a midpoint height profile, the binary-weight law can fail on
an occupied grid cell above two. The surplus at 2 on the four-bit grid is
five, but the seven-bit deficit here is occupied. -/
theorem surplus_five_cell_law_fails :
    IsFusible (2:ℚ) ∧ hmax (2:ℚ)=4+5 ∧ EnxLimit.Grid (2:ℚ) 4 ∧
      ¬ CellWordLaw ((2:ℚ)+bit 4) 4 6 := by
  refine ⟨Band.two_limit'.1,by norm_num [Theorem6.LemmaT.hmax_two],⟨32,by norm_num⟩,?_⟩
  intro law
  let w : Theorem6.Word := [7,8,9,10,11,12,13]
  let u : Theorem6.Word := [2,3,4]++w
  have valid : Theorem6.Valid u := by
    norm_num [u,w,Theorem6.Valid,Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have f := (Theorem6.level_two_half u valid (by norm_num [u,w,Theorem6.value,bit])).1.mpr
    (by norm_num [u,w,Theorem6.leafPass,Theorem6.halfLeaf,Theorem6.finiteLeaf,Theorem6.survivor,Theorem6.startBit])
  have e : (5/2:ℚ)-Theorem6.value u=(2:ℚ)+bit 4-Theorem6.value w := by norm_num [u,w,Theorem6.value,bit]
  rw [e] at f
  have h := (law w (by simp [w]) (by norm_num [w,Theorem6.Ordered,List.pairwise_cons])
    (by simp [w])).mp f
  simp [w] at h

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictRankEdge.step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictRankTail.exception_seed_length

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictRankEdge.exact_grid_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StrictRankTail.exception_seed_grid_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.surplus_five_cell_law_fails
