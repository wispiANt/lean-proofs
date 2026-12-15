module

public import Fusible.ExactOmegaHeight
public import Fusible.InfiniteRankGridRoof
public import Fusible.InfiniteRankRounding
public import Fusible.OmegaWindowReduction
public import Fusible.FineRankReflection
public import Fusible.ExceptionalRoofCharacterization

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

private theorem exact_grid_successor_pred {b : ℚ} {k : ℕ} (fb : IsFusible b)
    (sb : IsSucc b) (gb : EnxLimit.Grid b (k+1)) (nb : ¬EnxLimit.Grid b k) :
    IsFusible (b-bit (k+1)) := by
  obtain ⟨p,fp,eq⟩ := sb
  have hb : hmax b=k+1 := by
    apply le_antisymm
    · by_contra! big
      exact RunLow32.not_succ_of_grid (show hmax b=(hmax b-1)+1 by omega)
        (gUp gb (by omega)) ⟨p,fp,eq⟩
    · by_contra! small
      exact nb (gridF fb (by omega))
  have hS : hmax b=hmax p+1 := by rw [eq]; exact hmax_succ fp
  have gap : gapOf p=bit (k+1) := by unfold gapOf bit; rw [←hS,hb]
  have pred : b-bit (k+1)=p := by change b=p+gapOf p at eq; linarith
  exact pred.symm ▸ fp

private theorem strict_reference_grid_from_parent {v z : ℚ} {n d : ℕ}
    (fv : IsFusible v) (lo : Theorem6.edge v n<z) (hi : z<Theorem6.edge v (n+1))
    (gz : EnxLimit.Grid z (d+1)) : EnxLimit.Grid (ref z v n) d := by
  let M := hmax v+1+n
  have edgeGrid (j : ℕ) (hj : j≤n+1) : EnxLimit.Grid (Theorem6.edge v j) (M+1) := by
    rw [Theorem6.edge_eq]
    unfold Theorem6.Z
    rw [two_gapOf]
    exact gSub (gSub (gAdd (gAdd (gridF fv (by dsimp [M]; omega))
      (gPow _ _ (by dsimp [M]; omega))) (gOne _))
      (gPow _ _ (by dsimp [M]; omega))) (gPow _ _ (by dsimp [M]; omega))
  have width : Theorem6.edge v (n+1)=Theorem6.edge v n+bit (M+1) := by
    rw [Theorem6.edge_eq,Theorem6.edge_eq,show hmax v+1+(n+1)=M+1 by dsimp [M]; omega]
    change Theorem6.Z v+1-gapOf v-bit (M+1)=Theorem6.Z v+1-gapOf v-bit M+bit (M+1)
    rw [bit_succ M]
    ring
  have cap : M≤d := by
    by_contra! bad
    have step := gStep (edgeGrid n (by omega)) (gUp gz (show d+1≤M+1 by omega)) lo
    change Theorem6.edge v n+bit (M+1)≤z at step
    rw [←width] at step
    exact (not_lt_of_ge step) hi
  let c := sj v (n+1)
  have gc : EnxLimit.Grid c d := gridF (sj_fus fv (n+1)).1 (by
    rw [(sj_fus fv (n+1)).2]; dsimp [M] at cap; omega)
  have win : (c+ref z v n+1)/2=z := (Theorem6.window_fusion lo.le hi).2
  convert gSub (gSub (reflection_double_grid gz) (gOne d)) gc using 1
  linarith

/-- A successor mate with a finer denominator than the sum can be lowered
to its predecessor. The marked fusion remains legal and its reference
becomes an odd fine-grid point immediately before the original reference. -/
theorem strict_omega_fine_successor_predecessor {v z a b : ℚ} {n d k : ℕ}
    (fv : IsFusible v) (lo : Theorem6.edge v n<z) (hi : z<Theorem6.edge v (n+1))
    (gz : EnxLimit.Grid z (d+1)) (gr : EnxLimit.Grid (ref z v n) d) (fine : d≤k)
    (s : Split z a b) (omegaA : InfiniteLeftRank a) (succB : IsSucc b)
    (gb : EnxLimit.Grid b (k+1)) (nb : ¬EnxLimit.Grid b k) :
    let y := z-bit (k+2)
    Theorem6.edge v n<y ∧ y<Theorem6.edge v (n+1) ∧ InfiniteLeftRank y ∧
      EnxLimit.Grid (ref y v n) (k+1) ∧ ¬EnxLimit.Grid (ref y v n) k ∧
      ref y v n+bit (k+1)=ref z v n := by
  let y := z-bit (k+2)
  obtain ⟨yl,yh,ey⟩ := strict_left_tick fv lo hi gz gr (show d+1<k+2 by omega)
  have ef : ref y v n=ref z v n-bit (k+1) := by simpa only [show k+2-1=k+1 by omega] using ey
  have sum : EnxLimit.Grid (a+b) d := by
    convert gSub (reflection_double_grid gz) (gOne d) using 1
    linarith [s.value]
  have sd := gUp sum fine
  have diff : EnxLimit.Grid (a-b) k := by
    convert gSub sd (reflection_double_grid gb) using 1
    ring
  have bound := gStep diff (gOne k) (abs_lt.mp s.valid).2
  change a-b+bit k≤1 at bound
  have bs : bit k=2*bit (k+1) := by rw [bit_succ]; ring
  have legal : |a-(b-bit (k+1))|<1 := by
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp s.valid).1,bit_pos (k+1)]
  have eq : (a+(b-bit (k+1))+1)/2=y := by
    dsimp only [y]
    rw [show bit (k+2)=bit (k+1)/2 by exact bit_succ (k+1)]
    linarith [s.value]
  have ry : InfiniteLeftRank y := omegaA.fuse ⟨s.left,
    exact_grid_successor_pred s.right succB gb nb,legal,eq⟩
  have gg : EnxLimit.Grid (ref y v n) (k+1) := by
    rw [ef]
    exact gSub (gUp gr (by omega)) (gPow _ _ le_rfl)
  have ng : ¬EnxLimit.Grid (ref y v n) k := by
    intro bad
    have gap : EnxLimit.Grid (bit (k+1)) k := by
      convert gSub (gUp gr fine) bad using 1
      rw [ef]; ring
    exact not_grid_half k gap
  exact ⟨yl,yh,ry,gg,ng,by rw [ef]; ring⟩

/-- In the finer successor-mate case, transport at only the shifted
fusion and an exact grid-neighbor step suffice to transport the roof. -/
theorem strict_omega_fine_successor_transfer {v z a b : ℚ} {n d k : ℕ}
    (fv : IsFusible v) (lo : Theorem6.edge v n<z) (hi : z<Theorem6.edge v (n+1))
    (gz : EnxLimit.Grid z (d+1)) (gr : EnxLimit.Grid (ref z v n) d) (fine : d≤k)
    (s : Split z a b) (omegaA : InfiniteLeftRank a) (succB : IsSucc b)
    (gb : EnxLimit.Grid b (k+1)) (nb : ¬EnxLimit.Grid b k)
    (earlier : ∀ y<z, Theorem6.edge v n<y → InfiniteLeftRank y → InfiniteLeftRank (ref y v n))
    (round : ∀ y : ℚ, EnxLimit.Grid y (k+1) → ¬EnxLimit.Grid y k → InfiniteLeftRank y →
      y+bit (k+1)=ref z v n → InfiniteLeftRank (ref z v n)) :
    InfiniteLeftRank (ref z v n) := by
  obtain ⟨yl,_,ry,gy,ngy,adj⟩ := strict_omega_fine_successor_predecessor
    fv lo hi gz gr fine s omegaA succB gb nb
  have ylt : z-bit (k+2)<z := sub_lt_self _ (bit_pos _)
  exact round _ gy ngy (earlier _ ylt yl ry) adj

/-- At a least strict transport failure, the marked successor split
cannot place its mate on a finer grid than the operand sum. -/
theorem strict_omega_fine_successor_of_earlier_transfer {v z a b : ℚ} {n d k : ℕ}
    (earlier : EarlierStrictOmegaTransfer z)
    (fv : IsFusible v) (lo : Theorem6.edge v n<z) (hi : z<Theorem6.edge v (n+1))
    (gz : EnxLimit.Grid z (d+1)) (gr : EnxLimit.Grid (ref z v n) d) (fine : d≤k)
    (s : Split z a b) (omegaA : InfiniteLeftRank a) (succB : IsSucc b)
    (gb : EnxLimit.Grid b (k+1)) (nb : ¬EnxLimit.Grid b k) :
    InfiniteLeftRank (ref z v n) := by
  apply strict_omega_fine_successor_transfer fv lo hi gz gr fine s omegaA succB gb nb
  · intro y yl low rank
    exact earlier fv low (yl.trans hi) yl rank
  · intro y _ _ rank adj
    exact infinite_rank_round_up_unconditional rank gr
      (by rw [←adj]; linarith [bit_pos (k+1)])
      (by rw [←adj]; linarith [Theorem6.bit_lt (show d<k+1 by omega)])

/-- The induction-based version of fine successor-mate transfer needs
Good only through the earlier shifted fusion. -/
theorem strict_omega_fine_successor_transfer_under_IH {P v z a b : ℚ} {n d k : ℕ}
    (ih : IH P) (fv : IsFusible v) (lo : Theorem6.edge v n<z) (hi : z<Theorem6.edge v (n+1))
    (gz : EnxLimit.Grid z (d+1)) (gr : EnxLimit.Grid (ref z v n) d) (fine : d≤k)
    (s : Split z a b) (omegaA : InfiniteLeftRank a) (succB : IsSucc b)
    (gb : EnxLimit.Grid b (k+1)) (nb : ¬EnxLimit.Grid b k)
    (pred : z-bit (k+2)≤P) : InfiniteLeftRank (ref z v n) := by
  obtain ⟨yl,yh,ry,_,_,adj⟩ := strict_omega_fine_successor_predecessor
    fv lo hi gz gr fine s omegaA succB gb nb
  exact infinite_rank_round_up_unconditional (fun j => rank_push_reference fv ih j yl yh pred (ry j)) gr
    (by rw [←adj]; linarith [bit_pos (k+1)])
    (by rw [←adj]; linarith [Theorem6.bit_lt (show d<k+1 by omega)])

/-- A finite comparison roof excludes every fine successor-mate Ω split
of the other roof, with no smaller-Good hypotheses between the roofs. -/
theorem finite_reference_roof_excludes_fine_successor {q v a b : ℚ} {n m k : ℕ}
    (ih : IH q) (fv : IsFusible v) (lo : Theorem6.edge v n<q) (hi : q<Theorem6.edge v (n+1))
    (_qg : EnxLimit.Grid q (m+1)) (_qng : ¬EnxLimit.Grid q m) (rg : EnxLimit.Grid (ref q v n) m)
    (openRoof : q+bit (m+1)<Theorem6.edge v (n+1))
    (no : ¬InfiniteLeftRank (ref q v n+bit m)) (small : k+1≤m)
    (s : Split (q+bit (m+1)) a b) (omegaA : InfiniteLeftRank a) (succB : IsSucc b)
    (bg : EnxLimit.Grid b (k+1)) (nb : ¬EnxLimit.Grid b k) :
    ¬EnxLimit.Grid (q+bit (m+1)) (k+1) := by
  intro gz
  let z := q+bit (m+1)
  have zl : Theorem6.edge v n<z := lo.trans (by dsimp only [z]; linarith [bit_pos (m+1)])
  have zd : EnxLimit.Grid (ref z v n) k := strict_reference_grid_from_parent fv zl openRoof gz
  have rEq := (strict_reference_roof fv lo hi rg).2.1
  have YQ : z-bit (k+2)≤q := by
    dsimp only [z]
    linarith [Theorem6.bit_le (show k+2≤m+1 by omega)]
  have hit := strict_omega_fine_successor_transfer_under_IH ih fv zl openRoof gz zd le_rfl
    s omegaA succB bg nb YQ
  rw [rEq] at hit
  exact no hit

/-- In the corridor from a strict comparison point to its exact right roof,
every operand of every strict fusion is below the comparison point. The
translate obstruction also stays absent throughout the corridor. -/
theorem strict_roof_corridor_operands {q v y : ℚ} {n m : ℕ} (fv : IsFusible v)
    (lo : Theorem6.edge v n<q) (hi : q<Theorem6.edge v (n+1))
    (rg : EnxLimit.Grid (ref q v n) m)
    (openRoof : q+bit (m+1)<Theorem6.edge v (n+1))
    (qy : q≤y) (yt : y≤q+bit (m+1)) :
    (∀ {a b : ℚ}, Split y a b → a<q ∧ b<q) ∧ ¬IsFusible (y-1) := by
  let M := hmax v+1+n
  have geom := interior_deficit_geometry lo hi
  change 0<v+1-ref q v n ∧ v+1-ref q v n<bit M ∧ _ at geom
  have coarse : EnxLimit.Grid (v+1) M := gAdd (gridF fv (by dsimp [M]; omega)) (gOne _)
  have fine : M<m := by
    by_contra! bad
    have step := gStep (gUp rg bad) coarse (by linarith [geom.1] : ref q v n<v+1)
    change ref q v n+bit M≤v+1 at step
    linarith [geom.2.1]
  have small : bit (m+1)≤bit (M+1) := Theorem6.bit_le (by omega)
  have edgeTop : Theorem6.edge v (n+1)=S v+1-bit (M+1) := by
    rw [Theorem6.edge_eq,show hmax v+1+(n+1)=M+1 by dsimp [M]; omega]
    unfold Theorem6.Z
    change v+2*gapOf v+1-gapOf v-bit (M+1)=v+gapOf v+1-bit (M+1)
    ring
  have edgeLow : v+1≤Theorem6.edge v n := by
    have gap : bit M≤gapOf v := Theorem6.bit_le (by dsimp [M]; omega)
    rw [Theorem6.edge_eq]
    unfold Theorem6.Z
    change v+1≤v+2*gapOf v+1-gapOf v-bit M
    linarith
  have corridor : q-1+2*bit (m+1)<S v := by
    rw [edgeTop] at openRoof
    linarith
  have pieces {a b : ℚ} (s : Split y a b) : a<q := by
    by_contra! big
    have ord := abs_lt.mp s.valid
    have above : v<b := by linarith [s.value]
    have below : b<S v := by linarith [s.value]
    exact (succ_eq fv).2 _ s.right ⟨above,below⟩
  refine ⟨fun s => ⟨pieces s,pieces s.swap⟩,?_⟩
  intro fy
  have upper : y-1<S v := by linarith [bit_pos (m+1)]
  exact (succ_eq fv).2 _ fy ⟨by linarith,upper⟩

/-- If the right roof has infinite rank while its reference roof has
finite rank, the first infinite-rank point in the corridor has a
coarse marked split. Every marked split uses earlier operands, and
none of its successor mates can have the parent's grid precision. -/
theorem finite_reference_roof_first_omega_coarse {q v : ℚ} {n m : ℕ} (ih : IH q)
    (fv : IsFusible v) (lo : Theorem6.edge v n<q) (hi : q<Theorem6.edge v (n+1))
    (rg : EnxLimit.Grid (ref q v n) m)
    (openRoof : q+bit (m+1)<Theorem6.edge v (n+1))
    (omegaRoof : InfiniteLeftRank (q+bit (m+1)))
    (no : ¬InfiniteLeftRank (ref q v n+bit m)) :
    ∃ x, q<x ∧ x≤q+bit (m+1) ∧ ExactOmega x ∧ ¬InfiniteLeftRank (ref x v n) ∧
      (∃ a b, Split x a b ∧ InfiniteLeftRank a) ∧
      ∀ {a b}, Split x a b → InfiniteLeftRank a → a<q ∧ b<q ∧ IsSucc b ∧
        ∀ k, EnxLimit.Grid b (k+1) → ¬EnxLimit.Grid b k → ¬EnxLimit.Grid x (k+1) := by
  classical
  let z := q+bit (m+1)
  have first : ∃ x, q<x ∧ x≤z ∧ InfiniteLeftRank x ∧
      ∀ y, q<y → y<x → ¬InfiniteLeftRank y := by
    suffices earlier : ∀ x : {s : ℚ // IsFusible s}, q<x.val → x.val≤z → InfiniteLeftRank x.val →
        ∃ y, q<y ∧ y≤z ∧ InfiniteLeftRank y ∧ ∀ t, q<t → t<y → ¬InfiniteLeftRank t from
      earlier ⟨z,omegaRoof 0⟩ (by dsimp only [z]; linarith [bit_pos (m+1)]) le_rfl omegaRoof
    intro x
    induction x using wellFounded_lt.induction with
    | h x rec =>
      intro qx xz ox
      by_cases found : ∃ y, q<y ∧ y<x.val ∧ InfiniteLeftRank y
      · obtain ⟨y,lo,hi,rank⟩ := found
        exact rec ⟨y,rank 0⟩ hi lo (hi.le.trans xz) rank
      · exact ⟨x.val,qx,xz,ox,fun y qy yx oy => found ⟨y,qy,yx,oy⟩⟩
  obtain ⟨x,qx,xz,ox,earliest⟩ := first
  have xlo := lo.trans qx
  have xhi := xz.trans_lt openRoof
  have corridor := strict_roof_corridor_operands fv lo hi rg openRoof qx.le xz
  have exactX : ExactOmega x := ⟨ox,fun acc => by
    obtain ⟨y,qy,yx,oy⟩ := acc.2 q qx
    exact earliest y qy yx oy⟩
  have x0 : 0<x := by linarith [infinite_left_rank_ge_two ox]
  have oneSplit := infinite_left_rank_attained_in_split x0 corridor.2 ox
  have rNo : ¬InfiniteLeftRank (ref x v n) := by
    intro rank
    have aff : ref x v n=ref q v n+2*(x-q) := by unfold ref partner; ring
    have rG : EnxLimit.Grid (ref q v n+bit m) m := gAdd rg (gPow _ _ le_rfl)
    have bs : bit (m+1)=bit m/2 := bit_succ m
    dsimp only [z] at xz
    apply no
    exact infinite_rank_round_up_unconditional rank rG
      (by rw [aff]; linarith) (by rw [aff]; linarith)
  refine ⟨x,qx,xz,exactX,rNo,oneSplit,?_⟩
  intro a b s rankA
  obtain ⟨ap,bp⟩ := corridor.1 s
  have mate := (exactX.split_child_and_successor s rankA).2
  refine ⟨ap,bp,mate,?_⟩
  intro k gb nb gx
  have rgx := strict_reference_grid_from_parent fv xlo xhi gx
  obtain ⟨_,_,ry,_,_,_⟩ := strict_omega_fine_successor_predecessor fv xlo xhi gx rgx le_rfl
    s rankA mate gb nb
  have before : x-bit (k+2)≤q := by
    by_contra! above
    exact earliest (x-bit (k+2)) above (sub_lt_self _ (bit_pos _)) ry
  exact rNo (strict_omega_fine_successor_transfer_under_IH ih fv xlo xhi gx rgx le_rfl
    s rankA mate gb nb before)

/-- Any one-bit deficit sufficiently close to a successor translate is
a predecessor-window edge, hence has infinite left rank. -/
theorem omega_single_bit_before_successor_translate {p : ℚ} {d : ℕ}
    (fp : IsFusible p) (p1 : 1≤p) (fine : hmax p+1≤d) :
    InfiniteLeftRank (S p+1-bit d) := by
  let j := d-(hmax p+1)
  have eq : S p+1-bit d=Theorem6.edge p j := by
    rw [Theorem6.edge_eq,show hmax p+1+j=d by dsimp [j]; omega]
    unfold Theorem6.Z
    change p+gapOf p+1-bit d=p+2*gapOf p+1-gapOf p-bit d
    ring
  have e2 : 2≤S p+1-bit d := by
    have small : bit d≤gapOf p := Theorem6.bit_le fine
    change 2≤p+gapOf p+1-bit d
    linarith
  intro i
  by_contra! no
  exact finite_rank_not_bottom e2 no ⟨p,j,fp,eq⟩

/-- If the marked operand is strictly coarser than a second-successor
mate, ordinary grid arithmetic resolves all parent strips. In strip
zero the reference halves a one-bit deficit; in strip one it is the
marked operand itself. Later strips admit no such coarse marked arm. -/
theorem strict_omega_second_successor_with_coarser_mark {v z a : ℚ} {n : ℕ}
    (fv : IsFusible v) (lo : Theorem6.edge v n<z) (hi : z<Theorem6.edge v (n+1))
    (s : Split z a (S (S v))) (omegaA : InfiniteLeftRank a)
    (coarse : EnxLimit.Grid a (hmax v+1)) :
    InfiniteLeftRank (ref z v n) := by
  let r := ref z v n
  let g := gapOf v
  let M := hmax v+1+n
  let D := v+1-r
  obtain ⟨Dp,Ds,geom⟩ := interior_deficit_geometry lo hi
  change 0<D at Dp
  change D<bit M at Ds
  change v+g+1-z=(bit M+D)/2 at geom
  have half := SE1.gap_half (hmax_succ fv)
  change gapOf (S v)=g/2 at half
  have val := s.value
  change (a+(v+g+gapOf (S v))+1)/2=z at val
  have A : a=v+1+g/2-bit M-D := by linarith
  have va : EnxLimit.Grid (v+1) (hmax v+1) := gAdd (gridF fv (by omega)) (gOne _)
  by_cases zero : n=0
  · have eM : bit M=g := by dsimp only [M,g]; rw [zero,Nat.add_zero]; rfl
    rw [eM] at A Ds
    have aa : a=v+1-g := by
      have ga : EnxLimit.Grid (v+1-g) (hmax v+1) := gSub va (gPow _ _ le_rfl)
      rcases lt_trichotomy a (v+1-g) with al|e|ah
      · have step := gStep coarse ga al
        change a+g≤v+1-g at step
        linarith
      · exact e
      · have step := gStep ga coarse ah
        change v+1-g+g≤a at step
        linarith [gapOf_pos v]
    have zval : (a+v+1)/2=r := by dsimp only [D] at A; linarith
    have legal : |a-v|<1 := by
      rw [abs_lt,aa]
      have cap : g≤1/2 := (Theorem6.bit_le (show 1≤hmax v+1 by omega)).trans_eq (by norm_num [bit])
      constructor <;> linarith [gapOf_pos v]
    exact omegaA.fuse ⟨s.left,fv,legal,zval⟩
  by_cases one : n=1
  · have eM : bit M=g/2 := by dsimp only [M,g]; rw [one,bit_succ]; rfl
    have eq : a=r := by rw [eM] at A; dsimp only [D] at A; linarith
    change InfiniteLeftRank r
    exact eq ▸ omegaA
  · have cap : bit M≤g/4 := by
      have w : bit M≤bit (hmax v+1+2) := Theorem6.bit_le (by dsimp [M]; omega)
      have e : bit (hmax v+1+2)=g/4 := by
        rw [show hmax v+1+2=(hmax v+1+1)+1 by omega,bit_succ,bit_succ]
        change g/2/2=g/4
        ring
      rwa [e] at w
    have big : v+1<a := by linarith
    have step := gStep va coarse big
    change v+1+g≤a at step
    linarith [bit_pos M,gapOf_pos v]

/-- A later run mate can be exchanged with the chart arm when the target
deficit lies between one and two of that mate's grid steps. Over a
successor base both shifted points have the same earlier reference. -/
theorem strict_omega_later_run_mate_over_successor_base {p z a : ℚ} {n j : ℕ}
    (fp : IsFusible p) (p1 : 1≤p) (late : n+2≤j)
    (lo : Theorem6.edge (S p) n<z) (hi : z<Theorem6.edge (S p) (n+1))
    (s : Split z a (sj (S p) j)) (omegaA : InfiniteLeftRank a)
    (lower : bit (hmax (S p)+j)≤S p+1-ref z (S p) n)
    (upper : S p+1-ref z (S p) n<2*bit (hmax (S p)+j))
    (earlier : Theorem6.edge p n<a → a<Theorem6.edge p (n+1) → InfiniteLeftRank a →
      InfiniteLeftRank (ref a p n)) :
    InfiniteLeftRank (ref z (S p) n) := by
  let v := S p
  let r := ref z v n
  let g := gapOf v
  let w := bit (hmax v+1+n)
  let β := bit (hmax v+j)
  let D := v+1-r
  have hv : hmax v=hmax p+1 := hmax_succ fp
  obtain ⟨Dp,Ds,geom⟩ := interior_deficit_geometry lo hi
  change 0<D at Dp
  change D<w at Ds
  change v+g+1-z=(w+D)/2 at geom
  change β≤D at lower
  change D<2*β at upper
  have mate : sj v j=v+2*g-β := by rw [Theorem6.sj_bit]
  have value := s.value
  change (a+sj v j+1)/2=z at value
  rw [mate] at value
  have A : a=v+1+β-w-D := by linarith
  have rEq : r=v+1-D := by dsimp only [D]; ring
  have edges (i : ℕ) : Theorem6.edge p i=v+1-bit (hmax v+i) := by
    rw [Theorem6.edge_eq,hv]
    unfold Theorem6.Z
    change p+2*gapOf p+1-gapOf p-bit (hmax p+1+i)=p+gapOf p+1-bit (hmax p+1+i)
    ring
  rcases lower.eq_or_lt with boundary|inside
  · change InfiniteLeftRank r
    rw [rEq,←boundary]
    exact omega_single_bit_before_successor_translate fp p1 (by rw [hv]; omega)
  have epn : Theorem6.edge p n=v+1-2*w := by
    rw [edges]
    dsimp only [w]
    rw [show hmax v+1+n=(hmax v+n)+1 by omega,bit_succ]
    ring
  have epn1 : Theorem6.edge p (n+1)=v+1-w := by
    rw [edges]
    change v+1-bit (hmax v+(n+1))=v+1-bit (hmax v+1+n)
    rw [show hmax v+(n+1)=hmax v+1+n by omega]
  have epj : Theorem6.edge p (j-1)=v+1-2*β := by
    rw [edges]
    dsimp only [β]
    rw [show hmax v+j=(hmax v+(j-1))+1 by omega,bit_succ]
    ring
  have epj1 : Theorem6.edge p ((j-1)+1)=v+1-β := by
    rw [show j-1+1=j by omega,edges]
  have bp : 0<β := bit_pos _
  have al : Theorem6.edge p n<a := by rw [epn,A]; linarith
  have ah : a<Theorem6.edge p (n+1) := by rw [epn1,A]; linarith
  have rl : Theorem6.edge p (j-1)<r := by rw [epj,rEq]; linarith
  have rh : r<Theorem6.edge p ((j-1)+1) := by rw [epj1,rEq]; linarith
  have agree : ref a p n=ref r p (j-1) := by
    have aVal := Theorem6.partner_eq p a n
    have rVal := Theorem6.partner_eq p r (j-1)
    change ref a p n=2*a-1-(p+2*gapOf p-bit (hmax p+1+n)) at aVal
    change ref r p (j-1)=2*r-1-(p+2*gapOf p-bit (hmax p+1+(j-1))) at rVal
    rw [←hv] at aVal rVal
    have b₂ : bit (hmax v+(j-1))=2*β := by
      dsimp only [β]
      rw [show hmax v+j=(hmax v+(j-1))+1 by omega,bit_succ]
      ring
    have w₂ : bit (hmax v+n)=2*w := by
      dsimp only [w]
      rw [show hmax v+1+n=(hmax v+n)+1 by omega,bit_succ]
      ring
    rw [aVal,rVal,b₂,w₂,A,rEq]
    ring
  have aRef := earlier al ah omegaA
  exact fun i => rank_pull_reference fp i rl rh (agree ▸ (aRef i))
/-- In the lower half of the reference strip, a second-successor mate
over a successor base can be exchanged using two adjacent predecessor
strips. Their references coincide. At the common boundary the target
is a window edge and already has infinite left rank. -/
theorem strict_omega_second_successor_over_successor_base {p z a : ℚ}
    (fp : IsFusible p) (p1 : 1≤p)
    (lo : Theorem6.edge (S p) 0<z) (hi : z<Theorem6.edge (S p) 1)
    (s : Split z a (S (S (S p)))) (omegaA : InfiniteLeftRank a)
    (lower : gapOf (S p)/2≤S p+1-ref z (S p) 0)
    (earlier : Theorem6.edge p 0<a → a<Theorem6.edge p 1 → InfiniteLeftRank a →
      InfiniteLeftRank (ref a p 0)) :
    InfiniteLeftRank (ref z (S p) 0) := by
  let v := S p
  have fv : IsFusible v := (succ_eq fp).1
  have b1 : sj v (0+1)=S v := by
    rw [RunWords.sj_succ fv 0,RunWords.sj_zero]
  have b2 : sj v (1+1)=S (S v) := by
    rw [RunWords.sj_succ fv 1,b1]
  have tick : bit (hmax v+2)=gapOf v/2 := by
    change bit (hmax v+2)=bit (hmax v+1)/2
    exact bit_succ (hmax v+1)
  have Dcap := (interior_deficit_geometry lo hi).2.1
  refine strict_omega_later_run_mate_over_successor_base (j := 2) fp p1 le_rfl lo hi
      (b2.symm ▸ s) omegaA (by rwa [tick]) ?_ earlier
  change v+1-ref z v 0<2*bit (hmax v+2)
  rw [tick]
  change v+1-ref z v 0<gapOf v at Dcap
  linarith


/-- Fusing repeatedly with v divides a deficit from v+1 by two
at each step and preserves infinite left rank. -/
theorem InfiniteLeftRank.halve_translate_deficit {v a : ℚ} (omegaA : InfiniteLeftRank a)
    (fv : IsFusible v) (lo : v<a) (hi : a<v+1) (t : ℕ) :
    InfiniteLeftRank (v+1-(v+1-a)/2^t) := by
  let D := v+1-a
  have pos : 0<D := by dsimp only [D]; linarith
  have cap : D<1 := by dsimp only [D]; linarith
  induction t with
  | zero =>
    convert omegaA using 1
    norm_num [D]
  | succ k rec =>
    let x := v+1-D/2^k
    have dp : (0:ℚ)<2^k := by positivity
    have low : 0<D/2^k := div_pos pos dp
    have up : D/2^k<1 :=
      (div_le_self pos.le (one_le_pow₀ (by norm_num : (1:ℚ)≤2))).trans_lt cap
    have legal : |x-v|<1 := by rw [abs_lt]; dsimp only [x]; constructor <;> linarith
    have eq : (x+v+1)/2=v+1-D/2^(k+1) := by
      dsimp only [x]
      rw [pow_succ,←div_div]
      ring
    exact rec.fuse ⟨rec 0,fv,legal,eq⟩

/-- A later run mate transfers rank without any earlier hypothesis when
its target and marked deficits differ by a power-of-two factor. -/
theorem strict_omega_later_run_mate_dyadic_deficit {v z a : ℚ} {n j t : ℕ}
    (fv : IsFusible v) (late : n+2≤j)
    (lo : Theorem6.edge v n<z) (hi : z<Theorem6.edge v (n+1))
    (s : Split z a (sj v j)) (omegaA : InfiniteLeftRank a)
    (ratio : bit (hmax v+1+n)-bit (hmax v+j) =
      (2^t-1)*(v+1-ref z v n)) :
    InfiniteLeftRank (ref z v n) := by
  let r := ref z v n
  let w := bit (hmax v+1+n)
  let β := bit (hmax v+j)
  let D := v+1-r
  let g := gapOf v
  obtain ⟨Dp,Ds,geom⟩ := interior_deficit_geometry lo hi
  change 0<D at Dp
  change D<w at Ds
  change v+g+1-z=(w+D)/2 at geom
  change w-β=(2^t-1)*D at ratio
  have mate : sj v j=v+2*g-β := by rw [Theorem6.sj_bit]
  have value := s.value
  change (a+sj v j+1)/2=z at value
  rw [mate] at value
  have A : a=v+1+β-w-D := by linarith
  have cap : w≤1/2 := (Theorem6.bit_le (by omega : 1≤hmax v+1+n)).trans_eq (by norm_num [bit])
  have small : β<w := Theorem6.bit_lt (by omega)
  have bp : 0<β := bit_pos _
  have a1 : v<a := by linarith
  have a2 : a<v+1 := by linarith
  have tar : v+1-(v+1-a)/2^t=r := by
    have eq : v+1-a=2^t*D := by linarith
    have ne : (2:ℚ)^t≠0 := by positivity
    rw [eq,mul_div_cancel_left₀ _ ne]
    dsimp only [D]; ring
  change InfiniteLeftRank r
  exact tar ▸ omegaA.halve_translate_deficit fv a1 a2 t

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_fine_successor_predecessor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_fine_successor_transfer
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_fine_successor_transfer_under_IH
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_fine_successor_of_earlier_transfer
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_reference_roof_excludes_fine_successor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_roof_corridor_operands
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_reference_roof_first_omega_coarse
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_second_successor_over_successor_base
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.omega_single_bit_before_successor_translate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_second_successor_with_coarser_mark
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_later_run_mate_over_successor_base
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_omega_later_run_mate_dyadic_deficit
