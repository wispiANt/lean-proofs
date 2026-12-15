module

public import Fusible.UnconditionalOmegaNeighbors

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

private theorem exact_omega_no_translate {x : ℚ} (ex : ExactOmega x) (x2 : 2<x) :
    ¬IsFusible (x-1) := by
  intro f
  have ac := translate_accumulates f (by linarith : 1<x-1)
  exact ex.2 (by simpa only [sub_add_cancel] using ac)

private theorem exact_omega_not_grid_three {x : ℚ} (ex : ExactOmega x) (x2 : 2<x) :
    ¬EnxLimit.Grid x 3 := fun g => exact_omega_no_translate ex x2
      (half_step_coarse_saturation 2 (gSub g (gOne 3)) (by norm_num; linarith))

private theorem previous_odd_grid {x : ℚ} {k : ℕ} (g : LeastGrid x (k+1)) :
    EnxLimit.Grid (x-bit (k+1)) k := by
  have up := (reflection_grid_parity_right g.1).resolve_left (g.2 k (by omega))
  convert gSub up (gPow k k le_rfl) using 1
  rw [bit_succ]
  ring

private theorem grid_successor_height {x : ℚ} {k : ℕ} (fx : IsFusible x) (sx : IsSucc x)
    (g : LeastGrid x (k+1)) : hmax x=k+1 := by
  apply le_antisymm
  · by_contra! big
    exact RunLow32.not_succ_of_grid (show hmax x=(hmax x-1)+1 by omega)
      (gUp g.1 (by omega)) sx
  · by_contra! small
    exact g.2 _ small (gridF fx le_rfl)

private theorem successor_previous_height {x : ℚ} {k : ℕ} (fx : IsFusible x) (sx : IsSucc x)
    (g : LeastGrid x (k+1)) :
    IsFusible (x-bit (k+1)) ∧ hmax (x-bit (k+1))=k := by
  have h := grid_successor_height fx sx g
  obtain ⟨p,fp,eq⟩ := sx
  have hp : hmax x=hmax p+1 := by rw [eq]; exact hmax_succ fp
  have bitEq : gapOf p=bit (k+1) := by unfold gapOf bit; rw [←hp,h]
  change x=p+gapOf p at eq
  rw [eq,bitEq,add_sub_cancel_right]
  exact ⟨fp,by omega⟩

private theorem margin_left {a b : ℚ} {k : ℕ} (ga : EnxLimit.Grid a k) (gb : EnxLimit.Grid b k)
    (leg : |a-b|<1) : -1+bit k≤a-b := by
  have gn : EnxLimit.Grid (-1:ℚ) k := by
    convert gSub (show EnxLimit.Grid (0:ℚ) k from ⟨0,by simp⟩) (gOne k) using 1
    norm_num
  exact gStep gn (gSub ga gb) (abs_lt.mp leg).1

private theorem split_at_previous_tick {z a b : ℚ} {k : ℕ} (s : Split z a b)
    (ga : EnxLimit.Grid a k) (gb : EnxLimit.Grid b k) (f : IsFusible (a-bit k))
    (no : ¬IsFusible (z-bit (k+1)-1)) : Split (z-bit (k+1)) (a-bit k) b := by
  have eq : (a-bit k+b+1)/2=z-bit (k+1) := by linarith [s.value,bit_succ k]
  rcases (margin_left ga gb s.valid).eq_or_lt with edge|interior
  · exact (no (by convert f using 1; linarith)).elim
  · exact ⟨f,s.right,by
      rw [abs_lt]
      constructor <;> linarith [(abs_lt.mp s.valid).2,bit_pos k],eq⟩

private theorem previous_isolated_arm {a : ℚ} {k : ℕ} (ea : ExactOmega a) (g : LeastGrid a k)
    (eq : a-bit k=2) : k=4 := by
  have a2 : 2<a := by linarith [bit_pos k]
  have ar : a=33/16 := by
    apply le_antisymm
    · by_contra! large
      exact exact_omega_open_left_cell_empty ea g (by rw [eq]; norm_num) large
        infinite_rank_split_may_miss_height.1
    · by_contra! small
      exact infinite_left_rank_gap_two a2 small ea.1
  have be : bit k=bit 4 := by
    rw [ar] at eq
    rw [show bit 4=1/16 by norm_num [bit]]
    linarith
  rcases lt_trichotomy k 4 with lt|he|gt
  · exact ((Theorem6.bit_lt lt).ne be.symm).elim
  · exact he
  · exact ((Theorem6.bit_lt gt).ne be).elim

private theorem grid_split_run_shift {x c b : ℚ} {k : ℕ} (ex : ExactOmega x) (x2 : 2<x)
    (s : Split x c b) (rc : InfiniteLeftRank c) (bh : hmax b=k+1)
    (sum : EnxLimit.Grid (c+b) k) (cg : EnxLimit.Grid c (k+1))
    (odd : ¬EnxLimit.Grid c k) : False := by
  have c2 : 2<c := lt_of_le_of_ne (infinite_left_rank_ge_two rc) (fun e =>
    odd (by rw [←e]; simpa only [one_add_one_eq_two] using gAdd (gOne k) (gOne k)))
  have lC : LeastGrid c (k+1) := ⟨cg,fun j hj gj => odd (gUp gj (by omega))⟩
  have pred := infinite_rank_previous_tick rc lC c2
  have lim := SE1.runlim_ns s.right
  rw [two_gap,bh] at lim
  change Limit (b+bit (k+1)) at lim
  have diff : EnxLimit.Grid (c-b) k := by
    convert gSub (reflection_double_grid cg) sum using 1
    ring
  have neg : EnxLimit.Grid (-1:ℚ) k := by
    convert gSub (show EnxLimit.Grid (0:ℚ) k from ⟨0,by simp⟩) (gOne k) using 1
    norm_num
  have m := gStep neg diff (abs_lt.mp s.valid).1
  change -1+bit k≤c-b at m
  have half := bit_succ k
  rcases m.eq_or_lt with boundary|inside
  · have eq : x-1=c-bit (k+1) := by linarith [s.value]
    exact exact_omega_no_translate ex x2 (eq.symm ▸ pred 0)
  · have leg : |(c-bit (k+1))-(b+bit (k+1))|<1 := by
      rw [abs_lt]
      constructor <;> linarith [(abs_lt.mp s.valid).2,bit_pos (k+1)]
    have eq : ((c-bit (k+1))+(b+bit (k+1))+1)/2=x := by linarith [s.value]
    exact ex.2 (infinite_left_accumulation_of_split
      (show Split x (b+bit (k+1)) (c-bit (k+1)) from
        ⟨lim.1,pred 0,by rwa [abs_sub_comm],by linarith⟩) lim pred)

/-- If an isolated omega point and its full least-grid predecessor are both
isolated omega points above two, their least exponents differ by one. -/
theorem exact_omega_previous_tick_least_grid {z : ℚ} {d : ℕ}
    (ez : ExactOmega z) (gz : LeastGrid z d) (ex : ExactOmega (z-bit d))
    (x2 : 2<z-bit d) : LeastGrid (z-bit d) (d-1) := by
  revert z
  induction d using Nat.strong_induction_on with
  | h d rec =>
    intro z ez gz ex x2
    have z2 : 2<z := by linarith [bit_pos d]
    have d4 : 4≤d := by
      by_contra! small
      exact exact_omega_not_grid_three ez z2 (gUp gz.1 (by omega))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    let x := z-bit (k+1)
    change LeastGrid x k
    have gx : EnxLimit.Grid x k := previous_odd_grid gz
    refine ⟨gx,?_⟩
    intro j jlt gj
    have kg : EnxLimit.Grid x (k-1) := gUp gj (by omega)
    obtain ⟨l,kl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    subst k
    change EnxLimit.Grid x l at kg
    obtain ⟨m,lm⟩ := Nat.exists_eq_succ_of_ne_zero (show l≠0 by omega)
    subst l
    have sum : EnxLimit.Grid (2*x-1) m := gSub (reflection_double_grid kg) (gOne m)
    have nx := exact_omega_no_translate ex x2
    have nz := exact_omega_no_translate ez z2
    obtain ⟨A,B,s,rA,gA,gB⟩ := infinite_rank_previous_grid_split ez.1 gz.1
      (gz.2 _ (by omega)) nz
    obtain ⟨eA,sB⟩ := ez.split_child_and_successor s rA
    have noSimultaneous (gA' : EnxLimit.Grid A (m+1)) (gB' : EnxLimit.Grid B (m+1)) : False := by
      have twice : EnxLimit.Grid (2*z) (m+1) := by
        convert gAdd (gAdd gA' gB') (gOne (m+1)) using 1
        linarith [s.value]
      obtain ⟨i,v⟩ := twice
      apply gz.2 (m+2) (by omega)
      refine ⟨i,?_⟩
      calc z = (2*z)/2 := by ring
        _ = (i:ℚ)/2^(m+2) := by rw [v,show m+2=m+1+1 by omega,pow_succ]; ring
    by_cases aCoarse : EnxLimit.Grid A (m+1)
    · have bGrid : LeastGrid B (m+1+1) := ⟨gB,fun t ht gt => noSimultaneous aCoarse (gUp gt (by omega))⟩
      obtain ⟨fD,hD⟩ := successor_previous_height s.right sB bGrid
      let D := B-bit (m+1+1)
      have s' : Split x A D := (split_at_previous_tick s.swap gB gA fD nx).swap
      have sxB := (ex.split_child_and_successor s' rA).2
      have gD : EnxLimit.Grid D (m+1) := previous_odd_grid bGrid
      have notD : ¬EnxLimit.Grid D m := fun g => RunLow32.not_succ_of_grid hD g sxB
      have notA : ¬EnxLimit.Grid A m := by
        intro g
        apply notD
        convert gSub sum g using 1
        linarith [s'.value]
      have sum' : EnxLimit.Grid (A+D) m := by convert sum using 1; linarith [s'.value]
      exact grid_split_run_shift ex x2 s' rA hD sum' aCoarse notA
    · have aGrid : LeastGrid A (m+1+1) := ⟨gA,fun t ht gt => aCoarse (gUp gt (by omega))⟩
      have a2 : 2<A := lt_of_le_of_ne (infinite_left_rank_ge_two rA) (fun e =>
        aCoarse (by rw [←e]; simpa only [one_add_one_eq_two] using gAdd (gOne (m+1)) (gOne (m+1))))
      let C := A-bit (m+1+1)
      have rC := infinite_rank_previous_tick rA aGrid a2
      have s' : Split x C B := split_at_previous_tick s gA gB (rC 0) nx
      obtain ⟨ec,sxB⟩ := ex.split_child_and_successor s' rC
      have c2 : 2<C := by
        apply lt_of_le_of_ne (infinite_left_rank_ge_two rC)
        intro e
        have idx := previous_isolated_arm eA aGrid e.symm
        exact exact_omega_not_grid_three ex x2 (gUp kg (by omega))
      have gC : LeastGrid C (m+1) := rec (m+1+1) (by omega) eA aGrid ec c2
      have gB' : EnxLimit.Grid B (m+1) := by
        convert gSub (gUp sum (Nat.le_succ _)) gC.1 using 1
        linarith [s'.value]
      have notB : ¬EnxLimit.Grid B m := by
        intro g
        apply gC.2 m (by omega)
        convert gSub sum g using 1
        linarith [s'.value]
      have hB := grid_successor_height s'.right sxB
        (show LeastGrid B (m+1) from ⟨gB',fun t ht gt => notB (gUp gt (by omega))⟩)
      have sum' : EnxLimit.Grid (C+B) m := by convert sum using 1; linarith [s'.value]
      exact grid_split_run_shift ex x2 s' rC hB sum' gC.1 (gC.2 _ (by omega))

private theorem omega_least_grid_exists {x : ℚ} (fx : IsFusible x) : ∃ d, LeastGrid x d := by
  classical
  have existsD : ∃ d, EnxLimit.Grid x d := ⟨hmax x,gridF fx le_rfl⟩
  exact ⟨Nat.find existsD,Nat.find_spec existsD,fun _ lt => Nat.find_min existsD lt⟩

/-- The next infinite-rank point after an isolated omega point above two is
its right half tick, on the grid one exponent finer than its least grid. -/
theorem exact_omega_right_half_tick {x : ℚ} {d : ℕ} (ex : ExactOmega x) (x2 : 2<x)
    (gx : LeastGrid x d) : InfiniteLeftRank (x+bit (d+1)) ∧
      ∀ y, x<y → y<x+bit (d+1) → ¬InfiniteLeftRank y := by
  refine ⟨infinite_rank_finer_neighbor ex.1 gx,?_⟩
  intro y xy yh ry
  let S : Set ℚ := {z | x<z ∧ InfiniteLeftRank z}
  have ne : S.Nonempty := ⟨y,xy,ry⟩
  have wf : S.IsWF := isWF_fusible.mono fun _ h => h.2 0
  let z := wf.min ne
  obtain ⟨xz,rz⟩ := wf.min_mem ne
  have before : ∀ t, x<t → t<z → ¬InfiniteLeftRank t := fun t xt tz rt =>
    wf.not_lt_min ne (show t∈S from ⟨xt,rt⟩) tz
  have ez : ExactOmega z := ⟨rz,fun ac => by
    obtain ⟨t,xt,tz,rt⟩ := ac.2 x xz
    exact before t xt tz rt⟩
  obtain ⟨k,gz⟩ := omega_least_grid_exists (rz 0)
  have left : z-bit k=x := by
    rcases lt_trichotomy (z-bit k) x with less|eq|more
    · exact (exact_omega_open_left_cell_empty ez gz less xz ex.1).elim
    · exact eq
    · exact (before _ more (sub_lt_self _ (bit_pos _))
        (infinite_rank_previous_tick rz gz (x2.trans xz))).elim
  have gprev := exact_omega_previous_tick_least_grid ez gz (left.symm ▸ ex) (left.symm ▸ x2)
  rw [left] at gprev
  have eq : k-1=d := by
    rcases lt_trichotomy (k-1) d with lt|eq|gt
    · exact (gx.2 _ lt gprev.1).elim
    · exact eq
    · exact (gprev.2 _ gt gx.1).elim
  have kp : 0<k := by
    by_contra! zero
    exact exact_omega_not_grid_three ez (x2.trans xz) (gUp gz.1 (by omega))
  have kD : k=d+1 := by omega
  have zy : z≤y := not_lt.mp (wf.not_lt_min ne (show y∈S from ⟨xy,ry⟩))
  rw [kD] at left
  linarith

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_previous_tick_least_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_right_half_tick
