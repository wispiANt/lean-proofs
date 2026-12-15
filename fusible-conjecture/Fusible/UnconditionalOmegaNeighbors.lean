module

public import Fusible.OmegaPrecisionSplit

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

private theorem ordinary_finer_right {x : ℚ} {d : ℕ} (fx : IsFusible x)
    (g : LeastGrid x d) : IsFusible (x+bit (d+1)) := by
  have h : d≤hmax x := by
    by_contra! small
    exact g.2 _ small (gridF fx le_rfl)
  have upper : gapOf x≤bit (d+1) := Theorem6.bit_le (by omega)
  have gp := gAdd (gUp g.1 (Nat.le_succ _)) (gPow (d+1) (d+1) le_rfl)
  apply Shape.rounded (succ_eq fx).1 gp (by linarith [fx.nonneg,bit_pos (d+1)])
  · change x+bit (d+1)-bit (d+1)<x+gapOf x
    linarith [gapOf_pos x]
  · change x+gapOf x<x+bit (d+1)+bit (d+1)
    linarith [bit_pos (d+1)]

private theorem ordinary_previous_tick {x : ℚ} {k : ℕ} (fx : IsFusible x) (pos : 0<x)
    (g : LeastGrid x (k+1)) : IsFusible (x-bit (k+1)) := by
  by_cases succ : IsSucc x
  · obtain ⟨p,fp,eq⟩ := succ
    have hx : hmax x=k+1 := by
      apply le_antisymm
      · by_contra! big
        exact RunLow32.not_succ_of_grid (show hmax x=(hmax x-1)+1 by omega)
          (gUp g.1 (by omega)) ⟨p,fp,eq⟩
      · by_contra! small
        exact g.2 _ small (gridF fx le_rfl)
    have hp : hmax x=hmax p+1 := by rw [eq]; exact hmax_succ fp
    have gap : gapOf p=bit (k+1) := by unfold gapOf bit; rw [←hp,hx]
    change x=p+gapOf p at eq
    rwa [eq,gap,add_sub_cancel_right]
  · exact limit_sub_grid fx pos succ g.1

private theorem omega_grid_two (k : ℕ) : EnxLimit.Grid (2:ℚ) k := by
  simpa only [one_add_one_eq_two] using gAdd (gOne k) (gOne k)

private theorem omega_legal_margin {x a b : ℚ} {k : ℕ} (s : Split x a b)
    (ga : EnxLimit.Grid a k) (gb : EnxLimit.Grid b k) :
    -1+bit k≤a-b ∧ a-b+bit k≤1 := by
  have neg : EnxLimit.Grid (-1:ℚ) k := ⟨-2^k,by
    push_cast
    rw [neg_div,div_self (by positivity)]⟩
  exact ⟨gStep neg (gSub ga gb) (abs_lt.mp s.valid).1,
    gStep (gSub ga gb) (gOne k) (abs_lt.mp s.valid).2⟩

private theorem omega_of_marked_split {x a b : ℚ} (s : Split x a b)
    (marked : InfiniteLeftRank a ∨ InfiniteLeftRank b) : InfiniteLeftRank x := by
  rcases marked with l|r
  · exact l.fuse s
  · exact r.fuse s.swap

private theorem omega_lower_split_tick {x a b : ℚ} {k : ℕ} (x2 : 2<x)
    (gx : EnxLimit.Grid x (k+1)) (s : Split x a b)
    (ga : EnxLimit.Grid a k) (gb : EnxLimit.Grid b k) (f : IsFusible (a-bit k))
    (marked : InfiniteLeftRank (a-bit k) ∨ InfiniteLeftRank b) :
    InfiniteLeftRank (x-bit (k+1)) := by
  have margin := omega_legal_margin s ga gb
  have step := gStep (omega_grid_two (k+1)) gx x2
  have half := bit_succ k
  have eq : ((a-bit k)+b+1)/2=x-bit (k+1) := by linarith [s.value]
  rcases margin.1.eq_or_lt with atEdge|inside
  · have e : x-bit (k+1)=(a-bit k)+1 := by linarith
    rw [e]
    exact add_one_every_left_rank f (by linarith)
  · have leg : |a-bit k-b|<1 := by rw [abs_lt]; constructor <;> linarith [margin.2,bit_pos k]
    exact omega_of_marked_split ⟨f,s.right,leg,eq⟩ marked

private theorem omega_raise_split_half_tick {x a b : ℚ} {k : ℕ} (s : Split x a b)
    (ga : EnxLimit.Grid a k) (gb : EnxLimit.Grid b k) (f : IsFusible (a+bit (k+1)))
    (marked : InfiniteLeftRank (a+bit (k+1)) ∨ InfiniteLeftRank b) :
    InfiniteLeftRank (x+bit (k+2)) := by
  have margin := omega_legal_margin s ga gb
  have less : bit (k+1)<bit k := Theorem6.bit_lt (Nat.lt_succ_self k)
  have leg : |a+bit (k+1)-b|<1 := by rw [abs_lt]; constructor <;> linarith [margin.1,margin.2,bit_pos (k+1)]
  have eq : ((a+bit (k+1))+b+1)/2=x+bit (k+2) := by linarith [s.value,bit_succ (k+1)]
  exact omega_of_marked_split ⟨f,s.right,leg,eq⟩ marked

private theorem omega_translate_neighbors {x : ℚ} {k : ℕ} (fx : IsFusible (x-1))
    (x2 : 2≤x) (gx : LeastGrid x (k+1)) :
    InfiniteLeftRank (x+bit (k+2)) ∧ (2<x → InfiniteLeftRank (x-bit (k+1))) := by
  have g : LeastGrid (x-1) (k+1) := ⟨gSub gx.1 (gOne _),fun j hj gj =>
    gx.2 j hj (by simpa only [sub_add_cancel] using gAdd gj (gOne j))⟩
  have fup := ordinary_finer_right fx g
  refine ⟨?_,?_⟩
  · rw [show x+bit (k+2)=(x-1+bit (k+2))+1 by ring]
    exact add_one_every_left_rank fup (by linarith [bit_pos (k+2)])
  · intro strict
    have step := gStep (omega_grid_two (k+1)) gx.1 strict
    have flo := ordinary_previous_tick fx (by linarith) g
    rw [show x-bit (k+1)=(x-1-bit (k+1))+1 by ring]
    exact add_one_every_left_rank flo (by linarith)

/-- An infinite-rank point reaches the half tick above on the next grid.
Above two, it also reaches the full tick below on its least grid. -/
theorem infinite_rank_grid_neighbors {x : ℚ} {d : ℕ} (rank : InfiniteLeftRank x)
    (grid : LeastGrid x d) :
    InfiniteLeftRank (x+bit (d+1)) ∧ (2<x → InfiniteLeftRank (x-bit d)) := by
  revert x
  induction d using Nat.strong_induction_on with
  | h d rec =>
    intro x rank grid
    have x2 := infinite_left_rank_ge_two rank
    cases d with
    | zero =>
      have gx1 : EnxLimit.Grid (x-1) 1 := gUp (gSub grid.1 (gOne 0)) (by decide)
      have up : IsFusible (x-1+bit (0+1)) :=
        half_step_coarse_saturation 0 (gAdd gx1 (gPow 1 1 le_rfl)) (by linarith [bit_pos (0+1)])
      refine ⟨?_,?_⟩
      · rw [show x+bit (0+1)=(x-1+bit (0+1))+1 by ring]
        exact add_one_every_left_rank up (by linarith [bit_pos (0+1)])
      · intro x2'
        have step := gStep (omega_grid_two 0) grid.1 x2'
        have f : IsFusible (x-1-1) := by
          apply half_step_coarse_saturation 0 (gSub gx1 (gOne 1))
          change 2+bit 0≤x at step
          norm_num [bit] at step
          linarith
        rw [show x-bit 0=(x-1-1)+1 by norm_num [bit]]
        exact add_one_every_left_rank f (by change 2+bit 0≤x at step; norm_num [bit] at step; linarith)
    | succ k =>
      by_cases tr : IsFusible (x-1)
      · exact omega_translate_neighbors tr x2 grid
      cases k with
      | zero => exact (tr (half_step_coarse_saturation 0 (gSub grid.1 (gOne 1)) (by linarith))).elim
      | succ k =>
        have x2' : 2<x := lt_of_le_of_ne x2 (fun eq => tr (by simpa only [←eq,show (2:ℚ)-1=1 by norm_num] using R2.one_fus))
        obtain ⟨a,b,s,ra,ga,gb⟩ := infinite_rank_previous_grid_split rank grid.1
          (grid.2 (k+1) (by omega)) tr
        by_cases ac : EnxLimit.Grid a k
        · have bc : ¬EnxLimit.Grid b k := by
            intro bc
            have cand : EnxLimit.Grid (2*x) k := by
              convert gAdd (gAdd ac bc) (gOne k) using 1
              linarith [s.value]
            obtain ⟨j,e⟩ := cand
            exact grid.2 (k+1) (by omega) ⟨j,by
              calc x = (2*x)/2 := by ring
                   _ = (j:ℚ)/2^(k+1) := by rw [e,pow_succ]; ring⟩
          have lb : LeastGrid b (k+1) := ⟨gb,fun j hj gj => bc (gUp gj (by omega))⟩
          have bpos : 0<b := by linarith [(reflection_rank_split_range s.swap).1]
          exact ⟨omega_raise_split_half_tick s.swap gb ga (ordinary_finer_right s.right lb) (Or.inr ra),
            fun _ => omega_lower_split_tick x2' grid.1 s.swap gb ga
              (ordinary_previous_tick s.right bpos lb) (Or.inr ra)⟩
        · have la : LeastGrid a (k+1) := ⟨ga,fun j hj gj => ac (gUp gj (by omega))⟩
          have a2 : 2<a := lt_of_le_of_ne (infinite_left_rank_ge_two ra)
            (fun eq => ac (eq ▸ omega_grid_two k))
          obtain ⟨up,lo⟩ := rec (k+1) (by omega) ra la
          exact ⟨omega_raise_split_half_tick s ga gb (up 0) (Or.inl up),
            fun _ => omega_lower_split_tick x2' grid.1 s ga gb (lo a2 0) (Or.inl (lo a2))⟩

/-- The finer half tick to the right of an infinite-rank point is infinite rank. -/
theorem infinite_rank_finer_neighbor {x : ℚ} {d : ℕ} (rank : InfiniteLeftRank x)
    (grid : LeastGrid x d) : InfiniteLeftRank (x+bit (d+1)) :=
  (infinite_rank_grid_neighbors rank grid).1

/-- The full least-grid tick to the left of an infinite-rank point above two
is infinite rank. -/
theorem infinite_rank_previous_tick {x : ℚ} {d : ℕ} (rank : InfiniteLeftRank x)
    (grid : LeastGrid x d) (x2 : 2<x) : InfiniteLeftRank (x-bit d) :=
  (infinite_rank_grid_neighbors rank grid).2 x2

private theorem omega_bit_small {ε : ℚ} (εp : 0<ε) : ∃ k : ℕ, bit k<ε := by
  obtain ⟨k,h⟩ := exists_pow_lt_of_lt_one εp (show (1/2:ℚ)<1 by norm_num)
  exact ⟨k,by simpa only [one_div_pow,bit] using h⟩

private theorem omega_exact_left_tick {x : ℚ} {d k : ℕ} (gx : EnxLimit.Grid x d) (dk : d<k) :
    LeastGrid (x-bit k) k := by
  have pos : k-1+1=k := Nat.sub_add_cancel (by omega)
  refine ⟨gSub (gUp gx dk.le) (gPow _ _ le_rfl),?_⟩
  intro j jk gj
  have forbidden := gSub (gUp gx (show d≤k-1 by omega)) (gUp gj (show j≤k-1 by omega))
  rw [show x-(x-bit k)=bit k by ring,←pos] at forbidden
  exact not_grid_half (k-1) forbidden

private theorem omega_left_tick_initial {x y : ℚ} {d : ℕ} (g : EnxLimit.Grid x d)
    (lo : x-bit d<y) (hi : y<x) (ry : InfiniteLeftRank y) :
    ∃ k>d, InfiniteLeftRank (x-bit k) := by
  classical
  have existsK : ∃ k>d, y≤x-bit k := by
    obtain ⟨k,h⟩ := omega_bit_small (show 0<x-y by linarith)
    refine ⟨max k (d+1),by omega,?_⟩
    have hh : bit (max k (d+1))≤bit k := Theorem6.bit_le (le_max_left _ _)
    linarith
  let k := Nat.find existsK
  obtain ⟨dk,hy⟩ : d<k ∧ y≤x-bit k := Nat.find_spec existsK
  have pred : k-1+1=k := Nat.sub_add_cancel (by omega)
  have prev : x-bit (k-1)<y := by
    by_cases dk' : d<k-1
    · by_contra! bad
      exact (Nat.find_min existsK (show k-1<k by omega)) ⟨dk',bad⟩
    · have eq : k-1=d := by omega
      simpa only [eq] using lo
  have twice : bit (k-1)=2*bit k := by
    have half := bit_succ (k-1)
    rw [pred] at half
    linarith
  exact ⟨k,dk,infinite_rank_round_up_unconditional ry (omega_exact_left_tick g dk).1 hy
    (by linarith)⟩

private theorem omega_left_ticks_cofinal {x : ℚ} {d k : ℕ} (g : EnxLimit.Grid x d)
    (dk : d<k) (rank : InfiniteLeftRank (x-bit k)) :
    ∀ t<x, ∃ y, t<y ∧ y<x ∧ InfiniteLeftRank y := by
  have all (m : ℕ) : InfiniteLeftRank (x-bit (k+m)) := by
    induction m with
    | zero => simpa only [Nat.add_zero] using rank
    | succ m rec =>
      have gm := omega_exact_left_tick g (show d<k+m by omega)
      have up := infinite_rank_finer_neighbor rec gm
      convert up using 1
      rw [show k+(m+1)=k+m+1 by omega,bit_succ (k+m)]
      ring
  intro t tx
  obtain ⟨m,hm⟩ := omega_bit_small (show 0<x-t by linarith)
  have hle : bit (k+m)≤bit m := Theorem6.bit_le (by omega)
  exact ⟨x-bit (k+m),by linarith,sub_lt_self _ (bit_pos _),all m⟩

/-- Any one infinite-rank point in the open cell to the left of a grid
point supplies cofinal infinite-rank points throughout that cell. -/
theorem infinite_rank_left_cell_accumulates {x y : ℚ} {d : ℕ} (gx : EnxLimit.Grid x d)
    (fx : IsFusible x) (lo : x-bit d<y) (hi : y<x) (ry : InfiniteLeftRank y) :
    InfiniteLeftAccumulation x := by
  obtain ⟨k,dk,rk⟩ := omega_left_tick_initial gx lo hi ry
  exact ⟨fx,omega_left_ticks_cofinal gx dk rk⟩

/-- For an occupied grid point above two, membership of the preceding
half tick is equivalent to left accumulation of infinite-rank points. -/
theorem infinite_accumulation_iff_previous_half_tick {x : ℚ} {d : ℕ}
    (x2 : 2<x) (fx : IsFusible x) (g : EnxLimit.Grid x d) :
    InfiniteLeftAccumulation x ↔ InfiniteLeftRank (x-bit (d+1)) := by
  constructor
  · intro acc
    obtain ⟨y,lo,hi,ry⟩ := acc.2 (x-bit d) (sub_lt_self _ (bit_pos _))
    obtain ⟨k,dk,rk⟩ := omega_left_tick_initial g lo hi ry
    have step := gStep (omega_grid_two d) g x2
    change 2+bit d≤x at step
    have down (m : ℕ) : InfiniteLeftRank (x-bit (d+1+m)) →
        InfiniteLeftRank (x-bit (d+1)) := by
      induction m with
      | zero => simp only [Nat.add_zero,imp_self]
      | succ m rec =>
        intro h
        apply rec
        have finer : d<d+1+(m+1) := by omega
        have h2 : 2<x-bit (d+1+(m+1)) := by
          have lt : bit (d+1+(m+1))<bit d := Theorem6.bit_lt finer
          linarith
        have prev := infinite_rank_previous_tick h (omega_exact_left_tick g finer) h2
        convert prev using 1
        rw [show d+1+(m+1)=d+1+m+1 by omega,bit_succ (d+1+m)]
        ring
    exact down (k-(d+1)) (by rwa [Nat.add_sub_of_le (show d+1≤k by omega)])
  · intro rank
    exact ⟨fx,omega_left_ticks_cofinal g (Nat.lt_succ_self _) rank⟩

/-- The open least-grid cell immediately to the left of an exact-omega
point contains no infinite-rank point. -/
theorem exact_omega_open_left_cell_empty {x : ℚ} {d : ℕ} (rank : ExactOmega x)
    (g : LeastGrid x d) {y : ℚ} (lo : x-bit d<y) (hi : y<x) : ¬InfiniteLeftRank y :=
  fun ry => rank.2 (infinite_rank_left_cell_accumulates g.1 (rank.1 0) lo hi ry)

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_rank_grid_neighbors
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_accumulation_iff_previous_half_tick
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_open_left_cell_empty
