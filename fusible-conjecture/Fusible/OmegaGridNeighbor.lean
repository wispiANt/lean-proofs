module

public import Fusible.UnconditionalOmegaNeighbors
public import Fusible.InteriorOmegaTransfer

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

private theorem omega_edge {v : ℚ} (fv : IsFusible v) (v1 : 1≤v) (n : ℕ) :
    InfiniteLeftRank (Theorem6.edge v n) := by
  have translate : InfiniteLeftRank (v+1) := add_one_every_left_rank fv v1
  cases n with
  | zero => simpa only [Theorem6.edge_zero] using translate
  | succ n =>
    have eq : ((v+1)+sj v (n+1)+1)/2=Theorem6.edge v (n+1) := by
      rw [Theorem6.edge_eq,Theorem6.sj_bit,
        show hmax v+1+(n+1)=hmax v+(n+1)+1 by omega]
      rw [bit_succ (hmax v+(n+1))]
      unfold Theorem6.Z
      rw [show bit (hmax v+1)=gapOf v by rfl]
      ring
    have leg : |(v+1)-sj v (n+1)|<1 := by
      have upper := Splits.inv_pow_le_half (i := hmax v+1) (by omega)
      change gapOf v≤1/2 at upper
      have lower : bit (hmax v+(n+1))<2*gapOf v := by
        rw [two_gap]
        exact Theorem6.bit_lt (by omega)
      rw [Theorem6.sj_bit,abs_lt]
      unfold Theorem6.Z
      constructor <;> linarith [bit_pos (hmax v+(n+1))]
    exact translate.fuse ⟨translate 0,(sj_fus fv _).1,leg,eq⟩

private theorem omega_edge_grid {v : ℚ} (fv : IsFusible v) (n : ℕ) :
    EnxLimit.Grid (Theorem6.edge v n) (hmax v+1+n) := by
  rw [Theorem6.edge_eq]
  unfold Theorem6.Z
  rw [two_gap]
  exact gSub (gSub (gAdd (gAdd (gridF fv (by omega)) (gPow _ _ (by omega))) (gOne _))
    (gPow _ _ (by omega))) (gPow _ _ le_rfl)

private theorem omega_reference_scale {v x : ℚ} {n d : ℕ} (fv : IsFusible v)
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (g : EnxLimit.Grid (ref x v n) d) : hmax v+1+n<d := by
  have geom := interior_deficit_geometry lo hi
  change 0<v+1-ref x v n ∧ v+1-ref x v n<bit (hmax v+1+n) ∧ _ at geom
  by_contra! ds
  have up : EnxLimit.Grid (v+1) (hmax v+1+n) :=
    gAdd (gridF fv (by omega)) (gOne _)
  have gap := gStep (gUp g ds) up (by linarith [geom.1] : ref x v n<v+1)
  change ref x v n+bit (hmax v+1+n)≤v+1 at gap
  linarith [geom.2.1]

/-- Under earlier window transport, an infinite-rank point has infinite rank
one tick to its right on the grid immediately finer than its least grid. -/
theorem omega_finer_grid_neighbor {P x : ℚ} (earlier : EarlierStrictOmegaTransfer P)
    (rank : InfiniteLeftRank x) {d : ℕ} (gd : LeastGrid x d)
    (cap : x+bit (d+1)≤P) : InfiniteLeftRank (x+bit (d+1)) := by
  clear earlier cap
  exact infinite_rank_finer_neighbor rank gd

/-- An exact-omega point above two has an infinite-rank predecessor one
step to its left on its least grid, using earlier window reflection. -/
theorem exact_omega_previous_grid_tick {P x : ℚ} (earlier : EarlierStrictOmegaTransfer P)
    (rank : ExactOmega x) (x2 : 2<x) (xp : x<P) {d : ℕ} (gd : LeastGrid x d) :
    InfiniteLeftRank (x-bit d) := by
  clear earlier xp
  exact infinite_rank_previous_tick rank.1 gd x2

private theorem omega_grid_previous {x : ℚ} {k : ℕ}
    (g : EnxLimit.Grid x (k+1)) (ng : ¬EnxLimit.Grid x k) :
    EnxLimit.Grid (x-bit (k+1)) k := by
  obtain ⟨j,eq⟩ := g
  rcases Int.emod_two_eq_zero_or_one j with h|h
  · exact (ng ⟨j/2,by
      rw [eq,pow_succ,show (j:ℚ)=2*((j/2:ℤ):ℚ) by exact_mod_cast
        (show j=2*(j/2) by omega)]
      ring⟩).elim
  · refine ⟨j/2,?_⟩
    rw [eq,show (j:ℚ)=2*((j/2:ℤ):ℚ)+1 by exact_mod_cast
      (show j=2*(j/2)+1 by omega)]
    unfold bit
    rw [pow_succ]
    ring

private theorem omega_bottom_reference {v : ℚ} (fv : IsFusible v) (v1 : 1<v) (n : ℕ) :
    InfiniteLeftRank (ref (Theorem6.edge v n) v n) := by
  by_cases succ : IsSucc v
  · obtain ⟨u,fu,eq⟩ := succ
    have u1 : 1≤u := by
      by_contra! small
      exact (succ_eq fu).2 1 R2.one_fus ⟨small,by change 1<u+gapOf u; rwa [←eq]⟩
    rw [show v=S u from eq,successor_bottom_reference fu]
    exact omega_edge fu u1 _
  · have eq : ref (Theorem6.edge v n) v n=v+1-bit (hmax v+1+n) := by
      change partner v (Theorem6.S v) (Theorem6.edge v n) n=_
      rw [Theorem6.partner_eq,Theorem6.edge_eq]
      unfold Theorem6.Z bit gapOf
      ring
    rw [eq,show v+1-bit (hmax v+1+n)=(v-bit (hmax v+1+n))+1 by ring]
    have fv' := limit_sub_grid fv (by linarith) succ
      (gridF fv (show hmax v≤hmax v+1+n by omega))
    have sep := gStep (gOne (hmax v)) (gridF fv le_rfl) v1
    change 1+bit (hmax v)≤v at sep
    have unit : bit (hmax v+1+n)≤bit (hmax v) := Theorem6.bit_le (by omega)
    exact add_one_every_left_rank fv' (by linarith)

/-- A first strict-window failure above three must have a marked reference
one tick to its left, on a grid two exponents coarser than the reference. -/
theorem first_omega_failure_reference_previous {P v : ℚ} {n k : ℕ}
    (earlier : EarlierStrictOmegaTransfer P) (rank : ExactOmega P) (P3 : 3<P)
    (fv : IsFusible v) (lo : Theorem6.edge v n<P) (hi : P<Theorem6.edge v (n+1))
    (gp : LeastGrid P (k+1)) (gr : LeastGrid (ref P v n) k)
    (notRank : ¬InfiniteLeftRank (ref P v n)) :
    InfiniteLeftRank (ref P v n-bit k) ∧ EnxLimit.Grid (ref P v n-bit k) (k-2) := by
  let r := ref P v n
  let y := P-bit (k+1)
  let M := hmax v+1+n
  have vg : 1<v := by
    have two := Band.base_ge_two (Theorem6.iv_of_edges fv lo.le hi) P3.le
    linarith
  have Mk : M<k := omega_reference_scale fv lo hi gr.1
  have k2 : 2≤k := by dsimp [M] at Mk; omega
  have omegaY : InfiniteLeftRank y := infinite_rank_previous_tick rank.1 gp (by linarith)
  have yl : Theorem6.edge v n≤y := by
    have g := gUp (omega_edge_grid fv n) (show hmax v+1+n≤k+1 by dsimp [M] at Mk; omega)
    have sep := gStep g gp.1 lo
    dsimp only [y]
    linarith
  have yp : y<P := sub_lt_self _ (bit_pos _)
  have val : ref y v n=r-bit k := by
    change ref (P-bit (k+1)) v n=ref P v n-bit k
    unfold ref partner
    rw [bit_succ]
    ring
  have prevRank : InfiniteLeftRank (r-bit k) := by
    rw [←val]
    rcases yl.eq_or_lt with atBottom|yl
    · rw [←atBottom]
      exact omega_bottom_reference fv vg n
    · exact earlier fv yl (yp.trans hi) yp omegaY
  have bk : k-1+1=k := Nat.sub_add_cancel (by omega)
  have prevGrid := omega_grid_previous (bk.symm ▸ gr.1) (gr.2 (k-1) (by omega))
  rw [bk] at prevGrid
  refine ⟨prevRank,?_⟩
  by_contra! bad
  have prevLeast : LeastGrid (r-bit k) (k-1) :=
    ⟨prevGrid,fun j jlt gj => bad (gUp gj (by omega))⟩
  have pay := infinite_rank_finer_neighbor prevRank prevLeast
  apply notRank
  rw [bk,sub_add_cancel] at pay
  exact pay

/-- An odd reference numerator at a first strict-window failure is 1 modulo 4. -/
theorem first_omega_failure_reference_mod_four {P v : ℚ} {n k : ℕ}
    (earlier : EarlierStrictOmegaTransfer P) (rank : ExactOmega P) (P3 : 3<P)
    (fv : IsFusible v) (lo : Theorem6.edge v n<P) (hi : P<Theorem6.edge v (n+1))
    (gp : LeastGrid P (k+1)) (gr : LeastGrid (ref P v n) k)
    (notRank : ¬InfiniteLeftRank (ref P v n)) :
    ∃ j : ℤ, ref P v n=(4*j+1:ℚ)/2^k := by
  obtain ⟨j,eq⟩ := (first_omega_failure_reference_previous earlier rank P3 fv lo hi gp gr notRank).2
  have Mk := omega_reference_scale fv lo hi gr.1
  have k2 : 2≤k := by omega
  have pow : (2:ℚ)^k=4*2^(k-2) := by
    conv_lhs => rw [show k=k-2+2 by omega, pow_add]
    ring
  refine ⟨j,?_⟩
  unfold bit at eq
  rw [pow] at eq ⊢
  linarith [show (j:ℚ)/2^(k-2)+1/(4*2^(k-2))=(4*j+1)/(4*2^(k-2)) by ring]

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.omega_finer_grid_neighbor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_previous_grid_tick
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_omega_failure_reference_previous
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_omega_failure_reference_mod_four
