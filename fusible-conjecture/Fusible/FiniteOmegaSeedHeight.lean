module

public import Fusible.FiniteOmegaDerivative

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

private theorem seed_gap (k : ℕ) : gapOf (omegaSeedBase k)=bit (k+3) := by
  unfold gapOf bit
  rw [omegaSeedBase_height,show k+2+1=k+3 by omega]

theorem omegaSeedEdge_value (k n : ℕ) :
    Theorem6.edge (omegaSeedBase k) n=omegaSeedBase (k+1)+1-bit (k+3+n) := by
  rw [Theorem6.edge_eq,omegaSeedBase_height,show k+2+1+n=k+3+n by omega]
  unfold Theorem6.Z
  rw [show k+2+1=k+3 by omega,←seed_gap k]
  change omegaSeedBase k+2*gapOf (omegaSeedBase k)+1-gapOf (omegaSeedBase k)-bit (k+3+n)
    =omegaSeedBase k+gapOf (omegaSeedBase k)+1-bit (k+3+n)
  ring

private theorem seed_edge_below_three (k n : ℕ) : Theorem6.edge (omegaSeedBase k) n<3 := by
  rw [omegaSeedEdge_value,omegaSeedBase_value]
  linarith [bit_pos (k+1+2),bit_pos (k+3+n)]

private theorem seed_bottom_reference (k n : ℕ) :
    ref (Theorem6.edge (omegaSeedBase k) n) (omegaSeedBase k) n=
      omegaSeedBase k+1-bit (k+3+n) := by
  change partner (omegaSeedBase k) (Theorem6.S (omegaSeedBase k)) (Theorem6.edge (omegaSeedBase k) n) n=_
  rw [Theorem6.partner_eq,Theorem6.edge_eq,omegaSeedBase_height,show k+2+1+n=k+3+n by omega]
  unfold Theorem6.Z
  rw [show k+2+1=k+3 by omega,←seed_gap k]
  ring

theorem omegaSeed_preceding_reference {v y : ℚ} {n : ℕ} :
    ref y v n=v+1-2*(Theorem6.edge v (n+1)-y) := by
  change partner v (Theorem6.S v) y n=_
  rw [Theorem6.partner_eq,Theorem6.edge_eq,
    show hmax v+1+(n+1)=hmax v+1+n+1 by omega,bit_succ (hmax v+1+n)]
  unfold Theorem6.Z
  rw [←show gapOf v=bit (hmax v+1) from rfl]
  ring

private theorem seed_earlier_good : IH (3:ℚ) :=
  fun x fx xp => good_first_band ⟨x,fx⟩ (by linarith)

theorem omegaSeedEdge_height (k n : ℕ) :
    hmax (Theorem6.edge (omegaSeedBase k) n)=2*(k+3+n)+k+3 := by
  have bottomPrice (j : ℕ) : ∀ n,
      hmax (Theorem6.edge (omegaSeedBase j) n)=
        hmax (omegaSeedBase j+1-bit (j+3+n))+1 := by
    intro n
    have fj := omegaSeedBase_fusible j
    have step := Theorem6.iv_of_edges fj (le_rfl : Theorem6.edge (omegaSeedBase j) n≤_)
      (Theorem6.edge_strict (omegaSeedBase j) (Nat.lt_succ_self n))
    have f := (omegaDerivative_bottom j n fj le_rfl).fusible
    have cost := (seed_earlier_good _ f (seed_edge_below_three j n) _ _ _ step).2
    change hmax _=hmax (ref (Theorem6.edge (omegaSeedBase j) n) (omegaSeedBase j) n)+1 at cost
    rw [seed_bottom_reference] at cost
    exact cost
  induction k generalizing n with
  | zero =>
    have h := bottomPrice 0 n
    change hmax _=hmax ((1:ℚ)+1-bit (0+3+n))+1 at h
    rw [show (1:ℚ)+1=2 by norm_num] at h
    unfold bit at h
    rw [lemmaH_pow] at h
    omega
  | succ k rec =>
    have h := bottomPrice (k+1) n
    have eq : omegaSeedBase (k+1)+1-bit (k+1+3+n)=
        Theorem6.edge (omegaSeedBase k) (n+1) := by
      rw [omegaSeedEdge_value,show k+3+(n+1)=k+1+3+n by omega]
    rw [eq,rec] at h
    omega

private theorem grid_sub_bit_least {x : ℚ} {a b : ℕ} (g : EnxLimit.Grid x a) (ab : a<b) :
    LeastGrid (x-bit b) b := by
  refine ⟨gSub (gUp g ab.le) (gPow _ _ le_rfl),?_⟩
  intro j jb gj
  have grid := gSub (gUp g (show a≤b-1 by omega)) (gUp gj (show j≤b-1 by omega))
  have bitGrid : EnxLimit.Grid (bit b) (b-1) := by convert grid using 1; ring
  rw [←Nat.sub_add_cancel (show 1≤b by omega)] at bitGrid
  exact Splits.not_grid_half _ bitGrid

theorem omegaSeed_zero_least_grid (k : ℕ) : LeastGrid (omegaSeedBase (k+1)+1) (k+3) := by
  have g : EnxLimit.Grid (9/4:ℚ) 2 := ⟨9,by norm_num⟩
  have eq : omegaSeedBase (k+1)+1=(9/4:ℚ)-bit (k+3) := by
    rw [omegaSeedBase_value,show k+1+2=k+3 by omega]
    ring
  rw [eq]
  exact grid_sub_bit_least g (by omega)

theorem omegaSeed_pos_least_grid (k : ℕ) {n : ℕ} (np : 0<n) :
    LeastGrid (Theorem6.edge (omegaSeedBase k) n) (k+3+n) := by
  rw [omegaSeedEdge_value]
  exact grid_sub_bit_least (omegaSeed_zero_least_grid k).1 (by omega)

private theorem seed_least_eq {x : ℚ} {a b : ℕ} (ga : LeastGrid x a) (gb : LeastGrid x b) :
    a=b := by
  rcases lt_trichotomy a b with lo|eq|hi
  · exact (gb.2 _ lo ga.1).elim
  · exact eq
  · exact (ga.2 _ hi gb.1).elim

/-- The left single-tick sequence at a positive-index bottom has the
preceding finite derivative and linear height of slope two. -/
private theorem seed_positive_left_tick (k n : ℕ) {m : ℕ} (fine : k+4+(n+1)<m) :
    let x := Theorem6.edge (omegaSeedBase (k+1)) (n+1)
    ExactOmegaDerivative k (x-bit m) ∧ hmax (x-bit m)=2*m+k+2 := by
  let v := omegaSeedBase (k+1)
  let x := Theorem6.edge v (n+1)
  let y := x-bit m
  have yx : y<x := sub_lt_self _ (bit_pos _)
  have lo : Theorem6.edge v n<y := by
    dsimp only [y,x,v]
    rw [omegaSeedEdge_value,omegaSeedEdge_value]
    have half : bit (k+1+3+n)=2*bit (k+1+3+(n+1)) := by
      rw [show k+1+3+(n+1)=k+1+3+n+1 by omega,bit_succ]
      ring
    have short : bit m<bit (k+1+3+(n+1)) := Theorem6.bit_lt (by omega)
    linarith
  have hi : y<Theorem6.edge v (n+1) := yx
  have yp : y<(3:ℚ) := yx.trans (seed_edge_below_three (k+1) (n+1))
  have j : m-1=k+3+(m-(k+4)) := by omega
  have eq : ref y v n=Theorem6.edge (omegaSeedBase k) (m-(k+4)) := by
    calc
      _ = v+1-bit (m-1) := by
        rw [omegaSeed_preceding_reference]
        have half := bit_succ (m-1)
        rw [Nat.sub_add_cancel (show 1≤m by omega)] at half
        dsimp only [y,x]
        linarith
      _ = _ := by
        rw [omegaSeedEdge_value,←j]
  have r : ExactOmegaDerivative k (ref y v n) := by
    rw [eq]
    exact (exact_omegaDerivative_bottom_iff _ _ (omegaSeedBase_fusible k)).mpr rfl
  have fv := omegaSeedBase_fusible (k+1)
  have yr : ExactOmegaDerivative k y :=
    ⟨(omegaDerivative_window_iff k seed_earlier_good fv lo hi yp.le).mpr r.1,
      fun bad => r.2 ((omegaDerivative_window_iff (k+1) seed_earlier_good fv lo hi yp.le).mp bad)⟩
  have cost := (seed_earlier_good y yr.1.fusible yp _ _ _ (Theorem6.iv_of_edges fv lo.le hi)).2
  change hmax y=hmax (ref y v n)+1 at cost
  rw [eq,omegaSeedEdge_height] at cost
  exact ⟨yr,by change hmax y=2*m+k+2; omega⟩

private theorem seed_zero_left_tick (k : ℕ) {m : ℕ} (fine : k+3<m) :
    let x := Theorem6.edge (omegaSeedBase (k+1)) 0
    ExactOmegaDerivative k (x-bit m) ∧ hmax (x-bit m)=2*m+k+3 := by
  have e : Theorem6.edge (omegaSeedBase (k+1)) 0-bit m =
      Theorem6.edge (omegaSeedBase k) (m-(k+3)) := by
    rw [Theorem6.edge_zero,omegaSeedEdge_value,show k+3+(m-(k+3))=m by omega]
  refine ⟨?_,?_⟩
  · rw [e]
    exact (exact_omegaDerivative_bottom_iff _ _ (omegaSeedBase_fusible k)).mpr rfl
  · rw [e,omegaSeedEdge_height]
    omega

/-- The seed price and the correction in its left single-tick formula. -/
private theorem seed_left_tail (k n d : ℕ) (gd : LeastGrid (Theorem6.edge (omegaSeedBase (k+1)) n) d) :
    let x := Theorem6.edge (omegaSeedBase (k+1)) n
    d+2*(k+1)+7≤hmax x ∧
      ∃ c≤1, (c=1 → hmax x=d+2*(k+1)+7) ∧
        ∀ m>d, ExactOmegaDerivative k (x-bit m) ∧
          hmax (x-bit m)+2*d+2+c=hmax x+2*m := by
  cases n with
  | zero =>
    have dg : d=k+3 := seed_least_eq gd (by rw [Theorem6.edge_zero]; exact omegaSeed_zero_least_grid k)
    subst d
    have shape := omegaSeedEdge_height (k+1) 0
    refine ⟨by omega,1,le_rfl,by omega,?_⟩
    intro m fine
    obtain ⟨re,eq⟩ := seed_zero_left_tick k fine
    exact ⟨re,by omega⟩
  | succ n =>
    have dg : d=k+1+3+(n+1) := seed_least_eq gd (omegaSeed_pos_least_grid _ (by omega))
    subst d
    have shape := omegaSeedEdge_height (k+1) (n+1)
    refine ⟨by omega,0,by omega,by omega,?_⟩
    intro m fine
    obtain ⟨re,eq⟩ := seed_positive_left_tick k n (m:=m) (by omega)
    exact ⟨re,by omega⟩


/-- Below the induction parent, a point of exact finite derivative
k+1 has linear left single-tick heights and each of those ticks has exact
derivative k. The possible correction is inherited from its seed. -/
theorem earlier_exact_omegaDerivative_left_tail {P x : ℚ} {d k : ℕ}
    (ih : IH P) (xp : x<P) (rank : ExactOmegaDerivative (k+1) x) (gd : LeastGrid x d) :
    d+2*(k+1)+7≤hmax x ∧
      ∃ c≤1, (c=1 → hmax x=d+2*(k+1)+7) ∧
        ∀ m>d, ExactOmegaDerivative k (x-bit m) ∧
          hmax (x-bit m)+2*d+2+c=hmax x+2*m := by
  suffices aux : ∀ z : {t : ℚ // IsFusible t}, z.val<P → ExactOmegaDerivative (k+1) z.val →
      ∀ d, LeastGrid z.val d →
        d+2*(k+1)+7≤hmax z.val ∧
          ∃ c≤1, (c=1 → hmax z.val=d+2*(k+1)+7) ∧
            ∀ m>d, ExactOmegaDerivative k (z.val-bit m) ∧
              hmax (z.val-bit m)+2*d+2+c=hmax z.val+2*m
    from aux ⟨x,rank.1.fusible⟩ xp rank d gd
  intro z
  induction z using wellFounded_lt.induction with
  | h z rec =>
    intro zp rank d gd
    by_cases bottom : Theorem6.Bottom z.val
    · obtain ⟨v,n,fv,eq⟩ := bottom
      have vr := (exact_omegaDerivative_bottom_iff (k+1) n fv).mp (eq ▸ rank)
      rw [eq,vr] at gd ⊢
      exact seed_left_tail k n d gd
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges (infinite_left_rank_ge_two rank.1.infinite) bottom
    let v := base z.val
    let n := idx z.val
    let r := ref z.val v n
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have rlt : r<z.val := (descent_value iv).2.2.2.2
    have rP := rlt.trans zp
    have rr : ExactOmegaDerivative (k+1) r :=
      ⟨(omegaDerivative_window_iff (k+1) ih fv lo hi zp.le).mp rank.1,
        fun hh => rank.2 ((omegaDerivative_window_iff (k+2) ih fv lo hi zp.le).mpr hh)⟩
    obtain ⟨e,gz,gr⟩ := strict_window_least_grid_pair z.property fv v1 lo hi
    have eq : d=e+1 := seed_least_eq gd gz
    subst d
    obtain ⟨baseCost,c,cle,costOne,tail⟩ := rec ⟨r,rr.1.fusible⟩ rlt rP rr e gr
    have costZ := (ih z.val z.property zp _ _ _ iv).2
    change hmax z.val=hmax r+1 at costZ
    change e+2*(k+1)+7≤hmax r at baseCost
    change c=1 → hmax r=e+2*(k+1)+7 at costOne
    refine ⟨by omega,c,cle,by intro one; have := costOne one; omega,?_⟩
    intro m fine
    let y := z.val-bit m
    have yP : y<P := (sub_lt_self _ (bit_pos _)).trans zp
    obtain ⟨ly,uy,ey⟩ := strict_left_tick fv lo hi gz.1 gr.1 fine
    change ref y v n=r-bit (m-1) at ey
    obtain ⟨ry,tailCost⟩ := tail (m-1) (by omega)
    change hmax (r-bit (m-1))+2*e+2+c=hmax r+2*(m-1) at tailCost
    have rwRank : ExactOmegaDerivative k (ref y v n) := ey.symm ▸ ry
    have rankY : ExactOmegaDerivative k y :=
      ⟨(omegaDerivative_window_iff k ih fv ly uy yP.le).mpr rwRank.1,
        fun bad => rwRank.2 ((omegaDerivative_window_iff (k+1) ih fv ly uy yP.le).mp bad)⟩
    have costY := (ih y rankY.1.fusible yP _ _ _ (Theorem6.iv_of_edges fv ly.le uy)).2
    change hmax y=hmax (ref y v n)+1 at costY
    rw [ey] at costY
    exact ⟨rankY,by change hmax y+2*(e+1)+2+c=hmax z.val+2*m; omega⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.omegaSeedEdge_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_exact_omegaDerivative_left_tail
