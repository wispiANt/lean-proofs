module

public import Fusible.OmegaGridNeighbor
public import Fusible.ExactOmegaRightGap

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

private theorem later_window_bottom_accumulates {v : ℚ} (fv : IsFusible v) (v1 : 1<v)
    (n : ℕ) : InfiniteLeftAccumulation (Theorem6.edge v n) := by
  have tr := translate_accumulates fv v1
  cases n with
  | zero => simpa only [Theorem6.edge_zero] using tr
  | succ n =>
    have eq : ((v+1)+sj v (n+1)+1)/2=Theorem6.edge v (n+1) := by
      rw [Theorem6.edge_eq,Theorem6.sj_bit,
        show hmax v+1+(n+1)=hmax v+(n+1)+1 by omega,bit_succ (hmax v+(n+1))]
      unfold Theorem6.Z
      rw [show bit (hmax v+1)=gapOf v by rfl]
      ring
    have leg : |(v+1)-sj v (n+1)|<1 := by
      have upper : gapOf v≤1/2 := Splits.inv_pow_le_half (i := hmax v+1) (by omega)
      have lower : bit (hmax v+(n+1))<2*gapOf v := by
        rw [two_gap]
        exact Theorem6.bit_lt (by omega)
      rw [Theorem6.sj_bit,abs_lt]
      unfold Theorem6.Z
      constructor <;> linarith [bit_pos (hmax v+(n+1))]
    exact tr.fuse ⟨tr.1,(sj_fus fv _).1,leg,eq⟩

private theorem later_bottom_reference_accumulates {v : ℚ} (fv : IsFusible v) (v2 : 2≤v)
    (n : ℕ) : InfiniteLeftAccumulation (ref (Theorem6.edge v n) v n) := by
  by_cases s : IsSucc v
  · obtain ⟨u,fu,eq⟩ := s
    have u1 : 1<u := by
      by_contra! small
      rcases small.eq_or_lt with e|l
      · rw [e] at eq
        norm_num [R2.gapOf_one] at eq
        linarith
      · have v1 : 1<v := by linarith
        exact (succ_eq fu).2 1 R2.one_fus ⟨l,by change 1<u+gapOf u; rwa [←eq]⟩
    rw [show v=S u from eq,successor_bottom_reference fu]
    exact later_window_bottom_accumulates fu u1 _
  · have eq : ref (Theorem6.edge v n) v n=v+1-bit (hmax v+1+n) := by
      change partner v (Theorem6.S v) (Theorem6.edge v n) n=_
      rw [Theorem6.partner_eq,Theorem6.edge_eq]
      unfold Theorem6.Z bit gapOf
      ring
    rw [eq,show v+1-bit (hmax v+1+n)=(v-bit (hmax v+1+n))+1 by ring]
    have pred := limit_sub_grid fv (by linarith) s (gridF fv (show hmax v≤hmax v+1+n by omega))
    have bound : bit (hmax v+1+n)≤(1:ℚ)/2 := by
      calc _ ≤ bit 1 := Theorem6.bit_le (by omega)
           _ = 1/2 := by norm_num [bit]
    have one : 1<v-bit (hmax v+1+n) := by linarith
    exact translate_accumulates pred one

/-- At a first strict-window reflection failure above three, the preceding
source tick and its corresponding reference both accumulate from the left
in infinite rank. -/
theorem first_omega_failure_predecessors_accumulate {P v : ℚ} {n k : ℕ}
    (earlier : EarlierStrictOmegaTransfer P) (rank : ExactOmega P) (P3 : 3<P)
    (fv : IsFusible v) (lo : Theorem6.edge v n<P) (hi : P<Theorem6.edge v (n+1))
    (gp : LeastGrid P (k+1)) (gr : LeastGrid (ref P v n) k)
    (notRank : ¬InfiniteLeftRank (ref P v n)) :
    InfiniteLeftAccumulation (P-bit (k+1)) ∧ InfiniteLeftAccumulation (ref P v n-bit k) := by
  let y := P-bit (k+1)
  let r := ref P v n
  let M := hmax v+1+n
  let c := sj v (n+1)
  have rpg := (first_omega_failure_reference_previous earlier rank P3 fv lo hi gp gr notRank).2
  change EnxLimit.Grid (r-bit k) (k-2) at rpg
  have geom := interior_deficit_geometry lo hi
  change 0<v+1-r ∧ v+1-r<bit M ∧ _ at geom
  have mk : M<k := by
    by_contra! larger
    have gv : EnxLimit.Grid (v+1) M := gAdd (gridF fv (by dsimp [M]; omega)) (gOne _)
    have gap := gStep (gUp gr.1 larger) gv (by linarith [geom.1] : r<v+1)
    change r+bit M≤v+1 at gap
    linarith [geom.2.1]
  have mkk : M≤k-2 := by
    by_contra! larger
    have mk1 : M+1=k := by dsimp [M] at *; omega
    have gv : EnxLimit.Grid (v+1) (k-2) := gAdd (gridF fv (by dsimp [M] at mk1; omega)) (gOne _)
    have gap := gStep rpg gv (by linarith [geom.1,bit_pos k] : r-bit k<v+1)
    change r-bit k+bit (k-2)≤v+1 at gap
    have h1 := bit_succ M
    rw [mk1] at h1
    have h2 := bit_succ (k-2)
    rw [show k-2+1=M by dsimp [M] at *; omega] at h2
    linarith [geom.2.1,bit_pos k]
  have v2 : 2≤v := (Theorem6.base_edges fv lo.le hi).2.2 2 Band.two_limit'.1 (by linarith)
  have gc : EnxLimit.Grid c (k-2) := by
    apply gridF (sj_fus fv (n+1)).1
    rw [(sj_fus fv (n+1)).2]
    dsimp [M] at mkk
    omega
  have fusion := (Theorem6.window_fusion lo.le hi).2
  change (c+r+1)/2=P at fusion
  have gy : EnxLimit.Grid y (k-1) := by
    obtain ⟨j,eq⟩ := gAdd (gAdd gc rpg) (gOne (k-2))
    refine ⟨j,?_⟩
    have idx : k-2+1=k-1 := by dsimp [M] at mk; omega
    calc y = (c+(r-bit k)+1)/2 := by dsimp only [y]; linarith [bit_succ k]
      _ = (j:ℚ)/2^(k-1) := by rw [←idx,pow_succ,eq]; ring
  have ry := infinite_rank_previous_tick rank.1 gp (by linarith : 2<P)
  change InfiniteLeftRank y at ry
  have y2 : 2<y := by
    have g3 : EnxLimit.Grid (3:ℚ) (k+1) := gUp (n := 0) ⟨3,by norm_num⟩ (Nat.zero_le _)
    have sep := gStep g3 gp.1 P3
    change 3+bit (k+1)≤P at sep
    dsimp only [y]
    linarith
  have ay : InfiniteLeftAccumulation y := by
    by_contra! no
    have exactY : ExactOmega y := ⟨ry,no⟩
    have leastY := exact_omega_previous_tick_least_grid rank gp exactY y2
    exact leastY.2 (k-1) (by omega) gy
  refine ⟨ay,?_⟩
  have edges : EnxLimit.Grid (Theorem6.edge v n) (k+1) := by
    have e : Theorem6.edge v n=S v+1-bit M := by
      rw [Theorem6.edge_eq]
      unfold Theorem6.Z
      change v+2*gapOf v+1-gapOf v-bit M=S v+1-bit M
      unfold S
      ring
    rw [e]
    apply gSub (gAdd (gridF ((succ_eq fv).1) ?_) (gOne _)) (gPow _ _ (by omega))
    change hmax (v+gapOf v)≤k+1
    have h : hmax (v+gapOf v)=hmax v+1 := hmax_succ fv
    dsimp [M] at mk
    omega
  have space := gStep edges gp.1 lo
  have yl : Theorem6.edge v n≤y := by dsimp only [y]; linarith
  have yp : y<P := sub_lt_self _ (bit_pos _)
  have same : ref y v n=r-bit k := by
    change ref (P-bit (k+1)) v n=ref P v n-bit k
    unfold ref partner
    rw [bit_succ]
    ring
  rw [←same]
  rcases yl.eq_or_lt with edge|yl
  · rw [←edge]
    exact later_bottom_reference_accumulates fv v2 n
  · apply strict_reference_pushes_infinite_accumulation fv yl (yp.trans hi) _ ay
    intro t ty rt a j fa tl th _
    exact earlier fa tl th (ty.trans yp) rt

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_omega_failure_predecessors_accumulate
