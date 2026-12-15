module

public import Fusible.OrderedOmegaDerivative
public import Fusible.CanonicalReflection
public import Fusible.GridPrice

@[expose] public section

/-!
# Stage transfer and the occupancy and root-price facts


* `stage_transfer` is the rule: at a legal
  fusion `Q = x ∼ y`, stage `a` on `x` and ordinary rank at least `m` on `y`
  give stage at least `S^m a` at `Q`. The successor characterization it cites
  is `orderedOmegaDerivative_succ_iff`.
  `stage_transfer_window` appends the strict-window transfer, and
  `stage_transfer_dominates` is the form used.
* The occupancy and root-price facts, each derived from an existing Lean theorem.

No definition is restated: every notion comes from the imported modules.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
open Theorem6.GridCredit
noncomputable section

/-! ## stage transfer -/

/-- **Stage transfer.** At a legal fusion `Q = x ∼ y`, stage `a` on `x` and
ordinary left rank at least `m` on `y` give stage at least `S^m a` at `Q`.
Rank zero is ordered fusion (`OrderedOmegaDerivative.fuse`). For the next rank
and any `t < Q`, the approximating mate `y' < y` of the preceding rank above
`max (x-1) (2t-1-x)` keeps legality and gives `t < x ∼ y' < Q`
(`omega_fuse_left_approximation`); the successor characterization
`orderedOmegaDerivative_succ_iff` closes the induction. No IH is needed. -/
theorem stage_transfer {a : OmegaBase} {x : ℚ} (sx : OrderedOmegaDerivative a x) :
    ∀ (m : ℕ) {Q y : ℚ}, HasLeftRank m y → Split Q x y →
      OrderedOmegaDerivative (omegaBaseSucc^[m] a) Q := by
  intro m
  induction m with
  | zero =>
    intro Q y _ sp
    exact sx.fuse sp
  | succ m ih =>
    intro Q y ry sp
    rw [Function.iterate_succ_apply']
    refine (orderedOmegaDerivative_succ_iff _ Q).mpr ⟨(sx.fuse sp).infinite 0, ?_⟩
    intro t tQ
    have near (u : ℚ) (uy : u<y) : ∃ z, u<z ∧ z<y ∧ IsFusible z ∧ HasLeftRank m z := by
      obtain ⟨z,lo,hi,rz⟩ := ry.2 u uy
      exact ⟨z,lo,hi,rz.fusible,rz⟩
    obtain ⟨z,w,lo,hi,sw,rz⟩ := omega_fuse_left_approximation sp.swap tQ near
    exact ⟨w,lo,hi,ih rz sw.swap⟩

/-- Stage transfer with an infinite mate: every finite successor stage. -/
theorem stage_transfer_infinite {a : OmegaBase} {Q x y : ℚ}
    (sx : OrderedOmegaDerivative a x) (ry : InfiniteLeftRank y) (sp : Split Q x y) (m : ℕ) :
    OrderedOmegaDerivative (omegaBaseSucc^[m] a) Q :=
  stage_transfer sx m (ry m) sp

/-- Stage transfer followed by strict transfer: at a parent `Q ≤ P` in a
strict window over an occupied `v`, under IH at `P`, the stage `S^m a` reaches
the reference `T Q` (`orderedOmegaDerivative_window_iff`). -/
theorem stage_transfer_window {a : OmegaBase} {m n : ℕ} {P v Q x y : ℚ}
    (ih : IH P) (fv : IsFusible v) (lo : Theorem6.edge v n<Q)
    (hi : Q<Theorem6.edge v (n+1)) (QP : Q≤P)
    (sx : OrderedOmegaDerivative a x) (ry : HasLeftRank m y) (sp : Split Q x y) :
    OrderedOmegaDerivative (omegaBaseSucc^[m] a) (ref Q v n) :=
  (orderedOmegaDerivative_window_iff _ ih fv lo hi QP).mp (stage_transfer sx m ry sp)

/-- The form used: under IH at `Q`, a legal split of
`Q` with stage `a` on one arm and an infinite other arm has a maximal stage
`b` (its stage), and `b` dominates every finite successor `S^m a`. -/
theorem stage_transfer_dominates {a : OmegaBase} {Q x y : ℚ} (ih : IH Q)
    (sx : OrderedOmegaDerivative a x) (ry : InfiniteLeftRank y) (sp : Split Q x y) :
    ∃ b : OmegaBase, (∀ c : OmegaBase, OrderedOmegaDerivative c Q ↔ c.val≤b.val) ∧
      ∀ m : ℕ, (omegaBaseSucc^[m] a).val≤b.val := by
  obtain ⟨b,hb⟩ := orderedOmegaDerivative_profile_exists ih (sx.fuse sp).infinite
  exact ⟨b,hb,fun m => (hb _).mp (stage_transfer_infinite sx ry sp m)⟩

/-! ## suffix occupancy -/

/-- Suffix occupancy. `x,y ∈ [N,N+1)`, `N ≥ 2`,
PrefixCredit from `x` to `y` on grid `a`, `0 < θ < b_a` aligned at a finer
grid `b ≥ a`, `x+θ` occupied below `P` (IH at `P`) ⇒ `y+θ` occupied.
This is `occupancy_of_prefix_suffix`. -/
theorem suffix_occupancy {P x y θ : ℚ} {N a b c : ℕ} (ih : IH P) (n2 : 2≤N)
    (nx : (N:ℚ)≤x) (ny : (N:ℚ)≤y) (xt : x<(N:ℚ)+1) (yt : y<(N:ℚ)+1)
    (credit : PrefixCredit N x y a c) (ab : a≤b) (gθ : EnxLimit.Grid θ b)
    (θ0 : 0<θ) (θs : θ<bit a) (f : IsFusible (x+θ)) (fp : x+θ<P) :
    IsFusible (y+θ) :=
  occupancy_of_prefix_suffix ih n2 nx ny xt yt credit ab gθ θ0 θs f fp

/-- (`θ > 0`): with `F = V-u+θ` occupied below `P` and the
prefix credit (zero surplus) from `V-u` to `V-τ` on grid `H` inside one
integer band `[N,N+1)`, `N ≥ 2`, the competing arm `F* = V-τ+θ` is occupied.
The prefix credit itself stays a hypothesis. -/
theorem competing_arm_occupied {P V u τ θ : ℚ} {N H b c : ℕ} (ih : IH P) (n2 : 2≤N)
    (nx : (N:ℚ)≤V-u) (ny : (N:ℚ)≤V-τ) (xt : V-u<(N:ℚ)+1) (yt : V-τ<(N:ℚ)+1)
    (credit : PrefixCredit N (V-u) (V-τ) H c) (Hb : H≤b) (gθ : EnxLimit.Grid θ b)
    (θ0 : 0<θ) (θu : θ<bit H) (fF : IsFusible (V-u+θ)) (FP : V-u+θ<P) :
    IsFusible (V-τ+θ) :=
  occupancy_of_prefix_suffix ih n2 nx ny xt yt credit Hb gθ θ0 θu fF FP

/-- An infinite point is a limit: rank one already excludes the empty
successor gap. -/
theorem limit_of_infiniteLeftRank {V : ℚ} (r : InfiniteLeftRank V) : Limit V := by
  refine ⟨r 0,by linarith [infinite_left_rank_ge_two r],?_⟩
  rintro ⟨p,fp,e⟩
  obtain ⟨z,lo,hi,fz⟩ := (r 1).2 p (by rw [e]; linarith [gapOf_pos p])
  exact (succ_eq fp).2 z fz ⟨lo,by rw [e] at hi; unfold gapOf at hi; exact hi⟩

/-- An infinite V on grid k has V − b_k occupied by limit_sub_grid. -/
theorem infinite_sub_tick {V : ℚ} {k : ℕ} (r : InfiniteLeftRank V) (g : EnxLimit.Grid V k) :
    IsFusible (V-bit k) := by
  have lim := limit_of_infiniteLeftRank r
  exact limit_sub_grid lim.1 lim.2.1 lim.2.2 g

/-! ## root price -/

/-- The bottom reference `R₀ = v+1-b_M`,
`M = h(v)+1+n`, over an occupied positive `v` is a pure cell `C(base R₀, idx R₀)`
on a base at least `v-2g_v`, of precision at least `M`
(`bottom_ref_head`; note `2 g_v = b_{h(v)}`). -/
theorem bottom_reference_pure {v : ℚ} (fv : IsFusible v) (v0 : 0<v) (n : ℕ) :
    v+1-bit (hmax v+n+1) = cellR (base (v+1-bit (hmax v+n+1))) (idx (v+1-bit (hmax v+n+1))) ∧
      v-2*gapOf v≤base (v+1-bit (hmax v+n+1)) ∧
      hmax v+n+1≤hmax (base (v+1-bit (hmax v+n+1)))+idx (v+1-bit (hmax v+n+1))+1 := by
  have h := bottom_ref_head fv v0 n
  dsimp only at h
  obtain ⟨e,lb,prec⟩ := h
  refine ⟨e,?_,prec⟩
  have two : 2*gapOf v=1/2^(hmax v) := by unfold gapOf; rw [pow_succ]; field_simp
  rw [two]
  exact lb

/-- ("its base is at least 2"): for occupied `v > 2` the
base of the bottom reference is at least 2, since `v - b_{h(v)} ≥ 2` on the
grid of `v`. -/
theorem bottom_reference_base_ge_two {v : ℚ} (fv : IsFusible v) (v2 : 2<v) (n : ℕ) :
    2≤base (v+1-bit (hmax v+n+1)) := by
  have lb := (bottom_reference_pure fv (by linarith) n).2.1
  have g2 : EnxLimit.Grid (2:ℚ) (hmax v) := gUp ⟨2,by norm_num⟩ (Nat.zero_le _)
  have step := gStep g2 (Splits.gridF fv le_rfl) v2
  have two : 2*gapOf v=1/2^(hmax v) := by unfold gapOf; rw [pow_succ]; field_simp
  linarith

/-- ("in particular R is infinite"): for occupied `v > 2` the
bottom reference has infinite left rank (stage one at a pure edge on a base
at least one). -/
theorem bottom_reference_infinite {v : ℚ} (fv : IsFusible v) (v2 : 2<v) (n : ℕ) :
    InfiniteLeftRank (v+1-bit (hmax v+n+1)) := by
  have hp := bottom_reference_pure fv (by linarith) n
  have b2 := bottom_reference_base_ge_two fv v2 n
  set r := v+1-bit (hmax v+n+1) with hr
  have bl := Theorem6.bit_le (Nat.zero_le (hmax v+n+1))
  have b0 : bit 0=(1:ℚ) := by norm_num [bit]
  have fb : IsFusible (base r) := (base_spec (by linarith : (1:ℚ)≤r)).1
  have st := orderedOmegaDerivative_bottom omegaBaseOne (idx r) fb (by
    change (1:ℚ)≤base r; linarith)
  have edge : Theorem6.edge (base r) (idx r)=cellR (base r) (idx r) := by
    unfold Theorem6.edge cellR Theorem6.S; ring
  rw [edge,←hp.1] at st
  exact st.infinite

/-- A pure edge
`C(y,n) < P` bounds, under IH at `P`, the height of every occupied `W` with
`2 ≤ W ≤ C(y,n)` on its precision grid `G_{h(y)+n+1}`. -/
theorem pure_edge_grid_price {P W y : ℚ} (ih : IH P) (fy : IsFusible y) (n : ℕ)
    (fw : IsFusible W) (w₂ : 2≤W) (wle : W≤cellR y n) (rP : cellR y n<P)
    (grid : EnxLimit.Grid W (hmax y+n+1)) : hmax W≤hmax (cellR y n) :=
  (pure_grid_price ih fy n fw w₂ wle rP grid).1

/-- Under IH
at `P`, the bottom reference `R₀ = v+1-b_M < P` (`M = h(v)+1+n`, `v > 0`
occupied) bounds the height of every occupied `W ∈ [2,R₀]` on `G_M`, for
instance `W = 3-b_M` when `v ≥ 2`. -/
theorem bottom_reference_grid_price {P v W : ℚ} (n : ℕ) (ih : IH P) (fv : IsFusible v)
    (v0 : 0<v) (rP : v+1-bit (hmax v+n+1)<P) (fw : IsFusible W) (w₂ : 2≤W)
    (wr : W≤v+1-bit (hmax v+n+1)) (grid : EnxLimit.Grid W (hmax v+n+1)) :
    hmax W≤hmax (v+1-bit (hmax v+n+1)) := by
  obtain ⟨e,-,prec⟩ := bottom_reference_pure fv v0 n
  set r := v+1-bit (hmax v+n+1) with hr
  have fb : IsFusible (base r) := (base_spec (by linarith : (1:ℚ)≤r)).1
  have price := pure_edge_grid_price ih fb (idx r) fw w₂ (wr.trans e.le)
    (lt_of_eq_of_lt e.symm rP) (gUp grid prec)
  rwa [←e] at price

end
end FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.stage_transfer
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.stage_transfer_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.stage_transfer_window
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.stage_transfer_dominates
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.suffix_occupancy
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.competing_arm_occupied
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.limit_of_infiniteLeftRank
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.infinite_sub_tick
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.bottom_reference_pure
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.bottom_reference_base_ge_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.bottom_reference_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.pure_edge_grid_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.StageTransfer.bottom_reference_grid_price
