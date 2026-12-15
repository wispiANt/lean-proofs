module

public import Fusible.ExactOmegaHeight

@[expose] public section

/-!
# Leaf_reverse · reverse pair at the original attaining pair

Proves its `Reverse` exactly as stated there (α = 1, the reversed pair;
"Zero tail: reversing the roles at the actual sum").

* `prev_tick` is the full least-grid tick at an earlier exact-omega point (the e = l case,
  "allow equality at lower endpoints and use the preceding edge, dropping two, including the
  edge 2 of height 9"). It runs the recursion of
  `omega_exact_tail_height`, with the tick landing possibly on the window's lower edge,
  where `InIv` is closed.
* `reverse` builds the reversed pair `S Y`, `U - gapOf Y` with `Y = V - bit l`, checks its sum
  `2P-1` and legality, and caps its second arm by the original attainment
  `hmax (V - bit H) + 1 = hmax P`. IH is used only below P.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_reverse
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section
set_option maxHeartbeats 1200000

/-- The `Reverse` slot, verbatim (`Integration.Reverse` is this by `rfl`). -/
def Reverse : Prop := ∀ {P X V : ℚ} {l H E e : ℕ}, IH P →
  2 < X+bit l → X+bit l < P → ExactOmega (X+bit l) → LeastGrid (X+bit l) E → E ≤ l →
  2 < V → V < P → ExactOmega V → LeastGrid V e → e ≤ l → l+6 ≤ H →
  X+V = 2*P-1 → hmax (V-bit H)+1 = hmax P →
  H+1 = hmax (X+bit l)+2*(l-E) → hmax (V-bit H)+1 ≤ l+3*(H-l)

/-- A legal pair caps the parent: the max of the two arm heights is below `hmax q`. -/
theorem pair_cap {q a b : ℚ} (fa : IsFusible a) (fb : IsFusible b) (ab : |a-b|<1)
    (sum : (a+b+1)/2 = q) : max (hmax a) (hmax b)+1 ≤ hmax q := by
  have h := FusH.fuse a b _ _ (fusH_hmax fa) (fusH_hmax fb) ab
  rw [sum] at h
  exact le_hmax h

/-- The full least-grid tick to the left of an earlier exact-omega point above two is
occupied, two below in height. This is the ν(V) = l case. -/
theorem prev_tick {P : ℚ} (ih : IH P) : ∀ {x : ℚ} {d : ℕ},
    2<x → x<P → ExactOmega x → LeastGrid x d →
    IsFusible (x-bit d) ∧ hmax (x-bit d)+2 = hmax x := by
  suffices aux : ∀ x : {v : ℚ // IsFusible v}, ∀ d,
      2<x.val → x.val<P → ExactOmega x.val → LeastGrid x.val d →
      IsFusible (x.val-bit d) ∧ hmax (x.val-bit d)+2 = hmax x.val by
    intro x d x2 xP rank grid
    exact aux ⟨x,rank.1 0⟩ d x2 xP rank grid
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro d x2 xP rx gd
    by_cases bot : Theorem6.Bottom x.val
    · -- Bottom: x is the edge over one at a positive index; its tick is the previous edge.
      obtain ⟨v,n,fv,e⟩ := bot
      have one := bottom_one_of_exact_omega rx x2 fv e
      subst v
      have np : 0<n := by
        by_contra! small
        rw [show n=0 by omega,Theorem6.edge_zero] at e
        linarith
      obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
      have dd : d=3+(k+1) := by
        have ge := edge_one_grid (k+1) np
        rw [← e] at ge
        rcases lt_trichotomy d (3+(k+1)) with l|q|l
        · exact (ge.2 _ l gd.1).elim
        · exact q
        · exact (gd.2 _ l ge.1).elim
      subst d
      have prev : x.val-bit (3+(k+1)) = Theorem6.edge 1 k := by
        rw [e,edge_one_value,edge_one_value,show 3+(k+1)=(3+k)+1 by omega,Theorem6.bit_succ]
        ring
      have fp : IsFusible (Theorem6.edge 1 k) :=
        (Theorem6.edge_limit R2.one_fus (by norm_num) k).1
      have hx : hmax x.val = 2*(3+(k+1))+3 := by
        rw [e]; exact edge_one_height ih np (e ▸ xP) (e ▸ gd)
      refine ⟨prev ▸ fp,?_⟩
      rw [prev,hx]
      rcases Nat.eq_zero_or_pos k with k0|kp
      · subst k0
        rw [Theorem6.edge_zero,show (1:ℚ)+1=2 by norm_num,Theorem6.LemmaT.hmax_two]
      · have lt : Theorem6.edge 1 k<P := by
          rw [← prev]; linarith [bit_pos (3+(k+1))]
        rw [edge_one_height ih kp lt (edge_one_grid k kp)]
        omega
    -- Interior: one canonical step maps the tick to the reference's tick.
    have other : ¬Bottom x.val := by
      rintro ⟨v,w,n,iv,e⟩
      have eq : w=S v := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
      subst w
      exact bot ⟨v,n,iv.1,by simpa [Theorem6.edge,TheoremC.edge,S] using e⟩
    obtain ⟨v,n,fv,v1,lo,hi⟩ : ∃ v n, IsFusible v ∧ 1≤v ∧ Theorem6.edge v n<x.val ∧
        x.val<Theorem6.edge v (n+1) := ⟨_,_,strict_canonical_edges x2.le bot⟩
    let r := ref x.val v n
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have rlt : r<x.val := (descent_value iv).2.2.2.2
    obtain ⟨rr,r2⟩ := exact_omega_reference ih fv v1 lo hi xP.le rx
    have step := interior_grid_step x2.le other gd
    have gp : LeastGrid r (d-1) := by simpa only [T_eq iv] using step.2
    obtain ⟨rf,rh⟩ := rec ⟨r,rr.1 0⟩ rlt (d-1) r2 (rlt.trans xP) rr gp
    change IsFusible (r-bit (d-1)) at rf
    change hmax (r-bit (d-1))+2=hmax r at rh
    have head := (ih x.val x.property xP _ _ _ iv).2
    change hmax x.val=hmax r+1 at head
    obtain ⟨d',dd⟩ : ∃ d', d=d'+1 := ⟨d-1,by omega⟩
    subst dd
    have gx : EnxLimit.Grid x.val (d'+1) := gd.1
    have gr : EnxLimit.Grid r d' := by simpa using gp.1
    -- The window edge lies on the grid d'+1, so the tick stays in the closed window.
    have hd : hmax v+1+n<d' := by
      have geom := interior_deficit_geometry lo hi
      by_contra! le
      have g0 : EnxLimit.Grid (v+1) (hmax v+1+n) :=
        gAdd (Splits.gridF fv (by omega)) (gOne _)
      change 0<v+1-r ∧ v+1-r<bit (hmax v+1+n) ∧ _ at geom
      have st := gStep (gUp gr le) g0 (by linarith [geom.1] : r<v+1)
      change r+bit (hmax v+1+n)≤v+1 at st
      linarith [geom.2.1]
    have ge : EnxLimit.Grid (Theorem6.edge v n) (d'+1) := by
      rw [Theorem6.edge_eq]
      unfold Theorem6.Z
      rw [Splits.two_gap]
      exact gSub (gSub (gAdd (gAdd (Splits.gridF fv (by omega)) (gPow _ _ (by omega))) (gOne _))
        (gPow _ _ (by omega))) (gPow _ _ (by omega))
    have gap := gStep ge gx lo
    change Theorem6.edge v n+bit (d'+1)≤x.val at gap
    have yl : Theorem6.edge v n≤x.val-bit (d'+1) := by linarith
    have yh : x.val-bit (d'+1)<Theorem6.edge v (n+1) := by linarith [bit_pos (d'+1)]
    have ey : ref (x.val-bit (d'+1)) v n=r-bit d' := by
      have half : bit (d'+1)=bit d'/2 := Theorem6.bit_succ d'
      change ref (x.val-bit (d'+1)) v n=ref x.val v n-bit d'
      unfold ref partner
      rw [half]
      ring
    have rf' : IsFusible (ref (x.val-bit (d'+1)) v n) := by
      rw [ey]; simpa using rf
    have yf := Theorem6.inverse_window fv yl yh rf'
    have yp : x.val-bit (d'+1)<P := by linarith [bit_pos (d'+1)]
    have hh := (ih (x.val-bit (d'+1)) yf yp _ _ _ (Theorem6.iv_of_edges fv yl yh)).2
    change hmax (x.val-bit (d'+1))=hmax (ref (x.val-bit (d'+1)) v n)+1 at hh
    rw [ey] at hh
    simp only [Nat.add_sub_cancel] at rh
    refine ⟨yf,?_⟩
    omega

/-- The height of a fusible point is at least its least grid exponent plus two when it is
an earlier exact-omega point above two (finer-tick rank is a natural number). -/
theorem grid_le_height {P x : ℚ} {d : ℕ} (ih : IH P) (x2 : 2<x) (xP : x<P)
    (rank : ExactOmega x) (gd : LeastGrid x d) : d+2 ≤ hmax x := by
  obtain ⟨p,_,_,e⟩ := earlier_exact_omega_finer_tick_rank ih x2 xP rank gd (show d<d+1 by omega)
  omega

/-- The tick height at `bit l` for `e ≤ l`, both depth cases at once: the finer tick
(`ExactOmegaHeight`'s `earlier_exact_omega_one_tick_height`) for `e < l`, `prev_tick` for `e = l`. -/
theorem tick_height {P x : ℚ} {e l : ℕ} (ih : IH P) (x2 : 2<x) (xP : x<P)
    (rank : ExactOmega x) (gd : LeastGrid x e) (el : e ≤ l) :
    IsFusible (x-bit l) ∧ hmax (x-bit l)+2 = hmax x+2*(l-e) := by
  rcases el.lt_or_eq with lt|eq
  · exact earlier_exact_omega_one_tick_height ih x2 xP rank gd lt
  · subst eq
    obtain ⟨f,h⟩ := prev_tick ih x2 xP rank gd
    exact ⟨f,by omega⟩

/-- **Reverse pair**: the reversed pair at the
original attaining parent gives `p_U ≤ p_V`, i.e. `t ≤ l+3σ-1` with `t = hmax (V-bit H)`
and `σ = H-l`. -/
theorem reverse : Reverse := by
  intro P X V l H E e ih U2 UP eU gU El V2 VP eV gV el lH sum att price
  -- t = hmax F at the original arm F = V - bit H (finer tick, H > e).
  obtain ⟨-,tH⟩ := earlier_exact_omega_one_tick_height ih V2 VP eV gV (show e<H by omega)
  -- Y = V - w with w = bit l, both depth cases.
  obtain ⟨fY,hY⟩ := tick_height ih V2 VP eV gV el
  have Vlow := grid_le_height ih V2 VP eV gV
  -- Second arm U - gapOf Y, priced by U's finer tick (hmax Y + 1 > E).
  obtain ⟨fB,hB⟩ := earlier_exact_omega_one_tick_height ih U2 UP eU gU
    (show E<hmax (V-bit l)+1 by omega)
  -- First arm S Y = Y + gapOf Y, occupied and at most V.
  obtain ⟨fA,gapY⟩ := succ_eq fY
  have gk : (1:ℚ)/2^(hmax (V-bit l)+1) = bit (hmax (V-bit l)+1) := rfl
  rw [gk] at fA gapY
  have AV : V-bit l+bit (hmax (V-bit l)+1) ≤ V := by
    by_contra! big
    exact gapY V (eV.1 0) ⟨by linarith [bit_pos l],big⟩
  -- The pair sums to X + V = 2P - 1 and both arms lie in (P-1, P): it is legal.
  have Blt : (X+bit l)-bit (hmax (V-bit l)+1)<P := by linarith [bit_pos (hmax (V-bit l)+1)]
  have legal : |(V-bit l+bit (hmax (V-bit l)+1))-((X+bit l)-bit (hmax (V-bit l)+1))|<1 := by
    rw [abs_lt]; constructor <;> linarith
  have cap := pair_cap (q := P) fA fB legal (by linarith)
  have mB := le_max_right (hmax (V-bit l+bit (hmax (V-bit l)+1)))
    (hmax ((X+bit l)-bit (hmax (V-bit l)+1)))
  -- Height arithmetic: the cap on the second arm is exactly the bound.
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_reverse

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_reverse.pair_cap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_reverse.prev_tick
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_reverse.grid_le_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_reverse.tick_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_reverse.reverse
