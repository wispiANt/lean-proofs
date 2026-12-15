module

public import Fusible.ResidualEquivalence
public import Fusible.FirstKey

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- Round the smaller operand up and the larger down. The sum is fixed and
the two rounded operands are still fusible and at legal distance. -/
theorem inward_grid_split {P a b : ℚ} {k : ℕ} (s : Split P a b) (ab : a ≤ b)
    (hk : 1 ≤ k) (grid : EnxLimit.Grid (a+b) k) :
    ∃ x y, Split P x y ∧ EnxLimit.Grid x k ∧ EnxLimit.Grid y k ∧
      a ≤ x ∧ x < a+bit k ∧ b-bit k < y ∧ y ≤ b := by
  let D : ℚ := 2^k
  have Dp : 0 < D := by dsimp [D]; positivity
  let z : ℤ := ⌈a*D⌉
  let x : ℚ := z/D
  let y : ℚ := a+b-x
  have ax : a ≤ x := (le_div_iff₀ Dp).mpr (Int.le_ceil _)
  have xu : x < a+bit k := by
    apply (div_lt_iff₀ Dp).mpr
    change (⌈a*D⌉ : ℚ) < (a+1/D)*D
    rw [add_mul,one_div_mul_cancel Dp.ne']; exact Int.ceil_lt_add_one _
  have gx : EnxLimit.Grid x k := ⟨z,rfl⟩
  have gy : EnxLimit.Grid y k := gSub grid gx
  have yb : y ≤ b := by dsimp [y]; linarith
  have yl : b-bit k < y := by dsimp [y]; linarith
  have yp : 0 ≤ y := by
    by_contra! neg
    have step := gStep gy (u := y) (v := 0) ⟨0,by simp⟩ neg
    change y+bit k ≤ 0 at step
    linarith [s.right.nonneg]
  have fx := Shape.rounded s.left gx (s.left.nonneg.trans ax) (by change x-bit k<a; linarith)
    (by change a<x+bit k; linarith [bit_pos k])
  have fy := Shape.rounded s.right gy yp (by change y-bit k<b; linarith [bit_pos k])
    (by change b<y+bit k; linarith)
  have step : bit k ≤ 1/2 := Theorem6.bit_le hk
  have old := abs_lt.mp s.valid
  have leg : |x-y| < 1 := by rw [abs_lt]; constructor <;> linarith
  exact ⟨x,y,⟨fx,fy,leg,by dsimp [y]; linarith [s.value]⟩,gx,gy,ax,xu,yl,yb⟩

/-- An occupied positive point whose operand sum is on the k-grid has a legal
split entirely on that grid. This uses exact fusibility and no induction hypothesis. -/
theorem grid_split_iff {z : ℚ} {k : ℕ} (pos : 0 < z) (hk : 1 ≤ k)
    (grid : EnxLimit.Grid (2*z-1) k) : IsFusible z ↔
    ∃ a b, Split z a b ∧ EnxLimit.Grid a k ∧ EnxLimit.Grid b k := by
  constructor
  · intro f
    obtain ⟨a,b,s,ab,_⟩ := tallest' f pos
    have eq : a+b = 2*z-1 := by linarith [s.value]
    obtain ⟨x,y,split,gx,gy,_⟩ := inward_grid_split s ab hk (eq.symm ▸ grid)
    exact ⟨x,y,split,gx,gy⟩
  · rintro ⟨_,_,s,_,_⟩
    exact s.value ▸ IsFusible.fuse _ _ s.left s.right s.valid

/-- The reference height resolves the canonical anchor even at a strip bottom. -/
theorem ref_resolves_anchor {P v : ℚ} {n : ℕ} (iv : InIv v (S v) P n)
    (fr : IsFusible (ref P v n)) : hmax v+n+1 ≤ hmax (ref P v n) := by
  let k := hmax v+n
  have g := Splits.gridF iv.1 (m := k) (by dsimp [k]; omega)
  have window := iv.2.2.2.2
  have gap1 : gapOf v / 2^n = bit (k+1) := by dsimp [gapOf,bit,k]; rw [show hmax v+n+1=hmax v+1+n by omega,pow_add]; ring
  have gap2 : gapOf v / 2^(n+1) = bit (k+1)/2 := by rw [← gap1,pow_succ]; ring
  have sub : S v-v = gapOf v := by dsimp only [S]; ring
  rcases window with ⟨lo,hi⟩
  rw [sub,gap1] at lo
  rw [sub,gap2] at hi
  have eq : ref P v n = 2*P-1-v-2*gapOf v+bit (k+1) := by
    unfold ref partner; rw [sub,← gap1]; ring
  have small := Theorem6.bit_lt (Nat.lt_succ_self k)
  have gsum := gAdd g (gOne k)
  by_contra! bad
  have gr := Splits.gridF fr (m := k) (by dsimp [k]; omega)
  change v+gapOf v+1-bit (k+1) ≤ P at lo
  change P < v+gapOf v+1-bit (k+1)/2 at hi
  have step := gStep gr gsum (show ref P v n < v+1 by linarith)
  change ref P v n+bit k ≤ v+1 at step
  change bit (k+1) < bit k at small
  linarith only [lo,eq,small,step]

theorem window_parent_grid {P v : ℚ} {n : ℕ} (iv : InIv v (S v) P n)
    (fr : IsFusible (ref P v n)) : EnxLimit.Grid P (hmax (ref P v n)+1) := by
  let r := ref P v n
  let k := hmax r
  have am := ref_resolves_anchor iv fr
  have gc := gSub (gAdd (Splits.gridF iv.1 (m := k) (by dsimp [k,r]; omega))
    (gPow (hmax v) k (by dsimp [k,r]; omega))) (gPow (hmax v+(n+1)) k (by dsimp [k,r]; omega))
  rw [← Splits.two_gap v,← Splits.sj_c] at gc
  obtain ⟨_,eq⟩ := Theorem6.window_fusion (v := v) (q := P) (n := n)
    (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using iv.2.2.2.2.1)
    (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using iv.2.2.2.2.2)
  have gp := gFuse gc (Splits.gridF fr (m := k) le_rfl)
  change EnxLimit.Grid ((Splits.sj v (n+1)+r+1)/2) (k+1) at gp
  rw [eq] at gp
  exact gp

/-- At the grid of the reference gap, the conjecture tests an explicitly
specified midpoint above the parent. Its denominator is independent of h(P). -/
theorem midpoint_iff_excess {P v : ℚ} {n : ℕ} (iv : InIv v (S v) P n) (fP : IsFusible P)
    (fr : IsFusible (ref P v n)) :
    IsFusible (P+bit (hmax (ref P v n)+3)) ↔ hmax (ref P v n)+2 ≤ hmax P := by
  let r := ref P v n
  let k := hmax r
  have gp := window_parent_grid iv fr
  change EnxLimit.Grid P (k+1) at gp
  change IsFusible (P+bit (k+3)) ↔ k+2 ≤ hmax P
  constructor
  · intro occ
    by_contra! bad
    have small : bit (k+3) < gapOf P := Theorem6.bit_lt (by omega : hmax P+1 < k+3)
    exact (succ_eq fP).2 _ occ ⟨lt_add_of_pos_right _ (bit_pos _),add_lt_add_right small _⟩
  · intro big
    have gap : gapOf P ≤ bit (k+3) := Theorem6.bit_le (by omega : k+3 ≤ hmax P+1)
    apply Shape.rounded (s := k+3) (g := S P) (succ_eq fP).1
      (gAdd (gUp gp (by omega)) (gPow _ _ le_rfl)) (by linarith [fP.nonneg,bit_pos (k+3)])
    · change P+bit (k+3)-bit (k+3)<P+gapOf P; linarith [gapOf_pos P]
    · change P+gapOf P<P+bit (k+3)+bit (k+3); linarith [bit_pos (k+3)]

/-- The exact grid-limited alternative to a height failure, with both operands
in the open interval of length one below the explicit test point. -/
def MidpointPair (P r : ℚ) : Prop :=
  let k := hmax r+2
  let z := P+bit (k+1)
  ∃ a b, Split z a b ∧ EnxLimit.Grid a k ∧ EnxLimit.Grid b k

theorem midpoint_pair_iff {P v : ℚ} {n : ℕ} (iv : InIv v (S v) P n)
    (fp : IsFusible P) (fr : IsFusible (ref P v n)) :
    MidpointPair P (ref P v n) ↔ hmax (ref P v n)+2 ≤ hmax P := by
  let k := hmax (ref P v n)+2
  have gp := window_parent_grid iv fr
  have gP := gUp gp (show hmax (ref P v n)+1 ≤ k by dsimp [k]; omega)
  have gr := gSub (gAdd (gAdd gP gP) (gPow k k le_rfl)) (gOne k)
  have eq : P+P+1/2^k-1 = 2*(P+bit (k+1))-1 := by rw [Theorem6.bit_succ]; unfold bit; ring
  rw [eq] at gr
  have zp : 0 < P+bit (k+1) := by linarith [fp.nonneg,bit_pos (k+1)]
  exact (grid_split_iff zp (by dsimp [k]; omega : 1 ≤ k) gr).symm.trans (midpoint_iff_excess iv fp fr)

/-- The only parents tested are nonintegral-base limits with a base above two.
Each individual test concerns a finite grid known from smaller arguments. -/
def MidpointExclusion : Prop := ∀ (P v : ℚ) (n : ℕ), Limit P → 2 < v →
  (¬ ∃ m : ℕ, v=m) → InIv v (S v) P n → IH P → ¬ MidpointPair P (ref P v n)

theorem midpoint_exclusion_iff_catalog : MidpointExclusion ↔ PartnerMembership := by
  constructor
  · intro ex
    apply precision_iff_catalog.mp
    intro C P v F g n row ih att _ _ _ _
    have nonint : ¬ ∃ m : ℕ, v=m := by
      rintro ⟨m,em⟩
      have lo := row.cut.1
      have hi := row.cut.2
      rw [em] at lo hi
      have him : m<C := by exact_mod_cast hi
      have lom : C<m+1 := by exact_mod_cast (show (C:ℚ)<(m:ℚ)+1 by linarith)
      omega
    have none := ex P v n row.lim row.band nonint row.iv ih
    have eq := midpoint_pair_iff row.iv row.lim.1 (membership row.lim.1 row.iv ih)
    by_contra! bad
    exact none (eq.mpr (by omega))
  · intro cat P v n lim _ _ iv ih pair
    have all := good_of_tallest_residual (tallest_of_precision (precision_iff_catalog.mpr cat))
    have good := (all ⟨P,lim.1⟩ v (S v) n iv).2
    have excess := (midpoint_pair_iff iv lim.1 (membership lim.1 iv ih)).mp pair
    change hmax P=hmax (ref P v n)+1 at good
    omega

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.inward_grid_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.grid_split_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.ref_resolves_anchor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.midpoint_iff_excess
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.midpoint_exclusion_iff_catalog
