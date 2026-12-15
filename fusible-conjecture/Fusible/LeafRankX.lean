-- `LeafRankX`: the leaf RankX of `Shifts`.
module

public import Fusible.Shifts

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rankx
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit Digits Ordered Point value)
open Integration
noncomputable section

/-- `2 − b_k` is occupied of height `2k+2` (same proof as the private
`singleton_height`, via `level_one_height`). -/
theorem two_sub_bit_height (k : ℕ) (kp : 0 < k) :
    IsFusible (2 - bit k) ∧ hmax (2 - bit k) = 2*k+2 := by
  have w : Digits [k] := ⟨by simp [Ordered], by simpa using kp⟩
  have eq : Point 1 [k] = 2 - bit k := by norm_num [Point, value]
  have f : IsFusible (Point 1 [k]) := (Theorem6.level_one_height w).1.mpr (by simp)
  have h := (Theorem6.level_one_height w).2.2 f
  exact ⟨eq ▸ f, by simpa [eq, Theorem6.endBit] using h⟩

/-- **RankX, exactly as stated in `Shifts`** ("X has rank σ−2", σ = H − l;
the rank is computed: "For E<l the finer tick at U makes X finite of exact rank
H−l−2"). U = X + b_l is exact omega below P of least depth E (`exactU`, `belowU`); X finite
forces E < l (`depths`); `earlier_exact_omega_finer_tick_rank` at m = l gives
X = U − b_l rank `h(U)+l−2E−3`, which is `H−l−2` by (5) `H+1 = h(U)+2(l−E)`. Its hypothesis
`2 < U` holds because U ≥ 2 (infinite rank) and U = 2 would give X = 2 − b_l of height 2l+2,
so H = 2l+3, contrary to the cap H ≤ 2l+2. -/
theorem rankX_proved : Shifts.RankX := by
  intro C n D l P v F g X V z nX
  have b := z.toBaseRow
  have fU : IsFusible (X + bit l) := (b.exactU.1 0).fusible
  obtain ⟨E, hE⟩ := least_exists fU
  obtain ⟨hgt, hiff⟩ := b.depths E hE
  have gU : EnxLimit.Grid (X + bit l) l := gAdd b.grid (gPow _ _ le_rfl)
  have El : E ≤ l := le_of_not_gt fun lt => hE.2 l lt gU
  have El' : E < l := lt_of_le_of_ne El fun e => nX (hiff.mpr e)
  have deep := b.deep
  have cap := b.cap
  have two : (2:ℚ) < X + bit l := by
    refine lt_of_le_of_ne (infinite_left_rank_ge_two b.exactU.1) fun e => ?_
    have lp : 0 < l := by omega
    have hx : X = 2 - bit l := by linarith
    have hh := (two_sub_bit_height l lp).2
    rw [← hx] at hh
    have := b.height
    omega
  obtain ⟨p, hp, -, pe⟩ :=
    earlier_exact_omega_finer_tick_rank b.failed.ih two b.belowU b.exactU hE El'
  have hX : X + bit l - bit l = X := by ring
  rw [hX] at hp
  have : hmax g - l - 2 = p := by omega
  rw [this]
  exact hp

#print axioms rankX_proved

/-! ## Consumer check: the leaf closes Shifts' Rigid slot with AlignWidth alone. -/

theorem rigid_of_align (align : AlignWidth) : Rigid := Shifts.rigid_proved align rankX_proved

#print axioms rigid_of_align

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_rankx
