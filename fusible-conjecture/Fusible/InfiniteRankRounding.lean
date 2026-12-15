module

public import Fusible.InfiniteLeftRank
public import Fusible.FineRankReflection

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- Rounding upwards to a dyadic grid preserves all finite left ranks,
without any hypothesis about canonical windows or smaller parents. -/
theorem infinite_rank_round_up_unconditional {x roof : ℚ} {k : ℕ}
    (rank : InfiniteLeftRank x) (grid : EnxLimit.Grid roof k)
    (le : x≤roof) (near : roof<x+bit k) : InfiniteLeftRank roof := by
  suffices all : ∀ s : {q : ℚ // IsFusible q}, InfiniteLeftRank s.val →
      ∀ {R : ℚ} {d : ℕ}, EnxLimit.Grid R d → s.val≤R → R<s.val+bit d → InfiniteLeftRank R by
    exact all ⟨x,rank 0⟩ rank grid le near
  intro s
  induction s using wellFounded_lt.induction with
  | h s smaller =>
    intro omegaS R d g sr closed
    have s2 := infinite_left_rank_ge_two omegaS
    have R2 := s2.trans sr
    have translate (f : IsFusible (R-1)) : InfiniteLeftRank R :=
      infinite_left_rank_iff_translate_or_split.mpr (Or.inl ⟨R2,f⟩)
    cases d with
    | zero =>
      apply translate
      exact half_step_coarse_saturation 0 (gUp (gSub g (gOne 0)) (by decide)) (by linarith)
    | succ k =>
      rcases infinite_left_rank_iff_translate_or_split.mp omegaS with ⟨_,f⟩|⟨a,b,split,marked⟩
      · apply translate
        apply Shape.rounded f (gSub g (gOne _)) (by linarith)
        · change R-1-bit (k+1)<s.val-1
          linarith
        · change s.val-1<R-1+bit (k+1)
          linarith [bit_pos (k+1)]
      · let D : ℚ := 2^k
        have dp : 0<D := by dsimp [D]; positivity
        let A : ℚ := (⌈a*D⌉:ℚ)/D
        have gridA : EnxLimit.Grid A k := ⟨⌈a*D⌉,rfl⟩
        have lowerA : a≤A := (le_div_iff₀ dp).mpr (Int.le_ceil _)
        have upperA : A<a+bit k := by
          apply (div_lt_iff₀ dp).mpr
          change (⌈a*D⌉ : ℚ)<(a+1/D)*D
          rw [add_mul,one_div_mul_cancel dp.ne']
          exact Int.ceil_lt_add_one _
        have aS : a<s.val := (split.operand (Or.inl rfl)).2
        have earlier : ∀ {v : ℚ} {j : ℕ}, EnxLimit.Grid v j → a≤v → v<a+bit j → InfiniteLeftRank v := smaller ⟨a,split.left⟩ aS marked
        have rankA : InfiniteLeftRank A := earlier gridA lowerA upperA
        have half := Theorem6.bit_succ k
        by_cases high : R≤A
        · rcases high.eq_or_lt with eq|gt
          · exact eq ▸ rankA
          · have step := gStep g (gUp gridA (Nat.le_succ _)) gt
            change R+bit (k+1)≤A at step
            exact earlier g (aS.le.trans sr) (by linarith)
        · let B := 2*R-1-A
          have pair : A+B=2*R-1 := by unfold B; ring
          by_cases top : R≤B
          · apply translate
            apply Shape.rounded split.left (gSub g (gOne _)) (by linarith)
            · change R-1-bit (k+1)<a
              linarith [(abs_lt.mp split.valid).1,split.value]
            · change a<R-1+bit (k+1)
              linarith [bit_pos (k+1)]
          · have gridB : EnxLimit.Grid B k := gSub (gSub (reflection_double_grid g) (gOne k)) gridA
            have blo : b-bit k<B := by linarith [split.value]
            have bhi : B<b+bit k := by linarith [split.value]
            have bpos : 0≤B := by
              by_contra! neg
              have step := gStep gridB (v := 0) ⟨0,by simp⟩ neg
              change B+bit k≤0 at step
              linarith [split.right.nonneg]
            have fB := Shape.rounded split.right gridB bpos
              (by change B-bit k<b; linarith) (by change b<B+bit k; linarith)
            exact rankA.fuse (q := R) (b := B) ⟨rankA 0,fB,by rw [abs_lt]; constructor <;> linarith,by linarith⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.infinite_rank_round_up_unconditional
