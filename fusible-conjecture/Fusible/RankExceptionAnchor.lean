module

public import Fusible.AllFiniteRankProfile

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

/-- The point one least-grid step to the right of an exception has every
finite left rank. At each strict image, the right anchor either stays in
the same window or lands on its upper edge. -/
theorem RankExceptionReach.right_anchor_all_ranks {i : ℕ} {x : ℚ}
    (reach : RankExceptionReach i x) (i2 : 2≤i) {a : ℕ}
    (grid : EnxLimit.Grid x a) (coarse : ¬EnxLimit.Grid x (a-1)) (n : ℕ) :
    HasLeftRank n (x+bit a) := by
  have step : ∃ k, EnxLimit.Grid x k ∧ ¬EnxLimit.Grid x (k-1) ∧
      HasLeftRank n (x+bit k) := by
    clear grid coarse
    induction reach with
    | seed =>
      let k := i-1
      have g2 (j : ℕ) : EnxLimit.Grid (2:ℚ) j := by
        simpa only [one_add_one_eq_two] using gAdd (gOne j) (gOne j)
      refine ⟨k,gSub (g2 k) (gPow k k le_rfl),?_,?_⟩
      · intro g
        have bad := gSub (g2 (k-1)) g
        have eq : (2:ℚ)-(2-bit (i-1))=bit ((k-1)+1) := by
          rw [show k-1+1=i-1 by dsimp [k]; omega]
          ring
        rw [eq] at bad
        exact not_grid_half _ bad
      · have rank2 := add_one_every_left_rank R2.one_fus (by norm_num : (1:ℚ)≤1) n
        convert rank2 using 1
        dsimp [k]
        ring
    | @image r q path edge rec =>
      obtain ⟨k,gr,nr,rank⟩ := rec
      obtain ⟨gq,nq⟩ := edge.exact_grid_step gr nr
      refine ⟨k+1,gq,by simpa using nq,?_⟩
      have baseGrid : EnxLimit.Grid (edge.base+1) edge.scale :=
        gAdd (gridF edge.occupied (by dsimp [StrictRankEdge.scale]; omega)) (gOne _)
      obtain ⟨ep,small,_⟩ := edge.deficit_bounds
      have fine : edge.scale<k := by
        by_contra! bad
        have width := gStep (gUp gr bad) baseGrid (by
          change 0<edge.base+1-r at ep
          linarith : r<edge.base+1)
        change edge.base+1-r<bit edge.scale at small
        change r+bit edge.scale≤edge.base+1 at width
        linarith
      have topGrid : EnxLimit.Grid (Theorem6.edge edge.base (edge.idx+1)) (k+1) := by
        have eq := Theorem6.edge_eq edge.base (edge.idx+1)
        rw [show hmax edge.base+1+(edge.idx+1)=edge.scale+1 by
          dsimp [StrictRankEdge.scale]; omega] at eq
        rw [eq]
        unfold Theorem6.Z
        rw [Cell.two_gapOf]
        exact gSub (gSub (gAdd (gAdd (gridF edge.occupied (by
          dsimp [StrictRankEdge.scale] at fine; omega))
          (gPow _ _ (by dsimp [StrictRankEdge.scale] at fine; omega))) (gOne _))
          (gPow _ _ (by dsimp [StrictRankEdge.scale] at fine; omega)))
          (gPow _ _ (by omega))
      have anchorLe := gStep gq topGrid edge.upper
      change q+bit (k+1)≤Theorem6.edge edge.base (edge.idx+1) at anchorLe
      rcases anchorLe.eq_or_lt with atTop|inside
      · by_contra! no
        have prior : edge.base+1<q := by
          obtain ⟨pos,small,eq⟩ := edge.deficit_bounds
          have width : bit edge.scale≤gapOf edge.base := Theorem6.bit_le (by
            dsimp [StrictRankEdge.scale]; omega)
          change edge.base+gapOf edge.base+1-q=(bit edge.scale+edge.deficit)/2 at eq
          linarith
        exact (finite_rank_not_bottom (by linarith [edge.one,bit_pos (k+1)] : 2≤q+bit (k+1))
          no) ⟨edge.base,edge.idx+1,edge.occupied,atTop⟩
      · have refAnchor : ref (q+bit (k+1)) edge.base edge.idx=r+bit k := by
          have re := edge.reference
          rw [bit_succ]
          unfold ref partner at re ⊢
          linarith
        apply rank_pull_reference edge.occupied n (edge.lower.trans ?_) inside
        · exact refAnchor.symm ▸ rank
        · linarith [bit_pos (k+1)]
  obtain ⟨k,gk,nk,rank⟩ := step
  have eq : k=a := by
    rcases lt_trichotomy k a with h|h|h
    · exact (coarse (gUp gk (by omega))).elim
    · exact h
    · exact (nk (gUp grid (by omega))).elim
  simpa only [eq] using rank

/-- An exceptional child of a finite-rank parent cannot have a limit mate
on its least grid. At the two possible edge positions, occupancy of the
translated mate forces the parent itself to have every finite rank. -/
theorem RankExceptionReach.no_limit_mate {i a n : ℕ} {q A U : ℚ}
    (reach : RankExceptionReach i A) (i2 : 2≤i) (ga : EnxLimit.Grid A a)
    (ng : ¬EnxLimit.Grid A (a-1)) (gu : EnxLimit.Grid U a) (lu : Limit U)
    (s : Split q A U) (q2 : 2≤q) (no : ¬HasLeftRank n q) : False := by
  have rank := reach.right_anchor_all_ranks i2 ga ng n
  have fs : IsFusible (U-bit a) := limit_sub_grid lu.1 lu.2.1 lu.2.2 gu
  have ft : IsFusible (U-bit (a+1)) := limit_sub_grid lu.1 lu.2.1 lu.2.2 (gUp gu (by omega))
  have ord := abs_lt.mp s.valid
  have pos := bit_pos a
  have anchor : (A+bit a + (U-bit a)+1)/2=q := by linarith [s.value]
  by_cases room : A-U+2*bit a<1
  · have valid : |A+bit a-(U-bit a)|<1 := by rw [abs_lt]; constructor <;> linarith
    exact no (anchor ▸ rank.fuse (j := 0) fs valid)
  have gd := gSub ga gu
  have gg := gPow a a le_rfl
  have g1 := gSub (gOne a) gg
  have g2 := gSub g1 gg
  have boundary : A-U=1-2*bit a ∨ A-U=1-bit a := by
    have lo : 1-bit a-bit a≤A-U := by linarith
    rcases lo.eq_or_lt with e|lt
    · exact Or.inl (by linarith)
    · have z := gStep g2 gd lt
      change 1-bit a-bit a+bit a≤A-U at z
      have le : 1-bit a≤A-U := by linarith
      rcases le.eq_or_lt with eq|gt
      · exact Or.inr eq.symm
      · have done := gStep g1 gd gt
        change 1-bit a+bit a≤A-U at done
        linarith
  have fq : IsFusible (q-1) := by
    rcases boundary with e|e
    · have eq : q-1=U-bit a := by linarith [s.value]
      exact eq.symm ▸ fs
    · have eq : q-1=U-bit (a+1) := by rw [bit_succ]; linarith [s.value]
      exact eq.symm ▸ ft
  exact no (by simpa using add_one_every_left_rank fq (by linarith : 1≤q-1) n)

/-- The even floor of a reflected split has no exceptional height credit
on its comparison grid, independently of the grid's precision. -/
theorem height_cap_with_grid_limit_mate {q A U : ℚ} {i a n : ℕ}
    (ih : IH q) (q2 : 2≤q) (a2 : 2≤A)
    (ga : EnxLimit.Grid A a) (gu : EnxLimit.Grid U a) (lu : Limit U)
    (s : Split q A U) (nq : ¬HasLeftRank n q) (na : ¬HasLeftRank (i+1) A) :
    hmax A≤a+i := by
  classical
  have Aqlt : A<q := by linarith [(abs_lt.mp s.valid).2,s.value]
  let ex : ∃ j, ¬HasLeftRank (j+1) A := ⟨i,na⟩
  let j := Nat.find ex
  have ji : j≤i := Nat.find_min' ex na
  have nj : ¬HasLeftRank (j+1) A := Nat.find_spec ex
  have rj : HasLeftRank j A := by
    by_cases zero : j=0
    · rw [zero]
      exact s.left
    · have least := Nat.find_min ex (show j-1<j by omega)
      simpa only [Nat.sub_add_cancel (show 1≤j by omega),not_not] using least
  obtain ⟨d,gd,nd⟩ := finite_rank_exact_denominator s.left a2 na
  have de : d+1≤a := by
    by_contra! larger
    exact nd (gUp ga (by omega))
  rcases earlier_finite_rank_height_or_exception ih A s.left (by linarith) Aqlt d gd nd rj nj with
    h|⟨h,j2,reach⟩
  · omega
  · by_contra! high
    have eq : d+1=a := by omega
    apply reach.no_limit_mate j2 (a := a) ga _ gu lu s q2 nq
    simpa only [←eq,Nat.add_sub_cancel] using nd

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RankExceptionReach.right_anchor_all_ranks
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.RankExceptionReach.no_limit_mate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.height_cap_with_grid_limit_mate
