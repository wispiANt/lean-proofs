module

public import EH26.BandRank

/-! At either scale two distinct labels share a bin with
conditional probability at most 2/t, also for a heavy atom. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {i t : Nat} {x y z : Point}

theorem between (hx : x ∈ P.xs) (hy : y ∈ P.xs) (hz : z ∈ P.xs)
    (xy : P.rank i x < P.rank i y) (l : P.rank i x ≤ P.rank i z) (h : P.rank i z ≤ P.rank i y) :
    score F i x z + 1 ≤ score F i y z := by
  have ne : ¬ F.Precedes i z x := fun w => Rat.not_lt.mpr l (P.strict_rank hz hx w)
  by_cases b : z = y
  · subst z
    have a : x ≠ y := by intro e; subst y; grind
    rw [self,score,if_neg ne,if_neg a]
    grind
  have zy : F.Precedes i z y := by
    rcases F.total (P.sub.subset hz) (P.sub.subset hy) b i with a|a
    · exact a
    exact False.elim (Rat.not_lt.mpr h (P.strict_rank hy hz a))
  rw [score,score,if_neg ne,if_pos zy]
  split <;> grind

noncomputable def tie (t i : Nat) (x y : Point) :=
  bit (x ≠ y ∧ P.bin t i x = P.bin t i y)

theorem tie_nn (t i : Nat) (x y : Point) : 0 ≤ P.tie t i x y := bit_nn _

theorem tie_bound (hx : x ∈ P.xs) (ht : 0 < t) (i : Nat) :
    (t:Rat) * P.avg (P.tie t i x) ≤ 2 := by
  let ys := P.xs.filter (fun z => decide (P.bin t i x = P.bin t i z))
  have hx' : x ∈ ys := List.mem_filter.mpr ⟨hx,decide_eq_true rfl⟩
  have ne : ys ≠ [] := List.ne_nil_of_mem hx'
  obtain ⟨a,ma,lo⟩ := Geo.maximum ys (fun y => -P.rank i y) ne
  obtain ⟨b,mb,hi⟩ := Geo.maximum ys (P.rank i) ne
  have ha := (List.mem_filter.mp ma).1
  have hb := (List.mem_filter.mp mb).1
  have l := (P.range ha ht i).2.1
  have h := (P.range hb ht i).2.2
  rw [← of_decide_eq_true (List.mem_filter.mp ma).2] at l
  rw [← of_decide_eq_true (List.mem_filter.mp mb).2] at h
  have low (y) (hy : y ∈ ys) : P.rank i a ≤ P.rank i y := by
    have := lo y hy; grind
  have bound : P.rank i a + P.avg (P.tie t i x) ≤ P.rank i b := by
    unfold rank
    rw [← P.add]
    apply P.mono
    intro z hz
    have ab : P.rank i a ≤ P.rank i b := low b mb
    unfold tie bit
    split
    · rename_i e
      have mz : z ∈ ys := List.mem_filter.mpr ⟨hz,decide_eq_true e.2⟩
      have strict : P.rank i a < P.rank i b := by
        have w := low x hx'
        have y := low z mz
        have p := hi x hx'
        have q := hi z mz
        rcases F.total (P.sub.subset hx) (P.sub.subset hz) e.1 i with r|r
        · have := P.strict_rank hx hz r; grind
        · have := P.strict_rank hz hx r; grind
      exact P.between ha hb hz strict (low z mz) (hi z mz)
    · rw [Rat.add_zero]
      by_cases a' : a = b
      · rw [a']; exact Rat.le_refl
      rcases F.total (P.sub.subset ha) (P.sub.subset hb) a' i with r|r
      · exact P.score_le ha hb r hz
      have := P.strict_rank hb ha r
      grind
  have := Rat.mul_le_mul_of_nonneg_left bound (Rat.natCast_nonneg (a:=t))
  grind

theorem ties (ht : 0 < t) (i : Nat) : (t:Rat) * P.double (P.tie t i) ≤ 2 := by
  rw [double,← P.scale]
  exact P.bound (fun _ hx => P.tie_bound hx ht i)

end EH26.Band.Posterior
