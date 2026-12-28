module

public import Joined.Location.LocalRankLaw
public import Joined.Location.RankMeanOrder

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The conditional mean of a shifted test is nonincreasing in the
number of labels on the lower side of the cut. -/
theorem shifted_rank_mean_antitone {m N d : ℕ} (g : Test (m+N))
    (hg : ShiftedTest (d := d) g)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ d)
    (hma : b ≤ m) (hNa : d-a ≤ N) :
    expectation ((slice (m+N) d).filter (fun X => prefixCount m X = b)) g ≤
      expectation ((slice (m+N) d).filter (fun X => prefixCount m X = a)) g := by
  let E (t : ℕ) := expectation ((slice (m+N) d).filter (fun X => prefixCount m X = t)) g
  change E b ≤ E a
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hab
  induction u with
  | zero => exact le_rfl
  | succ u ih =>
    have hnext : E (a+u+1) ≤ E (a+u) := by
      let k := a+u
      let l := d-(k+1)
      have hkl : (k+1)+l = d := by dsimp [k,l]; omega
      have hkl' : k+(l+1) = d := by omega
      let A := initialSegment (m+N) m
      have hA : A.card = m := card_initialSegment (Nat.le_add_right _ _)
      have hA' : Aᶜ.card = N := by rw [card_compl,Fintype.card_fin,hA,Nat.add_sub_cancel_left]
      have hi : k+1 ≤ A.card := by dsimp [k]; omega
      have hj : l+1 ≤ Aᶜ.card := by dsimp [l,k]; omega
      let G (U : Row (m+N)) (V : Row (m+N)) := g (U ∪ V)
      have h := shifted_two_part_mean_step m k l hkl hi hj g hg
      dsimp only at h
      have hEq (u v : ℕ) (huv : u+v = d) :
          E u = smean A u (fun U => smean Aᶜ v (G U)) := by
        let P : Parameters := ⟨0,0,m+N,d⟩
        let B : Split P := ⟨m,u⟩
        have h := sum_rank B u v huv g
        have he : B.rank ((u:ℤ)-B.K) = (slice (m+N) d).filter (fun X => prefixCount m X = u) := by
          ext X
          simp only [Split.rank,Split.offset,mem_filter,B,P,sub_self,sub_eq_zero,Int.natCast_inj]
        have hc := rank_card B (Nat.le_add_right _ _) u v huv
        rw [he] at h hc
        simp only [B, P, Split.N, Nat.add_sub_cancel_left] at hc
        change ((slice (m+N) d).filter (fun X => prefixCount m X = u)).card = m.choose u*N.choose v at hc
        unfold E expectation
        rw [hc,h,sum_product]
        simp only [smean_eq, ← sum_div, div_div, hA, hA', Nat.cast_mul, mul_comm (m.choose u:ℝ)]
        rfl
      change E (k+1) ≤ E k
      rw [hEq (k+1) l hkl,hEq k (l+1) hkl']
      exact h
    change E (a+u+1) ≤ E a
    exact hnext.trans (ih (by omega) (by omega) (by omega))

end Window.Location
