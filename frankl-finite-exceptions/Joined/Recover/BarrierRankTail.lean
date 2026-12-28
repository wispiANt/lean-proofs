module

public import Joined.PartialCounts
public import Joined.Recover.RankDensity

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 1100000 in
/-- The barrier tail within one rank, for offsets above the negative-rank
cutoff. Both probability estimates are the checked §2.3(a) bound. -/
theorem barrier_rank_tail (a : Parameters) (J k l : ℕ)
    (hr : 0 < a.r) (hm : 0 < width a J) (hn : width a J < a.n) (hJ : J ≤ a.d)
    (hk : k ≤ width a J) (hl : l ≤ a.n-width a J) (hd : k+l=a.d)
    (hpk : (k : ℝ)/width a J ≤ 6/(a.r : ℝ))
    (hpl : (l : ℝ)/(a.n-width a J : ℕ) ≤ 6/(a.r : ℝ))
    (hv : 0 < a.ϑ) (hv' : a.ϑ ≤ 1) {h : ℝ} (hh : 0 < h)
    (hα : 3*a.ϑ/4 ≤ (Split.pure a J).α) (hβ : 3*a.ϑ/4 ≤ (Split.pure a J).β)
    (hlow : -h/(2*a.ϑ) ≤ (k : ℝ)-J) :
    density ((Split.pure a J).rank ((k : ℤ)-J)) (fun X => h ≤ barrierHeight a J X) ≤
      8*Real.exp (-h/432) := by
  classical
  let b := Split.pure a J
  let θ := a.ϑ
  let F (n k : ℕ) (A : Row n) :=
    ∃ y : Fin (n+1), h/(2*θ)+(θ/2)*min y.val (n-y.val)/a.r ≤ |centeredCount k y.val A|
  have hθ : 0 < θ := hv
  have hF (n k : ℕ) (hk' : k ≤ n) (hpk' : (k : ℝ)/n ≤ 6/(a.r : ℝ)) :
      density (slice n k) (F n k) ≤ 4*Real.exp (-h/432) := by
    have hcount := (WindowSlices.partial_counts n k a.r hk' hr hpk').1 (θ/2) (h/(2*θ))
      (by dsimp [θ]; positivity) (by dsimp [θ]; linarith) (by dsimp [θ]; positivity)
    change density (slice n k) (F n k) ≤ _ at hcount
    have he : -(1/108 : ℝ)*(θ/2)*(h/(2*θ)) = -h/432 := by
      field_simp [hθ.ne']
      norm_num
    rw [he] at hcount
    exact hcount
  have hR : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hM : b.m ≤ a.n := hn.le
  apply (rank_density_two_sides b hM k l hd (fun X => h ≤ barrierHeight a J X)
    (F b.m k) (F b.N l) ?_).trans
  · have hh₁ := hF b.m k hk hpk
    have hh₂ := hF b.N l hl hpl
    linarith only [hh₁,hh₂]
  · intro A hA B _ hX
    let X := splitRow hM A B
    have hAk := mem_slice.mp hA
    have hOff : prefixCount (width a J) X = k := by
      change prefixCount b.m (splitRow hM A B) = k
      rw [split_prefix_left hM A B le_rfl,prefixCount_full,hAk]
    obtain ⟨v,hvn,hvNoise⟩ := barrier_noise a X J hr hm hn hJ hv hh hα hβ
      (by rw [hOff]; exact hlow) hX
    have he := split_prefix_noise a J k l v hM A B hAk hd
    change prefixNoise a X J v = _ at he
    rw [he] at hvNoise
    by_cases hvm : v ≤ width a J
    · left
      let y : Fin (b.m+1) := ⟨v,by change v < width a J+1; omega⟩
      refine ⟨y,?_⟩
      rw [ite_eq_left hvm,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hvm)),neg_sub] at hvNoise
      have hmin : ((min v (b.m-v) : ℕ) : ℝ) ≤ (b.m : ℝ)-v := by
        have hvm' : v ≤ b.m := hvm
        rw [← Nat.cast_sub hvm']
        exact_mod_cast min_le_right v (b.m-v)
      have hprod := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin
        (show 0 ≤ θ/2 by positivity)) hR.le
      change h/(2*θ)+(θ/2)*(min v (b.m-v) : ℕ)/a.r ≤ _
      have heq : (θ/2)*((b.m : ℝ)-v)/a.r = θ*((width a J : ℝ)-v)/(2*a.r) := by
        change (θ/2)*((width a J : ℝ)-v)/a.r = _
        ring
      rw [heq] at hprod
      rw [neg_div] at hvNoise
      change centeredCount k v A ≤ -(h/(2*θ))-θ*((width a J : ℝ)-v)/(2*a.r) at hvNoise
      exact (by linarith only [hprod,hvNoise] :
        h/(2*θ)+(θ/2)*(min v (b.m-v) : ℕ)/a.r ≤ -centeredCount k v A).trans (neg_le_abs _)
    · right
      have hmv : width a J ≤ v := by omega
      have hN : v-width a J ≤ b.N := by change v-width a J ≤ a.n-width a J; omega
      let y : Fin (b.N+1) := ⟨v-width a J,by omega⟩
      refine ⟨y,?_⟩
      rw [ite_eq_right hvm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmv))] at hvNoise
      have hmin : ((min (v-width a J) (b.N-(v-width a J)) : ℕ) : ℝ) ≤ (v : ℝ)-width a J := by
        rw [← Nat.cast_sub hmv]
        exact_mod_cast min_le_left (v-width a J) (b.N-(v-width a J))
      have hprod := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin
        (show 0 ≤ θ/2 by positivity)) hR.le
      change h/(2*θ)+(θ/2)*(min (v-width a J) (b.N-(v-width a J)) : ℕ)/a.r ≤ _
      have heq : (θ/2)*((v : ℝ)-width a J)/a.r = θ*((v : ℝ)-width a J)/(2*a.r) := by ring
      rw [heq] at hprod
      rw [neg_div] at hvNoise
      change centeredCount l (v-width a J) B ≤ -(h/(2*θ))-θ*((v : ℝ)-width a J)/(2*a.r) at hvNoise
      exact (by linarith only [hprod,hvNoise] :
        h/(2*θ)+(θ/2)*(min (v-width a J) (b.N-(v-width a J)) : ℕ)/a.r ≤
          -centeredCount l (v-width a J) B).trans (neg_le_abs _)

end Window.Recover
