module

public import Joined.PartialCounts
public import Joined.Recover.NearbyNoise
public import Joined.Recover.RankDensity

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 1300000 in
/-- The nearby-zero probability within one positive rank, using the
short-prefix inequality of §2.3(b) on the two local populations. -/
theorem nearby_rank_tail (a : Parameters) (J k l Y : ℕ) (w : ℝ)
    (hr : 0 < a.r) (hm : 0 < width a J) (hn : width a J < a.n) (hJ : J ≤ a.d)
    (hk : k ≤ width a J) (hl : l ≤ a.n-width a J) (hd : k+l=a.d)
    (hpk : (k : ℝ)/width a J ≤ 6/(a.r : ℝ))
    (hpl : (l : ℝ)/(a.n-width a J : ℕ) ≤ 6/(a.r : ℝ))
    (hY : (a.r : ℝ)*(w/a.ϑ^2) ≤ Y)
    (hY₁ : 2*Y ≤ width a J) (hY₂ : 2*Y ≤ a.n-width a J)
    (hα : 0 ≤ (Split.pure a J).α) (hβ : 0 ≤ (Split.pure a J).β)
    (hz : J ≤ k) :
    let z := (k : ℝ)-J
    density ((Split.pure a J).rank ((k : ℤ)-J)) (nearbyClass a w J) ≤
      4*Real.exp (-(z/432)*min 1 (z*a.r/(4*Y))) := by
  classical
  dsimp only
  let b := Split.pure a J
  let z := (k : ℝ)-J
  let F (n k : ℕ) (A : Row n) := ∃ y : Fin (Y+1), z/2 ≤ |centeredCount k y.val A|
  have hzR : 0 ≤ z := by dsimp [z]; exact sub_nonneg.mpr (by exact_mod_cast hz)
  have hF (n k : ℕ) (hk' : k ≤ n) (hpk' : (k : ℝ)/n ≤ 6/(a.r : ℝ)) (hY' : 2*Y ≤ n) :
      density (slice n k) (F n k) ≤ 2*Real.exp (-(z/432)*min 1 (z*a.r/(4*Y))) := by
    have hh := (WindowSlices.partial_counts n k a.r hk' hr hpk').2 Y (z/2) hY' (by positivity)
    change density (slice n k) (F n k) ≤ _ at hh
    have he₁ : -(1/216 : ℝ)*(z/2) = -(z/432) := by ring
    have he₂ : (z/2)*a.r/(2*Y) = z*a.r/(4*Y) := by ring
    rwa [he₁,he₂] at hh
  have hM : b.m ≤ a.n := hn.le
  apply (rank_density_two_sides b hM k l hd (nearbyClass a w J)
    (fun A => F b.m k (reverseLocal A)) (F b.N l) ?_).trans
  · rw [reverse_local_density (n := b.m) (k := k) (F b.m k)]
    have hh₁ := hF b.m k hk hpk hY₁
    have hh₂ := hF b.N l hl hpl hY₂
    change _ ≤ 4*Real.exp (-(z/432)*min 1 (z*a.r/(4*Y)))
    linarith only [hh₁,hh₂]
  · intro A hA B _ hX
    let X := splitRow hM A B
    have hAk := mem_slice.mp hA
    have hOff : prefixCount (width a J) X = k := by
      change prefixCount b.m (splitRow hM A B) = k
      rw [split_prefix_left hM A B le_rfl,prefixCount_full,hAk]
    obtain ⟨v,hvn,hclose,hzero⟩ := nearby_zero_prefix a X J Y w hr hX hY
    have hclose' := abs_le.mp hclose
    have hL : width a J ≤ 2*v := by
      have hY : (2 : ℝ)*Y ≤ width a J := by exact_mod_cast hY₁
      exact_mod_cast (show (width a J : ℝ) ≤ 2*v by linarith only [hY,hclose'.1])
    have hR : 2*(v-width a J) ≤ a.n-width a J := by
      by_cases hh : width a J ≤ v
      · have h : (v-width a J : ℕ) ≤ Y := by
          exact_mod_cast (show ((v-width a J : ℕ) : ℝ) ≤ Y by rw [Nat.cast_sub hh]; exact hclose'.2)
        exact (Nat.mul_le_mul_left 2 h).trans hY₂
      · rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]
        exact Nat.zero_le _
    have hNoise := nearby_zero_noise a X J v hr hm hn hJ hα hβ
      (by rw [hOff]; exact hzR) hL hR hzero
    have he := split_prefix_noise a J k l v hM A B hAk hd
    change prefixNoise a X J v = _ at he
    rw [he,hOff] at hNoise
    by_cases hvm : v ≤ width a J
    · left
      have hy : width a J-v ≤ Y := by
        have h : (width a J : ℝ)-v ≤ Y := by linarith only [hclose'.1]
        exact_mod_cast (show ((width a J-v : ℕ) : ℝ) ≤ Y by rwa [Nat.cast_sub hvm])
      let y : Fin (Y+1) := ⟨width a J-v,by omega⟩
      refine ⟨y,?_⟩
      rw [ite_eq_left hvm] at hNoise
      change z/2 ≤ |centeredCount k (width a J-v) (reverseLocal A)|
      have hmb : 0 < b.m := hm
      have hvb : v ≤ b.m := hvm
      change z/2 ≤ |centeredCount k (b.m-v) (reverseLocal A)|
      rw [reverse_local_centered (n := b.m) hmb hAk (Nat.sub_le _ _),abs_neg,
        show b.m-(b.m-v)=v by omega]
      change centeredCount k v A ≤ -z/2 at hNoise
      rw [neg_div] at hNoise
      have hh := neg_le_neg hNoise
      rw [neg_neg] at hh
      exact hh.trans (neg_le_abs _)
    · right
      have hmv : width a J ≤ v := by omega
      have hy : v-width a J ≤ Y := by
        exact_mod_cast (show ((v-width a J : ℕ) : ℝ) ≤ Y by rw [Nat.cast_sub hmv]; exact hclose'.2)
      let y : Fin (Y+1) := ⟨v-width a J,by omega⟩
      refine ⟨y,?_⟩
      rw [ite_eq_right hvm] at hNoise
      change z/2 ≤ |centeredCount l (v-width a J) B|
      change centeredCount l (v-width a J) B ≤ -z/2 at hNoise
      rw [neg_div] at hNoise
      have hh := neg_le_neg hNoise
      rw [neg_neg] at hh
      exact hh.trans (neg_le_abs _)

end Window.Recover
