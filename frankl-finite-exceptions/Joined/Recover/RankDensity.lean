module

public import Joined.Recover.BarrierDeviation
public import Joined.Recover.RankSplit

@[expose] public section

open Finset

namespace Window.Recover

open Classical in
private theorem density_as_expectation {Ω : Type*} (S : Finset Ω) (P : Ω → Prop)
    [DecidablePred P] :
    density S P = expectation S (fun x => if P x then 1 else 0) := by
  unfold density expectation
  rw [← sum_filter]
  simp

/-- A union of events on the two sides bounds the conditional probability
of a rank event by the sum of its two slice probabilities. -/
theorem rank_density_two_sides {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (hd : k+l=a.d) (P : Row a.n → Prop)
    (P₁ : Row b.m → Prop) (P₂ : Row b.N → Prop)
    [DecidablePred P] [DecidablePred P₁] [DecidablePred P₂]
    (h : ∀ A ∈ slice b.m k, ∀ B ∈ slice b.N l,
      P (splitRow hm A B) → P₁ A ∨ P₂ B) :
    density (b.rank ((k : ℤ)-b.K)) P ≤ density (slice b.m k) P₁ + density (slice b.N l) P₂ := by
  classical
  rw [density_as_expectation,density_as_expectation,density_as_expectation]
  unfold expectation
  rw [rank_local_sum b hm k l hd, rank_card b hm k l hd]
  let C₁ := (b.m.choose k : ℝ)
  let C₂ := (b.N.choose l : ℝ)
  have hc₁ : ((slice b.m k).card : ℝ) = C₁ := by simp [C₁,slice]
  have hc₂ : ((slice b.N l).card : ℝ) = C₂ := by simp [C₂,slice]
  rw [hc₁,hc₂,Nat.cast_mul]
  let f (A : Row b.m) : ℝ := if P₁ A then 1 else 0
  let g (B : Row b.N) : ℝ := if P₂ B then 1 else 0
  change _ / (C₁*C₂) ≤ (∑ A ∈ slice b.m k, f A)/C₁ + (∑ B ∈ slice b.N l, g B)/C₂
  have hf : 0 ≤ ∑ A ∈ slice b.m k, f A := sum_nonneg fun A _ => by unfold f; split_ifs <;> norm_num
  have hg : 0 ≤ ∑ B ∈ slice b.N l, g B := sum_nonneg fun B _ => by unfold g; split_ifs <;> norm_num
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  by_cases hzero : C₁*C₂=0
  · rw [hzero,div_zero]
    exact add_nonneg (div_nonneg hf hC₁) (div_nonneg hg hC₂)
  · have hC₁p : 0 < C₁ := lt_of_le_of_ne hC₁ (fun h => hzero (by simp [← h]))
    have hC₂p : 0 < C₂ := lt_of_le_of_ne hC₂ (fun h => hzero (by simp [← h]))
    rw [div_le_iff₀ (mul_pos hC₁p hC₂p)]
    calc
      _ ≤ ∑ A ∈ slice b.m k, ∑ B ∈ slice b.N l, (f A+g B) := by
        refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
        by_cases hP : P (splitRow hm A B)
        · rcases h A hA B hB hP with h₁ | h₂
          · simp [f,g,hP,h₁]; split_ifs <;> norm_num
          · simp [f,g,hP,h₂]; split_ifs <;> norm_num
        · simp [f,g,hP]; split_ifs <;> norm_num
      _ = C₂*(∑ A ∈ slice b.m k, f A)+C₁*(∑ B ∈ slice b.N l, g B) := by
        simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hc₁,hc₂]
      _ = _ := by field_simp [hC₁p.ne',hC₂p.ne']

/-- On each part the residual process is exactly its centered local
prefix count. -/
theorem split_prefix_noise (a : Parameters) (J k l v : ℕ)
    (hm : width a J ≤ a.n)
    (A : Row (width a J)) (B : Row (a.n-width a J))
    (hA : A.card=k) (hk : k+l=a.d) :
    prefixNoise a (splitRow hm A B) J v =
      if v ≤ width a J then centeredCount k v A else centeredCount l (v-width a J) B := by
  have hCut := split_prefix_left hm A B (show width a J ≤ width a J from le_rfl)
  have hFull : prefixCount (width a J) A = A.card := by
    unfold prefixCount
    have hAll : initialSegment (width a J) (width a J) = univ := by
      ext x
      simp only [mem_initialSegment,mem_univ,iff_true]
      exact x.isLt
    rw [hAll,inter_univ]
  dsimp only [prefixNoise]
  rw [hCut,hFull,hA]
  by_cases hv : v ≤ width a J
  · rw [ite_eq_left hv,ite_eq_left hv,split_prefix_left hm A B hv]
    rfl
  · have hmv : width a J ≤ v := by omega
    rw [ite_eq_right hv,ite_eq_right hv,split_prefix_right hm A B hmv]
    have hkl : (a.d : ℝ)-k=l := by
      have hSum : (k : ℝ)+l=a.d := by exact_mod_cast hk
      linarith only [hSum]
    unfold centeredCount
    push_cast [Nat.cast_sub hmv]
    rw [hkl,hA]
    ring

end Window.Recover
