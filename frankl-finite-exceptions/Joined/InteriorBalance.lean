module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators
namespace WindowSlices

/-- Divide a total into sizes differing by at most one, with the first
remainder indices receiving one additional label. -/
def balancedPart (total blocks : ℕ) (i : Fin blocks) : ℕ :=
  total / blocks + if i.val < total % blocks then 1 else 0

theorem balanced_part_sum (total blocks : ℕ) (hb : 0 < blocks) :
    ∑ i : Fin blocks, balancedPart total blocks i = total := by
  unfold balancedPart
  rw [sum_add_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hR : total % blocks ≤ blocks := (Nat.mod_lt _ hb).le
  have hcard : ((univ : Finset (Fin blocks)).filter (fun i => i.val < total % blocks)).card =
      total % blocks := by
    let e := Fin.castLEEmb hR
    have he : (univ : Finset (Fin (total%blocks))).map e =
        (univ : Finset (Fin blocks)).filter (fun i => i.val < total % blocks) := by
      ext i
      simp only [mem_map,mem_univ,true_and,mem_filter]
      constructor
      · rintro ⟨j,rfl⟩
        exact j.isLt
      · intro hi
        exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    rw [← he,card_map,card_univ,Fintype.card_fin]
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hcard]
  exact Nat.div_add_mod total blocks

theorem balanced_part_approx (total b : ℕ) (i : Fin b) :
    b * balancedPart total b i ≤ total + b ∧ total ≤ b * balancedPart total b i + b := by
  have hb : 0 < b := i.pos
  have hm := Nat.mod_lt total hb
  have hd := Nat.div_add_mod total b
  unfold balancedPart
  split_ifs <;> rw [Nat.mul_add] <;> omega

/-- At large ranks each balanced section lies below the three-fifths bound
and has a sampling fraction comparable to that of its original slice. -/
theorem balanced_slice_fractions {m k b : ℕ} (hlarge : 20*b ≤ k)
    (hhalf : k+k ≤ m) (i : Fin b) :
    let r := balancedPart k b i
    let d := balancedPart m b i
    0 < r ∧ r < d ∧ (r : ℝ)/d ≤ 3/5 ∧
      ((k : ℝ)/m)/3 ≤ (r : ℝ)/d ∧ (r : ℝ)/d ≤ 2*((k : ℝ)/m) := by
  dsimp only
  let r := balancedPart k b i
  let d := balancedPart m b i
  have hb : 0 < b := i.pos
  obtain ⟨hr₁,hr₂⟩ := balanced_part_approx k b i
  obtain ⟨hd₁,hd₂⟩ := balanced_part_approx m b i
  change b*r ≤ k+b at hr₁
  change k ≤ b*r+b at hr₂
  change b*d ≤ m+b at hd₁
  change m ≤ b*d+b at hd₂
  have h5 : 5*r ≤ 3*d := by
    have hh : b * (5*r) ≤ b * (3*d) := by
      rw [← mul_left_comm 5 b r, ← mul_left_comm 3 b d]
      omega
    exact Nat.le_of_mul_le_mul_left hh hb
  have hpos : 0 < r := by
    by_contra! h
    have hrz : r = 0 := by omega
    change k ≤ b*r + b at hr₂
    rw [hrz,mul_zero,zero_add] at hr₂
    omega
  have hlt : r < d := by omega
  change 0 < r ∧ r < d ∧ (r : ℝ)/d ≤ 3/5 ∧
    ((k : ℝ)/m)/3 ≤ (r : ℝ)/d ∧ (r : ℝ)/d ≤ 2*((k : ℝ)/m)
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hpos.trans hlt)
  refine ⟨hpos,hlt,?_,?_,?_⟩
  · rw [div_le_iff₀ hdR]
    have h : 5*(r : ℝ) ≤ 3*(d : ℝ) := by exact_mod_cast h5
    linarith
  · have h₁ : (k : ℝ) ≤ 2*(b*r : ℕ) := by exact_mod_cast (show k ≤ 2*(b*r) by omega)
    have h₂ : 2*(b*d : ℕ) ≤ 3*(m : ℝ) := by exact_mod_cast (show 2*(b*d) ≤ 3*m by omega)
    push_cast at h₁ h₂
    have hden : 0 < (m : ℝ)*3 := mul_pos hmR (by norm_num)
    rw [div_div,div_le_div_iff₀ hden hdR]
    apply le_of_mul_le_mul_left _ hbR
    calc
      _ = (k : ℝ) * (b*d) := by ring
      _ ≤ (2*(b*r)) * (b*d) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = (b*r) * (2*(b*d)) := by ring
      _ ≤ (b*r) * (3*m) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  · have h₁ : 5*(b*r : ℕ) ≤ 6*(k : ℝ) := by exact_mod_cast (show 5*(b*r) ≤ 6*k by omega)
    have h₂ : 3*(m : ℝ) ≤ 4*(b*d : ℕ) := by exact_mod_cast (show 3*m ≤ 4*(b*d) by omega)
    push_cast at h₁ h₂
    rw [← mul_div_assoc,div_le_div_iff₀ hdR hmR]
    have h : 5*(b*r : ℝ)*m ≤ (b*d)*(2*k)*5 := by
      calc
        _ ≤ (6*(k : ℝ))*m := mul_le_mul_of_nonneg_right h₁ hmR.le
        _ = (2*(k : ℝ))*(3*m) := by ring
        _ ≤ (2*(k : ℝ))*(4*(b*d)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ ≤ _ := by nlinarith only [show 0 ≤ (k:ℝ)*(b*d) by positivity]
    apply le_of_mul_le_mul_left _ (show 0 < 5*(b:ℝ) by positivity)
    convert h using 1 <;> ring

noncomputable def balancedLayout (m b : ℕ) (hb : 0 < b) :
    (Σ i : Fin b, Fin (balancedPart m b i)) ≃ Fin m :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sigma,Fintype.card_fin]; simp [balanced_part_sum m b hb])

/-- A deterministic balanced layout. Uniform relabelings give the block
law used for the random-partition argument. -/
noncomputable def balancedBlock (m b : ℕ) (hb : 0 < b) (i : Fin b) : Finset (Fin m) :=
  univ.map ((Function.Embedding.sigmaMk i).trans (balancedLayout m b hb).toEmbedding)

theorem balanced_block_card (m b : ℕ) (hb : 0 < b) (i : Fin b) :
    (balancedBlock m b hb i).card = balancedPart m b i := by
  simp [balancedBlock]

theorem balanced_blocks_disjoint (m b : ℕ) (hb : 0 < b) :
    Pairwise fun i j => Disjoint (balancedBlock m b hb i) (balancedBlock m b hb j) := by
  intro i j h
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨u,_,hu⟩ := mem_map.mp hx
  obtain ⟨v,_,hv⟩ := mem_map.mp hy
  exact h (congrArg Sigma.fst ((balancedLayout m b hb).injective (hu.trans hv.symm)))

theorem balanced_blocks_cover (m b : ℕ) (hb : 0 < b) :
    (univ : Finset (Fin b)).biUnion (balancedBlock m b hb) = univ := by
  classical
  ext x
  obtain ⟨⟨i,t⟩,hx⟩ := (balancedLayout m b hb).surjective x
  simp only [mem_univ,iff_true]
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨t,mem_univ _,hx⟩⟩

/-- The index of the unique balanced block containing a label. -/
noncomputable def balancedBlockIndex (m b : ℕ) (hb : 0 < b) (a : Fin m) : Fin b :=
  ((balancedLayout m b hb).symm a).1

theorem mem_balanced_block_iff {m b : ℕ} (hb : 0 < b) (a : Fin m) (i : Fin b) :
    a ∈ balancedBlock m b hb i ↔ balancedBlockIndex m b hb a = i := by
  classical
  unfold balancedBlock balancedBlockIndex
  constructor
  · intro ha
    obtain ⟨t,_,ht⟩ := mem_map.mp ha
    have h : (balancedLayout m b hb) ⟨i,t⟩ = a := ht
    rw [← h,Equiv.symm_apply_apply]
  · intro ha
    cases he : (balancedLayout m b hb).symm a with
    | mk j t =>
      rw [he] at ha
      change j = i at ha
      subst i
      exact mem_map.mpr ⟨t,mem_univ _,by
        change (balancedLayout m b hb) ⟨j,t⟩ = a
        rw [← he,Equiv.apply_symm_apply]⟩

/-- The covariance scales of all active blocks are uniformly controlled by
the parent sampling fraction. -/
theorem balanced_covariance_scale {m k b : ℕ} (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m) :
    (∏ i : Fin b, (balancedPart k b i : ℝ) *
      ((balancedPart m b i : ℝ) - balancedPart k b i) /
        ((balancedPart m b i : ℝ) * ((balancedPart m b i : ℝ)-1))) ≤
      (2 * ((k : ℝ)/m))^b := by
  have he : (∏ _ : Fin b, (2 * ((k : ℝ)/m))) = (2*((k : ℝ)/m))^b := by simp
  rw [← he]
  apply Finset.prod_le_prod₀
  · intro i _
    obtain ⟨hr,hd,_,_,_⟩ := balanced_slice_fractions hlarge hhalf i
    have h₁ : 0 < ((balancedPart m b i : ℕ) : ℝ) - 1 := by
      have hR : (1 : ℝ) < balancedPart m b i := by exact_mod_cast (show 1 < _ by omega)
      linarith
    have h₂ : 0 ≤ (balancedPart m b i : ℝ) - balancedPart k b i :=
      sub_nonneg.mpr (by exact_mod_cast hd.le)
    exact div_nonneg (mul_nonneg (by positivity) h₂) (mul_nonneg (by positivity) h₁.le)
  · intro i _
    obtain ⟨hr,hd,_,_,h⟩ := balanced_slice_fractions hlarge hhalf i
    let r : ℝ := (balancedPart k b i : ℕ)
    let d : ℝ := (balancedPart m b i : ℕ)
    have hr₁ : 1 ≤ r := by
      unfold r
      exact_mod_cast (Nat.succ_le_of_lt hr)
    have hd₁ : 1 < d := by
      unfold d
      exact_mod_cast (show 1 < balancedPart m b i by omega)
    have hdp : 0 < d := by linarith
    have hden : 0 < d*(d-1) := mul_pos hdp (by linarith)
    change r*(d-r)/(d*(d-1)) ≤ _
    apply le_trans _ h
    rw [div_le_iff₀ hden]
    have he : r/d * (d*(d-1)) = r*(d-1) := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

end WindowSlices
