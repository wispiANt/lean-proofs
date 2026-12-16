module

public import OrdinaryDiversity.Moments
public import OrdinaryDiversity.LeafMixed
public import OrdinaryDiversity.MachineGrowth

@[expose] public section

open Finset Matrix
namespace FranklWang.Slice
noncomputable section

variable {α : Type} [DecidableEq α] [Fintype α] {k t j : ℕ}
variable {f : ℕ → Vec α k} {g : ℕ → Vec α t} {v : Vec α k} {w : Vec α t}
variable {a b H : ℝ}

theorem corr_avg_sum (fv : ∑ i ∈ range (k+1), f i = v) :
    ∑ i ∈ range (k+1), avg t (f i) = avg t v := by
  rw [← fv]
  simp only [avg,mulVec_sum,Finset.smul_sum]

private theorem omit_zero (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 k, f i = (∑ i ∈ range (k+1), f i) - f 0 := by
  rw [← add_sum_erase (range (k+1)) f (by simp : 0 ∈ range (k+1)),add_sub_cancel_left]
  congr 1
  ext i; simp; omega

theorem corr_vol (hf : ∀ i ≤ k, Level i (f i)) (fv : ∑ i ∈ range (k+1), f i = v)
    (hk : k ≤ Fintype.card α) (ha : ∑ A, v A = a * (Fintype.card α).choose k)
    (ha' : v ⬝ᵥ v = a * (Fintype.card α).choose k) :
    ∑ i ∈ Icc 1 k, weight f i = a-a^2 := by
  have h : (0:ℝ) < (Fintype.card α).choose k := by exact_mod_cast Nat.choose_pos hk
  rw [omit_zero,weights_sum hf fv,weight_zero hf fv hk,ha,ha',mul_div_cancel_right₀ _ h.ne']

theorem corr_mixed_zero (hk : k ≤ t) (ht : t ≤ Fintype.card α)
    (hf : ∀ i ≤ k, Level i (f i)) (fv : ∑ i ∈ range (k+1), f i = v)
    (hg : ∀ i ≤ t, Level i (g i)) (gw : ∑ i ∈ range (t+1), g i = w)
    (ha : ∑ A, v A = a * (Fintype.card α).choose k)
    (hb : ∑ B, w B = b * (Fintype.card α).choose t) :
    mixed (fun i => avg t (f i)) g 0 = a*b := by
  have h : (0:ℝ) < (Fintype.card α).choose k := by exact_mod_cast Nat.choose_pos (hk.trans ht)
  have h' : (0:ℝ) < (Fintype.card α).choose t := by exact_mod_cast Nat.choose_pos ht
  have hz : ∑ A, f 0 A = a * (Fintype.card α).choose k := by
    rw [zero_level hf fv (hk.trans ht),ha,mul_div_cancel_right₀ _ h.ne']
    simp only [Rank,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,sum_const,card_univ,Set.powersetCard.fintypeCard,nsmul_eq_mul,mul_comm]
  unfold mixed
  rw [zero_level hg gw ht,hb,mul_div_cancel_right₀ _ h'.ne',dotProduct_smul,smul_eq_mul]
  have dot : avg t (f 0) ⬝ᵥ (1 : Vec α t) = a * (Fintype.card α).choose t := by
    simpa [dotProduct] using avg_total hk hz
  rw [dot,← mul_assoc,mul_div_cancel_right₀ _ h'.ne',mul_comm]

private theorem corr_disjoint {c : ℕ → ℝ} {n : ℕ} (hk : k ≤ t) (ht : 2*t ≤ n)
    (h : ∑ i ∈ range (k+1), ((-1:ℝ)^i * ratio n t i)*c i = 0) :
    ∑ i ∈ Icc 1 k, Replay.signedRatio n t i*c i = -c 0 := by
  have eq : ∑ i ∈ Icc 1 k, Replay.signedRatio n t i*c i =
      ∑ i ∈ Icc 1 k, ((-1:ℝ)^i * ratio n t i)*c i := by
    apply sum_congr rfl
    intro i hi
    rw [ratio_as_falling ht ((mem_Icc.mp hi).2.trans hk)]
    rfl
  rw [eq,omit_zero,h,ratio_zero ht]
  simp

open Replay in
theorem corr_data {n : ℕ} (hn : Fintype.card α = n) (hk : 1 ≤ k)
    (hkt : k ≤ t) (ht : 2*t ≤ n)
    (hf : ∀ i ≤ k, Level i (f i)) (fv : ∑ i ∈ range (k+1), f i = v)
    (hg : ∀ i ≤ t, Level i (g i)) (gw : ∑ i ∈ range (t+1), g i = w)
    (ha : ∑ A, v A = a * n.choose k) (hb : ∑ B, w B = b * n.choose t)
    (ha' : v ⬝ᵥ v = a * n.choose k) (hb' : w ⬝ᵥ w = b * n.choose t)
    (hd : ∀ A B : Rank α k, Disjoint A.val B.val → v A * v B = 0)
    (hc : ∀ A B : Rank α t, Disjoint A.val B.val → avg t v A * w B = 0)
    (hs : (avg t v ⬝ᵥ w) / (n.choose t : ℝ) = a)
    (h1 : mixed (fun i => avg t (f i)) g 1 = a*(1-prob n t)*H) :
    SliceData (Icc 1 k) (weight f) (weight g) (mixed (fun i => avg t (f i)) g)
      (signedRatio n k) (signedRatio n t) a b (ratio2 n k) (ratio2 n t) (1-prob n t) H := by
  subst n
  let u := fun i => avg t (f i)
  have hu : ∀ i ≤ k, Level i (u i) := fun i hi => (hf i hi).avg_level hi hkt
  have he : ∑ i ∈ range (k+1), u i = avg t v := corr_avg_sum fv
  have hz : mixed u g 0 = a*b := corr_mixed_zero hkt (by omega) hf fv hg gw ha hb
  refine ⟨mem_Icc.mpr ⟨le_rfl,hk⟩,by simp,fun i _ => weight_nonneg f i,
    fun i _ => weight_nonneg g i,corr_vol hf fv (by omega) ha ha',?_,?_,?_,?_,h1,?_⟩
  · rw [← corr_vol hg gw (by omega) hb hb']
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hkt) fun i _ _ => weight_nonneg g i
  · have p : (0:ℝ) < (Fintype.card α).choose k := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ Fintype.card α)
    rw [corr_disjoint le_rfl (by omega) (disjoint_sum hf fv hd),weight_zero hf fv (by omega),
      ha,mul_div_cancel_right₀ _ p.ne']
  · change ∑ i ∈ Icc 1 k, mixed u g i = _
    rw [omit_zero,mixed_sum hkt hu hg gw,he,hs,hz]
  · have h := mixed_disjoint hkt hu hg gw (by rw [he]; exact hc)
    exact (corr_disjoint hkt ht h).trans (congrArg Neg.neg hz)
  · intro i hi
    have hj := (mem_Icc.mp hi).2
    have h := (hf i hj).avg_cs hj hkt ht (g i)
    rw [ratio_as_falling (by omega) hj,ratio_as_falling ht (hj.trans hkt)] at h
    exact h

end
end FranklWang.Slice
