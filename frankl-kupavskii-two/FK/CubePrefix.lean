module
public import FK.SquareDensities
public import EMC.MomentsProj
public import EMC.SwapAvg

@[expose] public section
open Finset EMC
namespace FK.Cube

variable {F : Finset (Finset (Fin 22))}

private theorem prefix_sum (S : Finset (Fin 22)) (G : Finset (Fin 22) → ℝ) :
    avg (layer 7 univ) (fun X => G X * (↑(S ∩ X).card : ℝ)) =
      S.card * ((7:ℝ)/22 * avg (layer 7 univ) G) + kap 22 7 * ∑ i ∈ S, coeff 7 G i := by
  have e : ∀ X : Finset (Fin 22), G X * (↑(S ∩ X).card : ℝ) =
      ∑ i ∈ S, G X * (if i ∈ X then (1:ℝ) else 0) := by
    intro X
    rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
  simp_rw [e]
  rw [avg, sum_comm, sum_div]
  have hk : 7 < Fintype.card (Fin 22) := by simp
  simp_rw [← avg.eq_def, avg_mul_coord (by decide : 0 < 7) hk]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, Fintype.card_fin]
  norm_num

private theorem prefix_ineq (S : Finset (Fin 22))
    (ha : avg (layer 7 univ) (ind F) = density 7) :
    S.card * ((7:ℝ)/22 * density 7) + kap 22 7 * (∑ i ∈ S, coeff 7 (ind F) i) ≤
    density 7 + S.card * ((7:ℝ)/22) - 1 + ((22-S.card).choose 7 : ℝ)/(Nat.choose 22 7 : ℝ) := by
  let L := layer (α := Fin 22) 7 univ
  have hn : L.Nonempty := by
    apply card_pos.mp
    simp only [L,layer,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos (by decide)
  have he : avg L (fun X => if Disjoint S X then (1:ℝ) else 0) =
      ((22-S.card).choose 7 : ℝ)/(Nat.choose 22 7 : ℝ) := by
    have eq : L.filter (Disjoint S) = layer 7 (univ \ S) := by
      ext X
      simp only [L, layer, mem_powersetCard, mem_filter, Finset.subset_iff, mem_sdiff,
        Finset.disjoint_left, mem_univ]
      grind
    rw [avg, ← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one]
    simp [layer,L,card_sdiff_of_subset]
  have hc : avg L (fun X => (↑(S ∩ X).card : ℝ)) = S.card * ((7:ℝ)/22) := by
    have e : ∀ X : Finset (Fin 22), (↑(S ∩ X).card : ℝ) =
        ∑ i ∈ S, if i ∈ X then (1:ℝ) else 0 := by
      intro X
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
    simp_rw [e]
    rw [avg, sum_comm, sum_div]
    have hk : 7 ≤ Fintype.card (Fin 22) := by simp
    unfold L
    simp_rw [← avg.eq_def, avg_coord hk]
    simp
  rw [← ha, ← prefix_sum, ← hc, ← avg_const hn 1, ← he, ← avg_add, ← avg_sub, ← avg_add]
  apply avg_mono
  intro X _
  by_cases h : Disjoint S X
  · simp [h,disjoint_iff_inter_eq_empty.mp h,ind]; split <;> norm_num
  have hpos : (1:ℝ) ≤ (S ∩ X).card := by
    exact_mod_cast card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
  simp only [ite_eq_right h,ind]
  split <;> simp only [zero_mul,one_mul,zero_add,add_zero] <;> linarith

theorem prefixes (ha : avg (layer 7 univ) (ind F) = density 7)
    {c : Fin 22 → ℝ} (he : c = coeff 7 (ind F)) :
    c 0 + c 1 + c 2 ≤ 1208/1000 ∧ c 0 + c 1 + c 2 + c 3 ≤ 1379/1000 := by
  have h := prefix_ineq {0,1,2} ha
  have g := prefix_ineq {0,1,2,3} ha
  rw [← he,Cert.density7] at h g
  norm_num [kap, sum_insert, Nat.choose_eq_factorial_div_factorial] at h g
  constructor <;> linarith

end FK.Cube
