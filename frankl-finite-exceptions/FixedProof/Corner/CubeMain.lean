module

public import FixedProof.Corner.CubeFacts
public import FixedProof.Corner.CubeSum
public import FixedProof.LargeT.Template

@[expose] public section

/-! **Theorem 8** for families of finite sets of natural numbers (`cubeF`, `cubeMu`, templates `Tm`). -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

/-- the family on `Fin m` -/
def finFam (m : ℕ) (T : Finset (Finset ℕ)) : Finset (Finset (Fin m)) :=
  univ.filter fun A => A.map Fin.valEmbedding ∈ T

theorem nu_finFam {m : ℕ} {Q : ℝ} (h1 : Q < 1) {T : Finset (Finset ℕ)} (hT : T ⊆ (range m).powerset) :
    Critical.nu Q (finFam m T) = cubeMu m Q T := by
  have hp : 1-Q ≠ 0 := by linarith
  have e : T = (finFam m T).image fun A => A.map Fin.valEmbedding := by
    ext I
    constructor
    · intro hI
      have hs := mem_powerset.mp (hT hI)
      refine mem_image.mpr ⟨I.attachFin fun i hi => mem_range.mp (hs hi), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;>
        simpa using hI
    · intro hI
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hI
      exact (mem_filter.mp hA).2
  unfold cubeMu
  conv_rhs => rw [e]
  rw [sum_image fun A _ B _ h => map_injective _ h]
  unfold Critical.nu MEF.weight
  rw [mul_sum]
  refine sum_congr rfl fun A _ => ?_
  have hA : A.card ≤ m := card_finset_fin_le A
  have e2 : (1-Q)^m = (1-Q)^(m-A.card) * (1-Q)^A.card := by rw [← pow_add, Nat.sub_add_cancel hA]
  have e3 := pow_ne_zero A.card hp
  rw [card_map, div_pow, e2]
  generalize (1-Q)^A.card = X at *
  generalize (1-Q)^(m-A.card) = Y at *
  rw [mul_assoc, mul_div_cancel₀ _ e3, mul_comm]

theorem finFam_union {t m : ℕ} {S : Fin r → Finset (Finset ℕ)} (hW : Wit t m S) :
    MEF.UnionBound (m-t) fun i => finFam m (S i) := by
  intro X hX
  obtain ⟨j, hj, hw⟩ := hW (fun i => (X i).map Fin.valEmbedding) fun i => (mem_filter.mp (hX i)).2
  have sub : (univ.biUnion X).map Fin.valEmbedding ⊆
      (univ.biUnion fun i => (X i).map Fin.valEmbedding ∩ range j) ∪ Ico j m := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hy
    by_cases h : (y : ℕ) < j
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨mem_map_of_mem _ hi, mem_range.mpr h⟩⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨not_lt.mp h, y.2⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [card_map, Nat.card_Ico] at this
  have h2 : (univ.biUnion fun i => (X i).map Fin.valEmbedding ∩ range j).card ≤
      ∑ i, sz j ((X i).map Fin.valEmbedding) := card_biUnion_le
  omega

/-- **Theorem 8.** The rows need not be stated nonempty and proper: this follows from `-1 < Y i < m`. -/
theorem theorem8 {t m : ℕ} (hr : 3 ≤ r) (ht : 3 * r < t) (hm : t ≤ m) {Q : ℝ} (h0 : 1 / r ≤ Q) (h1 : Q ≤ 1 / 2)
    (hQ : r * Q - 1 ≤ ((t : ℝ) - 3 * r) / m) {S : Fin r → Finset (Finset ℕ)} (hS : Tm t m S) (Y : Fin r → ℝ)
    (hY : ∀ i, Y i ∈ Set.Ioo (-1 : ℝ) m) (hYS : ∀ i, cubeF m Q (Y i) = cubeMu m Q (S i)) :
    ∑ i, Y i ≤ (m : ℝ) - t := by
  have q0 : 0 < Q := lt_of_lt_of_le (by have : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
                                        positivity) h0
  have q1 : Q < 1 := by linarith
  have v (i) : Critical.val Q m (Y i) = Critical.nu Q (finFam m (S i)) := by
    rw [Critical.val_mid (hY i).1 (hY i).2, nu_finFam q1 (hS.sub i), ← hYS i, cubeF_eq]
  refine Cube.cube hr h0 h1 ht hm hQ (finFam_union hS.wit) (fun i => ?_) (fun i => ⟨(hY i).1.le, (hY i).2.le⟩) v
  rw [nonempty_iff_ne_empty]
  intro h
  have := v i
  rw [h, Critical.nu_empty, Critical.val_mid (hY i).1 (hY i).2] at this
  exact (Critical.cdf_pos q0 q1 (hY i).1 (hY i).2).ne' this
end Corner
