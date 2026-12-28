module

public import BoundProof.Bounded45.FixedBenchmark
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! In the fixed-deficit limit, the chance of a repeated label tends to zero.
This is the finite counting comparison for sampling ordered labels. -/

open Filter Finset
open scoped Topology

namespace Bounded45

noncomputable def distinctTuples (d n : ℕ) : Finset (Fin d → Fin n) :=
  univ.filter (fun f => Function.Injective f)

theorem card_distinctTuples (d n : ℕ) : (distinctTuples d n).card = n.descFactorial d := by
  classical
  let e : (Fin d ↪ Fin n) ≃ {f : Fin d → Fin n // Function.Injective f} :=
    { toFun := fun f => ⟨f, f.injective⟩
      invFun := fun f => ⟨f.val, f.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_of_subtype (p := Function.Injective) (distinctTuples d n)
    (fun x => by simp [distinctTuples]), ← Fintype.card_congr e, Fintype.card_embedding_eq]
  simp

/-- The proportion of tuples with distinct coordinates tends to one. -/
theorem distinctFraction_tendsto_one {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (hn : Tendsto n l atTop) (d : ℕ) :
    Tendsto (fun i => ((distinctTuples d (n i)).card : ℝ) / (n i : ℝ) ^ d) l (𝓝 1) := by
  have hnR : Tendsto (fun i => (n i : ℝ)) l atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hp : Tendsto (fun i => (n i : ℝ) / n i) l (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_atTop.1 hn 1] with i hi
    rw [div_self (by exact_mod_cast (Nat.ne_of_gt hi))]
  simpa only [card_distinctTuples, one_pow] using normalizedDescFactorial_tendsto hn hnR hp d

/-- Restricting the uniform ordered sample to injective tuples changes the
probability of any event by at most the probability of a repeated label. -/
theorem distinctDensity_gap (d n : ℕ) (hn : 0 < n) (hd : d ≤ n)
    (E : Finset (Fin d → Fin n)) :
    |(E.card : ℝ) / (n : ℝ) ^ d -
      ((E ∩ distinctTuples d n).card : ℝ) / (distinctTuples d n).card| ≤
      1 - ((distinctTuples d n).card : ℝ) / (n : ℝ) ^ d := by
  classical
  let D := distinctTuples d n
  let S : Finset (Fin d → Fin n) := univ
  have hS : (S.card : ℝ) = (n : ℝ) ^ d := by simp [S]
  have hD₀ : (0 : ℝ) < D.card := by
    exact_mod_cast (show 0 < D.card by simp [D, card_distinctTuples, Nat.descFactorial_pos, hd])
  have hS₀ : (0 : ℝ) < S.card := by rw [hS]; positivity
  have hDS : D ⊆ S := subset_univ _
  have hED : ((E ∩ D).card : ℝ) ≤ D.card := by
    exact_mod_cast card_le_card (inter_subset_right : E ∩ D ⊆ D)
  have hcomp : ((E \ D).card : ℝ) ≤ (S.card : ℝ) - D.card := by
    rw [← Nat.cast_sub (card_le_card hDS), ← card_sdiff_of_subset hDS]
    exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl : E \ D ⊆ S \ D)
  have hE : (E.card : ℝ) = ((E ∩ D).card : ℝ) + (E \ D).card := by
    exact_mod_cast (show E.card = (E ∩ D).card + (E \ D).card by
      rw [add_comm, card_sdiff_add_card_inter])
  have hratio : (0 : ℝ) ≤ 1 - D.card / S.card := by
    rw [sub_nonneg, div_le_iff₀ hS₀, one_mul]
    exact_mod_cast card_le_card hDS
  have hcond : ((E ∩ D).card : ℝ) / D.card ≤ 1 := by
    rwa [div_le_iff₀ hD₀, one_mul]
  have hmul₁ := mul_le_mul_of_nonneg_right hcond hratio
  have hcond₀ : (0 : ℝ) ≤ ((E ∩ D).card : ℝ) / D.card := by positivity
  have hmul₀ := mul_nonneg hcond₀ hratio
  have hdiffLe : ((E \ D).card : ℝ) / S.card ≤ 1 - D.card / S.card := by
    rw [← div_self hS₀.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hcomp hS₀.le
  have hdiff₀ : (0 : ℝ) ≤ ((E \ D).card : ℝ) / S.card := by positivity
  have hbalance : (E.card : ℝ) / S.card - ((E ∩ D).card : ℝ) / D.card =
      ((E \ D).card : ℝ) / S.card -
        (((E ∩ D).card : ℝ) / D.card) * (1 - D.card / S.card) := by
    rw [hE]
    field_simp
    ring
  rw [← hS, show distinctTuples d n = D from rfl, hbalance]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A set of size d has exactly d! distinct orderings. -/
theorem card_distinctOrderings {d n : ℕ} {A : Finset (Fin n)} (hA : A.card = d) :
    ((distinctTuples d n).filter fun f => univ.image f = A).card = d.factorial := by
  classical
  let T := (distinctTuples d n).filter fun f => univ.image f = A
  have hmem (f : Fin d → Fin n) : f ∈ T ↔ Function.Injective f ∧ univ.image f = A := by
    simp [T, distinctTuples]
  let encode (f : ↥T) : Fin d → A := fun i => ⟨f.val i, by
    rw [← ((hmem f.val).mp f.property).2]
    exact mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
  have henc (f : ↥T) : Function.Bijective (encode f) := by
    constructor
    · intro i j hij
      exact ((hmem f.val).mp f.property).1 (congrArg Subtype.val hij)
    · intro a
      have ha : a.val ∈ univ.image f.val := by
        rw [((hmem f.val).mp f.property).2]
        exact a.property
      obtain ⟨i, _, hi⟩ := mem_image.mp ha
      exact ⟨i, Subtype.ext hi⟩
  let decode (e : Fin d ≃ A) : ↥T := ⟨fun i => (e i).val, (hmem _).mpr ⟨
    fun _ _ hij => e.injective (Subtype.ext hij), by
      ext a
      constructor
      · intro ha
        obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        exact (e i).property
      · intro ha
        obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
        exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩⟩⟩
  let encEquiv : ↥T ≃ (Fin d ≃ A) :=
    { toFun := fun f => Equiv.ofBijective (encode f) (henc f)
      invFun := decode
      left_inv := fun _ => rfl
      right_inv := fun e => by ext i; rfl }
  have hcard : Fintype.card (Fin d) = Fintype.card A := by simp [hA]
  exact (Fintype.card_coe T).symm.trans
    ((Fintype.card_congr encEquiv).trans
      (by simpa using Fintype.card_equiv (Fintype.equivOfCardEq hcard)))

/-- Uniform distinct tuples induce the uniform law on the d-subsets. The
numerator of the probability of an arbitrary event is counted fiberwise. -/
theorem card_distinctTuples_event {d n : ℕ} {G : Finset (Finset (Fin n))}
    (hG : ∀ A ∈ G, A.card = d) :
    ((distinctTuples d n).filter fun f => univ.image f ∈ G).card = G.card * d.factorial := by
  classical
  let U := (distinctTuples d n).filter fun f => univ.image f ∈ G
  have hmap : (↑U : Set (Fin d → Fin n)).MapsTo (fun f => univ.image f) (↑G) :=
    fun f hf => (mem_filter.mp (show f ∈ U from hf)).2
  change U.card = G.card * d.factorial
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ = ∑ A ∈ G, d.factorial := by
      apply sum_congr rfl
      intro A hA
      rw [← card_distinctOrderings (hG A hA)]
      congr 1
      ext f
      simp only [U, mem_filter]
      aesop
    _ = _ := by simp

end Bounded45
