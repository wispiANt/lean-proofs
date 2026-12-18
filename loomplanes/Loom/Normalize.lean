module
public import Loom.Local
public import Loom.Duality

public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {r m : ℕ}

/-- Restrict each matching to its positive edges and scale it to the exact
threshold. Only inclusion is asserted here, so the original families
remain available for recovery after classifying the positive edges. -/
theorem normalise {H : Fin m → Family V} (hr : 2 ≤ r) (hs : System r H)
    (h : ∀ i, Lower (H i) (threshold r)) :
    ∃ A w, Data r A w ∧ ∀ i, A i ⊆ H i := by
  have hm (i) : Match (H i) (threshold r) :=
    (duality _ (fun e he => card_pos.mp (by rw [hs.1 i e he]; omega)) _).mp (h i)
  choose u hu cap mass using hm
  let A := fun i => (H i).filter fun e => 0 < u i e
  let c := fun i => threshold r / ∑ e ∈ H i, u i e
  have sub (i) : A i ⊆ H i := filter_subset _ _
  have hp : 0 < threshold r := by
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    unfold threshold
    exact add_pos (by linarith) (by positivity)
  have hmass (i) : 0 < ∑ e ∈ H i, u i e := hp.trans_le (mass i)
  have cp (i) : 0 < c i := div_pos hp (hmass i)
  have cle (i) : c i ≤ 1 := (div_le_one (hmass i)).mpr (mass i)
  have hz (i) (e) (he : e ∈ H i) (hn : e ∉ A i) : u i e = 0 :=
    le_antisymm (le_of_not_gt (fun hp => hn (mem_filter.mpr ⟨he, hp⟩))) (hu i e he)
  refine ⟨A, fun i e => c i * u i e, ⟨⟨fun i e he => hs.1 i e (sub i he),
    fun i j hij e he f hf => hs.2 i j hij e (sub i he) f (sub j hf)⟩,
    fun i e he => mul_pos (cp i) (mem_filter.mp he).2, ?_, ?_⟩, sub⟩
  · intro i v
    calc
      load (A i) (fun e => c i * u i e) v = c i * load (H i) (u i) v := by
        unfold load
        rw [mul_sum]
        simp only [mul_ite, mul_zero]
        apply sum_subset (sub i)
        intro e he hn
        simp [hz i e he hn]
      _ ≤ c i * 1 := mul_le_mul_of_nonneg_left (cap i v) (cp i).le
      _ ≤ 1 := by simpa using cle i
  · intro i
    rw [← mul_sum, sum_subset (sub i) (hz i)]
    exact div_mul_cancel₀ _ (hmass i).ne'

/-- Constant weight on active vertices only; unused vertices cost nothing. -/
theorem Plane.cover {L : Family V} (h : Plane r L) (hr : 2 ≤ r) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v) ∧ (∀ e ∈ L, 1 ≤ ∑ v ∈ e, y v) ∧
      ∑ v, y v ≤ threshold r := by
  have rp : 0 < (r : ℝ) := by positivity
  refine ⟨fun v => if v ∈ active L then 1 / r else 0, ?_, ?_, ?_⟩
  · intro v
    dsimp only
    split <;> positivity
  · intro e he
    have sub : e ⊆ active L := fun _ hv => mem_biUnion.mpr ⟨e, he, hv⟩
    rw [sum_ite_mem, inter_eq_left.mpr sub, sum_const, nsmul_eq_mul, h.2.2.1 e he]
    exact le_of_eq (by field_simp)
  · rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, h.1]
    unfold threshold
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
    exact le_of_eq (by field_simp)

omit [DecidableEq V] in
theorem cover_of_not_lower {L : Family V} {b : ℝ} (h : ¬ Lower L b) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v) ∧ (∀ e ∈ L, 1 ≤ ∑ v ∈ e, y v) ∧ ∑ v, y v ≤ b := by
  unfold Lower at h
  push Not at h
  obtain ⟨y, hy, hc, hb⟩ := h
  exact ⟨y, hy, hc, hb.le⟩

theorem bound_of_classification {H : Fin m → Family V} (hr : 2 ≤ r) (hm : 0 < m)
    (classify : (∀ i, Lower (H i) (threshold r)) → ∃ L, Plane r L ∧ ∀ i, H i = L) :
    ∃ i, ∃ y : V → ℝ, (∀ v, 0 ≤ y v) ∧ (∀ e ∈ H i, 1 ≤ ∑ v ∈ e, y v) ∧
      ∑ v, y v ≤ threshold r := by
  by_cases h : ∀ i, Lower (H i) (threshold r)
  · obtain ⟨L, hL, he⟩ := classify h
    refine ⟨⟨0, hm⟩, ?_⟩
    rw [he]
    exact hL.cover hr
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact ⟨i, cover_of_not_lower hi⟩

end Loom
