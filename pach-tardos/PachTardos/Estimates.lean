module

public import PachTardos.Transitions

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ} {w : α → ℝ}

def outside (w : α → ℝ) (I T : Finset α) := ∑ x ∈ I \ T, w x

/-- S at rank k+1, also defined for the first empty rank. -/
def S (w : α → ℝ) (I : Finset α) (k : ℕ) :=
  ((k+1 : ℕ) : ℝ) * total w I (k+1) / total w I k

abbrev Marked (α : Type*) := Σ _ : Finset α, α

lemma count (w : α → ℝ) (I : Finset α) (k : ℕ) :
    ∑ T ∈ I.powersetCard k, wt w T * outside w I T =
    ((k+1 : ℕ) : ℝ) * total w I (k+1) := by
  let A : Finset (Marked α) := (I.powersetCard k).sigma fun T => I \ T
  let D : Finset (Marked α) := (I.powersetCard (k+1)).sigma fun E => E
  let add : Marked α → Marked α := fun q => ⟨insert q.2 q.1, q.2⟩
  let del : Marked α → Marked α := fun q => ⟨q.1.erase q.2, q.2⟩
  calc
    _ = ∑ q ∈ A, w q.2 * wt w q.1 := by
      unfold A; rw [sum_sigma]
      simp only [outside, sum_mul, mul_comm]
    _ = ∑ q ∈ D, wt w q.1 := by
      refine sum_nbij' add del ?_ ?_ ?_ ?_ ?_
      · rintro ⟨T,x⟩ h
        simp only [A, mem_sigma, mem_powersetCard, mem_sdiff] at h
        obtain ⟨⟨hs,hc⟩,hi,hx⟩ := h
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset hi hs, by change (insert x T).card = _; rw [card_insert_of_notMem hx,hc]⟩,
          mem_insert_self _ _⟩
      · rintro ⟨E,x⟩ h
        simp only [D, mem_sigma, mem_powersetCard] at h
        obtain ⟨⟨hs,hc⟩,hx⟩ := h
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr
          ⟨(erase_subset _ _).trans hs, by change (E.erase x).card = _; rw [card_erase_of_mem hx,hc]; rfl⟩,
          mem_sdiff.mpr ⟨hs hx,notMem_erase _ _⟩⟩
      · rintro ⟨T,x⟩ h
        simp only [A, mem_sigma, mem_sdiff] at h
        simp [add,del,erase_insert h.2.2]
      · rintro ⟨E,x⟩ h
        simp only [D, mem_sigma] at h
        simp [add,del,insert_erase h.2]
      · rintro ⟨T,x⟩ h
        simp only [A, mem_sigma, mem_sdiff] at h
        exact (prod_insert h.2.2).symm
    _ = _ := by
      unfold D total
      rw [sum_sigma, mul_sum]
      refine sum_congr rfl fun E hE => ?_
      simp only [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hE).2]

lemma upper (w : α → ℝ) (f : Finset α → ℝ) :
    ∑ q ∈ samples I k, joint w q * f q.1 =
    (∑ E ∈ I.powersetCard (k+1), wt w E * f E) * total w I k := by
  refine (independent w (fun E _ => f E)).trans ?_
  simp only [total, sum_mul, mul_sum, mul_right_comm]
  rw [sum_comm]

lemma outside_erase {E : Finset α} {x : α} (hs : E ⊆ I) (hx : x ∈ E) :
    outside w I (E.erase x) - outside w I E = w x := by
  have h : I \ E.erase x = insert x (I \ E) := by
    ext y
    by_cases e : y = x
    · simp [e,hs hx]
    · simp [e]
  unfold outside
  rw [h, sum_insert (by simp [hx]), add_sub_cancel_right]

lemma drop_identity (hw : ∀ i ∈ I, 1 ≤ w i) (hk : k < I.card) :
    S w I k - S w I (k+1) =
    (∑ q ∈ samples I k, joint w q * w q.2.2) / (total w I (k+1) * total w I k) := by
  have h : ∑ q ∈ samples I k, joint w q * w q.2.2 =
      (∑ q ∈ samples I k, joint w q * outside w I (q.1.erase q.2.2)) -
      ∑ q ∈ samples I k, joint w q * outside w I q.1 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl ?_
    rintro ⟨E,T,x⟩ hm
    obtain ⟨⟨hs,_⟩,_,hx,_⟩ := mem_samples.mp hm
    rw [← mul_sub, outside_erase hs hx]
  rw [h, deletion w (outside w I), upper w (outside w I), count, count]
  have hl := total_pos hw hk.le
  have hu := total_pos hw (show k+1 ≤ I.card from hk)
  unfold S
  field_simp

end PT.Rank

namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ} {w : α → ℝ}

lemma joint_sum (w : α → ℝ) :
    ∑ q ∈ samples I k, joint w q = total w I (k+1) * total w I k := by
  simpa [total] using (upper (I := I) (k := k) w (fun _ => 1))

theorem drops {B : ℝ} (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ B)
    (hk : k < I.card) :
    1 ≤ S w I k - S w I (k+1) ∧ S w I k - S w I (k+1) ≤ B := by
  have hpos := mul_pos (total_pos hw (show k+1 ≤ I.card from hk)) (total_pos hw hk.le)
  have hq : ∀ q ∈ samples I k, 0 ≤ joint w q ∧ q.2.2 ∈ I := by
    rintro ⟨E,T,x⟩ h
    obtain ⟨⟨hs,he⟩,⟨ht,ht'⟩,hx,_⟩ := mem_samples.mp h
    exact ⟨(div_pos (mul_pos (wt_pos hw hs) (wt_pos hw ht)) (options_pos he ht')).le, hs hx⟩
  rw [drop_identity hw hk, le_div_iff₀ hpos, div_le_iff₀ hpos, one_mul, ← joint_sum, mul_sum]
  exact ⟨sum_le_sum fun q h => le_mul_of_one_le_right (hq q h).1 (hw _ (hq q h).2),
    sum_le_sum fun q h => by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb _ (hq q h).2) (hq q h).1⟩

end PT.Rank
