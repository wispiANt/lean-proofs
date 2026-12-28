module

public import BoundedReduction
public import SharedQuote

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded

variable {r : ℕ} {p K : ℝ} (C : Clock r)

/-- The set has an entropy witness whenever the price matters. -/
def offers (C : Clock r) (p : ℝ) : Set ℝ :=
  {k | 0 ≤ k ∧ Ceiling (r-1) (p/(1-p)) (1-C.τ p) k}

def least (C : Clock r) (p : ℝ) :=
  if p < C.h p then C.τ p * sInf (offers C p) else 0

lemma least_nn (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ least C p := by
  rw [least]; split
  · exact mul_nonneg (C.budget p hp).1.le (Real.sInf_nonneg fun _ h => h.1)
  exact le_rfl

lemma least_ceiling (hr : 2 ≤ r) (hp : p ∈ Ioo (0:ℝ) 1) (h : p < C.h p) :
    Ceiling (r-1) (p/(1-p)) (1-C.τ p) (least C p / C.τ p) := by
  have ht := (C.budget p hp).1
  have aux : (offers C p).Nonempty := ⟨Large.price C p / C.τ p,
    div_nonneg (Large.price_nn _ hp) ht.le,Large.price_ceiling hr hp h⟩
  rw [least,ite_eq_left h,mul_div_cancel_left₀ _ ht.ne']
  intro s t M hs hs' hv hu hm hm' w u X α ha
  exact le_csInf aux fun _ hk => hk.2 s t M hs hs' hv hu hm hm' ha

lemma least_fee (hp : p ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ K)
    (ok : Ceiling (r-1) (p/(1-p)) (1-C.τ p) K) : least C p ≤ C.τ p * K := by
  have ht := (C.budget p hp).1.le
  rw [least]; split
  · exact mul_le_mul_of_nonneg_left (csInf_le ⟨0,fun _ h => h.1⟩
      (show K ∈ offers C p from ⟨hk,ok⟩)) ht
  exact mul_nonneg ht hk

lemma least_le (hp : p ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ K)
    (ok : Ceiling (r-1) (p/(1-p)) (1-C.τ p) K) : least C p ≤ K :=
  (least_fee C hp hk ok).trans (mul_le_of_le_one_left hk (C.budget p hp).2)

lemma least_entropy (hr : 2 ≤ r) (hp : p ∈ Ioo (0:ℝ) 1) :
    least C p ≤ Large.price C p := by
  by_cases h : p < C.h p
  · have ht := (C.budget p hp).1
    exact (least_fee C hp (div_nonneg (Large.price_nn C hp) ht.le)
      (Large.price_ceiling hr hp h)).trans_eq (mul_div_cancel₀ _ ht.ne')
  simp [least,Large.price,h]

theorem Data.of_least {a b d w δ E L : ℝ} (P : Data r a b d w)
    (M : P.Many (least P.clock) δ E L) (cap : ℕ → ℝ)
    (single : ∀ i < r-1, P.Row (least P.clock) 1 i (cap i))
    (total : ∑ i ∈ Finset.range (r-1), cap i ≤ 1) : UnequalScalar r a b :=
  P.reduce _ (fun _ hp => least_nn _ hp)
    (fun _ hp => least_ceiling _ (by have := P.rank; omega) hp) M cap single total

end AllColours.Bounded
