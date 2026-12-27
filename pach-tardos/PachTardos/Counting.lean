module

public import PachTardos.Prefix

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {w : α → ℝ}

lemma mark (w : α → ℝ) (I : Finset α) (n : ℕ) :
    (∑ i ∈ I, w i * total w (I.erase i) n) = ↑(n+1 : ℕ) * total w I (n+1) := by
  rw [← count]
  have hs (i : α) : (I.erase i).powersetCard n =
      (I.powersetCard n).filter fun E => i ∉ E := by
    ext E
    simp only [mem_powersetCard,mem_filter]
    constructor
    · rintro ⟨h,hc⟩
      exact ⟨⟨h.trans (erase_subset _ _),hc⟩, fun hi => notMem_erase _ _ (h hi)⟩
    · rintro ⟨⟨h,hc⟩,hn⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun he => hn (he ▸ hx),h hx⟩,hc⟩
  simp only [total,hs,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun E he => ?_
  have hi : I \ E = I.filter (fun i => i ∉ E) := by ext; simp
  unfold outside
  rw [hi,sum_filter,mul_sum]
  exact sum_congr rfl fun i _ => by split <;> simp [mul_comm]

def delta (w : α → ℝ) (I : Finset α) (h : ℕ) := ∑ j ∈ range h, F w I j

lemma marked_prefix (w : α → ℝ) (I : Finset α) (n : ℕ) :
    (∑ i ∈ I, w i * F w (I.erase i) n) =
      n * F w I (n+1) - delta w I (n+1) := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    simp_rw [F_succ n, mul_add, sum_add_distrib, mark, ih]
    rw [F_succ (n+1)]
    have hd : delta w I (n+1+1) = delta w I (n+1) + F w I (n+1) := sum_range_succ _ _
    rw [hd]
    push_cast
    ring

def penalty (w : α → ℝ) (I : Finset α) (n : ℕ) (i : α) :=
  (w i - 1) * w i * F w (I.erase i) n

theorem extension_identity (w : α → ℝ) (I : Finset α) (n : ℕ) :
    ↑(n+1 : ℕ) * total w I (n+1) =
      ((∑ i ∈ I, w i) - 2*n) * F w I (n+1) + 2 * delta w I (n+1) -
      ∑ i ∈ I, penalty w I n i := by
  have h : (∑ i ∈ I, w i) * F w I (n+1) =
      (∑ i ∈ I, w i * total w (I.erase i) n) +
      2 * (∑ i ∈ I, w i * F w (I.erase i) n) + ∑ i ∈ I, penalty w I n i := by
    rw [sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h' := F_insert (w := w) (notMem_erase i I) n
    rw [insert_erase hi,F_succ (I := I.erase i)] at h'
    unfold penalty
    rw [h']
    ring
  rw [mark,marked_prefix] at h
  linarith only [h]
end PT.Rank
