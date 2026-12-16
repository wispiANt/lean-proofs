module

public import EMC.SwapAvg

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.Linear
variable {α : Type*} [DecidableEq α] {k : ℕ} {s : Finset α}

private lemma cyc (hs : s.card = 3*k) (f : Finset α → Finset α → ℝ)
    (hp : ∀ A B C, 0 ≤ f A B + f A C + f B C) :
    0 ≤ avg (layer k s) (fun A => avg (layer k (s \ A)) (f A)) := by
  let h (A B : Finset α) := avg (layer k ((s \ A) \ B)) (f B)
  have hc (A) (hA : A ∈ layer k s) : (s \ A).card = 2*k := by
    obtain ⟨ha,ca⟩ := mem_powersetCard.mp hA
    rw [card_sdiff_of_subset ha,ca]; omega
  have e : (avg (layer k s) fun A => avg (layer k (s \ A)) (h A)) =
      avg (layer k s) (fun A => avg (layer k (s \ A)) (f A)) := by
    rw [avg_disj_comm s k k h]
    apply avg_congr
    intro A hA
    have he (B : Finset α) : (s \ B) \ A = (s \ A) \ B := by
      ext x; simp only [mem_sdiff]; tauto
    simp only [h, he]
    exact avg_disj_marginal _ _ _ (by rw [hc A hA]; omega) _
  have h0 : avg (layer k s) (fun _ => 0) ≤ avg (layer k s) (fun A =>
      avg (layer k (s \ A)) (f A) + avg (layer k (s \ A)) (f A) +
      avg (layer k (s \ A)) (h A)) := by
    apply avg_mono
    intro A hA
    have ha := hc A hA
    have n : (layer k (s \ A)).Nonempty := powersetCard_nonempty.mpr (by omega)
    conv_rhs => lhs; rhs; rw [← avg_disj_marginal (s \ A) k k (by omega)]
    rw [← avg_add, ← avg_add, ← avg_const n 0]
    apply avg_mono
    intro B hB
    obtain ⟨hb,cb⟩ := mem_powersetCard.mp hB
    have m : (layer k ((s \ A) \ B)).Nonempty := powersetCard_nonempty.mpr
      (by rw [card_sdiff_of_subset hb,cb]; omega)
    unfold h
    rw [← avg_const m (f A B), ← avg_add, ← avg_add, ← avg_const m 0]
    exact avg_mono fun C _ => hp A B C
  rw [avg_const (powersetCard_nonempty.mpr (by omega)), avg_add, avg_add,e] at h0
  linarith

/-- Three disjoint rows have at least one fewer successful pair than successful rows. -/
lemma pair_lower (hs : s.card = 3*k) (F : Finset (Finset α)) :
    avg (layer k s) (ind F) - 1/3 ≤
    avg (layer k s) (fun A => ind F A * K k s (ind F) A) := by
  have n : (layer k s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hp := cyc hs (fun A B => ind F A * ind F B + 1/3 -
      (1/2 * ind F A + 1/2 * ind F B)) (by
    intro A B C
    unfold ind
    split_ifs <;> norm_num)
  have e : (avg (layer k s) fun A => avg (layer k (s \ A)) (fun B =>
      ind F A * ind F B + 1/3 - (1/2 * ind F A + 1/2 * ind F B))) =
      avg (layer k s) (fun A => ind F A * K k s (ind F) A + 1/3 -
      (1/2 * ind F A + 1/2 * avg (layer k (s \ A)) (ind F))) := by
    apply avg_congr
    intro A ha
    obtain ⟨ha,ca⟩ := mem_powersetCard.mp ha
    have m : (layer k (s \ A)).Nonempty := powersetCard_nonempty.mpr
      (by rw [card_sdiff_of_subset ha,ca]; omega)
    simp only [K,avg_sub,avg_add,avg_mul_left,avg_const m]
  rw [e, avg_sub, avg_add, avg_const n, avg_add, avg_mul_left, avg_mul_left,
    avg_disj_marginal s k k (by omega)] at hp
  linarith

end EK.Linear
