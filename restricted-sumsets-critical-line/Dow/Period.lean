module

public import Dow.Basic

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Near periods in prime order. The proof counts correlations and applies
Cauchy–Davenport inside the ball of radius half the smaller cardinality. -/

open Finset
open scoped Pointwise
namespace Dow

variable {p : ℕ} [Fact p.Prime]

private theorem ball_growth {P : ℕ → Finset (ZMod p)}
    (hne : ∀ i, (P i).Nonempty) (hadd : ∀ i, P i + P 1 ⊆ P (i+1))
    (a : ℕ) (hlt : ∀ i ≤ a, (P i).card < p) :
    a * ((P 1).card - 1) + 1 ≤ (P a).card := by
  induction a with
  | zero => simpa using card_pos.mpr (hne 0)
  | succ a ih =>
    have h := (ZMod.cauchy_davenport (Fact.out : p.Prime) (hne a) (hne 1)).trans
      (card_le_card (hadd a))
    have ht := hlt (a+1) le_rfl
    have ho := ih fun i hi => hlt i (by omega)
    have := card_pos.mpr (hne 1)
    rw [Nat.succ_mul]
    omega

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem correlation_sum (H : Finset G) :
    ∑ t : G, (H.filter fun x => x + t ∈ H).card = H.card * H.card := by
  simp only [card_filter]
  rw [sum_comm]
  have h (x : G) : ∑ t : G, (if x+t ∈ H then 1 else 0 : ℕ) = H.card := by
    rw [← card_filter]
    exact card_bij (fun t _ => x+t) (fun _ ht => (mem_filter.mp ht).2)
      (fun _ _ _ _ he => add_left_cancel he)
      (fun y hy => ⟨y-x, by simp [hy], by simp⟩)
  simp [h]

theorem card_le_of_half_loss (H T : Finset G) (hH : H.Nonempty)
    (ht : ∀ t ∈ T, 2 * loss H t ≤ H.card) : T.card ≤ 2 * H.card := by
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hH)
  calc
    _ = ∑ _t ∈ T, H.card := by simp
    _ ≤ ∑ t ∈ T, 2 * (H.filter fun x => x+t ∈ H).card := by
      apply sum_le_sum
      intro t h
      have hb := ht t h
      unfold loss at hb
      have hc := H.card_filter_add_card_filter_not (fun x => x+t ∈ H)
      omega
    _ ≤ ∑ t : G, 2 * (H.filter fun x => x+t ∈ H).card :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← mul_sum, correlation_sum, mul_assoc]

theorem loss_compl (H : Finset G) (s : G) : loss Hᶜ s = loss H s := by
  conv_rhs => rw [← loss_neg H s]
  unfold loss
  apply card_bij (fun t _ => t+s)
  · intro t ht
    simp at ht
    simp [ht]
  · exact fun _ _ _ _ he => add_right_cancel he
  · intro y hy
    simp at hy
    exact ⟨y-s, by simp [hy, sub_eq_add_neg], by simp⟩

def nearPeriods (H : Finset G) (w : ℕ) : Finset G :=
  univ.filter fun t => loss H t ≤ w

@[simp] theorem mem_nearPeriods {H : Finset G} {w : ℕ} {t : G} :
    t ∈ nearPeriods H w ↔ loss H t ≤ w := by simp [nearPeriods]

private theorem nearPeriods_small (H : Finset (ZMod p)) {w : ℕ}
    (hw : 0 < w) (hlo : 4*w ≤ H.card) (hhi : 2*H.card < p) :
    (nearPeriods H w).card ≤ 1 + 8*w := by
  let a := H.card / (2*w)
  let P := fun i : ℕ => nearPeriods H (i*w)
  have hne (i) : (P i).Nonempty := ⟨0, by simp [P, loss_zero]⟩
  have ha : a * (2*w) ≤ H.card := Nat.div_mul_le_self _ _
  have hb (i) (hi : i ≤ a) : (P i).card ≤ 2 * H.card := by
    apply card_le_of_half_loss H _ (card_pos.mp (by omega))
    intro t ht
    calc
      _ ≤ 2 * (i*w) := Nat.mul_le_mul_left _ (mem_nearPeriods.mp ht)
      _ = i*(2*w) := by ring
      _ ≤ _ := le_trans (Nat.mul_le_mul_right _ hi) ha
  have hc := ball_growth hne (by
    intro i t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ht
    simp only [P, mem_nearPeriods] at hx hy ⊢
    rw [add_mul]
    exact (loss_add H x y).trans (Nat.add_le_add hx hy)) a
      (fun i hi => (hb i hi).trans_lt hhi)
  simp only [P, one_mul] at hc
  have hd := hb a le_rfl
  unfold P at hd
  have he : H.card < (a+1)*(2*w) := by
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*w)).mp (Nat.lt_succ_self a)
  have hf : 2 ≤ a := by
    unfold a
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  by_contra! hg
  have hh := Nat.mul_le_mul_left a (show 8*w ≤ (nearPeriods H w).card - 1 by omega)
  have hi := Nat.mul_le_mul_right w hf
  nlinarith

theorem card_nearPeriods (H : Finset (ZMod p)) {w : ℕ}
    (hw : 0 < w) (hlo : 4*w ≤ H.card) (hhi : 4*w + H.card ≤ p) :
    (nearPeriods H w).card ≤ 1 + 8*w := by
  by_cases hs : 2 * H.card < p
  · exact nearPeriods_small H hw hlo hs
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hc : Hᶜ.card = p - H.card := by rw [card_compl, ZMod.card]
  have h := nearPeriods_small Hᶜ hw (by omega) (by omega)
  simpa [nearPeriods, loss_compl] using h

omit [Fintype G] in
/-- Iterated sums inherit a linear bound for the loss relative to the
corresponding multiple of the anchor. -/
theorem loss_iterated (H V : Finset G) (x : G) (w j : ℕ)
    (h : ∀ t ∈ V, loss H (t - x) ≤ w) :
    ∀ t ∈ j • V, loss H (t - j • x) ≤ j*w := by
  induction j with
  | zero => simp [loss_zero]
  | succ j ih =>
    rw [succ_nsmul, succ_nsmul, Nat.succ_mul]
    intro t ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp ht
    rw [show a + b - (j • x + x) = (a-j • x)+(b-x) by abel]
    exact (loss_add H _ _).trans (Nat.add_le_add (ih a ha) (h b hb))

/-- Small support for the Fourier moment. -/
theorem card_iterated (H V : Finset (ZMod p)) (x : ZMod p) {w j : ℕ}
    (h : ∀ t ∈ V, loss H (t - x) ≤ w) (hw : 0 < j*w)
    (hlo : 4*(j*w) ≤ H.card) (hhi : 4*(j*w) + H.card ≤ p) :
    (j • V).card ≤ 1 + 8*(j*w) := by
  refine le_trans ?_ (card_nearPeriods H hw hlo hhi)
  apply card_le_card_of_injOn (fun t => t - j • x)
  · intro t ht
    exact mem_nearPeriods.mpr (loss_iterated H V x w j h t ht)
  · exact fun _ _ _ _ he => sub_left_inj.mp he

end Dow
