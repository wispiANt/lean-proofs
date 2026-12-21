module

public import DebSokal.Certificate.Propagation

/-!
# A second square correction for the forward expansion

Pair the zeroth and second state coordinates against two copies of the first. Moving this
correction through the factor updates produces a multiple of `(a - b)^2`. The contribution
at the zero state is nonnegative after any positive root list.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four.Fwd
set_option maxHeartbeats 2400000

def m0 (H : Family) : Family := fun i j k l => (i:ℝ) • H (i-1) j k l

lemma adv_m0 (a : ℝ) (H : Family) :
    adv a (m0 H) = m0 (adv a H) + ((1+a)*a^0) • H := by
  funext i j k l p q r s
  cases i <;>
    simp only [adv,m0,Nat.cast_succ,Nat.cast_zero,
      Nat.succ_sub_one,lift_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

def Q (H : Family) := m0 (m2 H) - m1 (m1 H)
def J (b : ℝ) (H : Family) := (1:ℝ) • m2 H + b^2 • m0 H - (2*b) • m1 H

lemma adv_Q (a : ℝ) (H : Family) :
    adv a (Q H) = Q (adv a H) + (1+a) • J a H := by
  unfold Q J
  rw [adv_sub,adv_m0,adv_m2,adv_m1,adv_m1]
  funext i j k l p q r s
  simp only [m0,m1,m2,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma adv_J (a b : ℝ) (H : Family) :
    adv a (J b H) = J b (adv a H) + ((1+a)*(a-b)^2) • H := by
  unfold J
  rw [adv_sub,adv_add,adv_mul,adv_mul,adv_mul,adv_m0,adv_m1,adv_m2]
  funext i j k l p q r s
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma pair_square {H : Family} (h : Pos H) {b : ℝ} (_hb : 0 < b)
    (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Positive (iter l (J b H) 0 0 0 0) := by
  induction l generalizing H with
  | nil =>
    simp only [iter,J,m0,m1,m2,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      Nat.cast_zero,zero_smul,smul_zero,add_zero,sub_zero]
    exact Positive.zero
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ht : ∀ a ∈ l, 0 < a := fun _ hu => hl _ (List.mem_cons_of_mem _ hu)
    rw [iter,adv_J,iter_add,iter_mul]
    exact (ih (h.adv_of ha.le) ht).add ((h.iterating l ht 0 0 0 0).mul
      (by positivity : 0 ≤ (1+a)*(a-b)^2))

lemma square_sum {H : Family} (h : Pos H) (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Positive (iter l (Q H) 0 0 0 0) := by
  induction l generalizing H with
  | nil =>
    simp only [iter,Q,m0,m1,m2,Pi.sub_apply,Nat.cast_zero,zero_smul,sub_zero]
    exact Positive.zero
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ht : ∀ a ∈ l, 0 < a := fun _ hu => hl _ (List.mem_cons_of_mem _ hu)
    rw [iter,adv_Q,iter_add,iter_mul]
    exact (ih (h.adv_of ha.le) ht).add ((pair_square h ha l ht).mul
      (by positivity : 0 ≤ 1+a))

end DebSokal.Four.Fwd
