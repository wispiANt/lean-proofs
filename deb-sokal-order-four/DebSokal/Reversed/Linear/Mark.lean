module

public import DebSokal.Certificate.Propagation

/-!
# Marking a single lift

Distinguish one factor in an iteration and commute its lift past the other advances. A
one-factor lower bound then controls the term marked in the first state coordinate by the
length of the list times the unmarked term.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four.MarkTen

def m0 (H : Family) : Family := fun i j k l => (i:ℝ) • H (i-1) j k l
def liftF (a : ℝ) (H : Family) : Family := fun i j k l => lift a (H i j k l)

lemma adv_m0 (a : ℝ) (H : Family) :
    adv a (m0 H) = m0 (adv a H) + (1+a) • H := by
  funext i j k l p q r s
  cases i <;>
    simp only [adv,m0,Nat.cast_succ,Nat.cast_zero,
      Nat.succ_sub_one,lift_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

lemma commute {B : Quad} (h : Span B) (a b : ℝ) :
    lift a (lift b B) = lift b (lift a B) := by
  induction h with
  | zero => simp only [lift_zero]
  | atom => simp only [← lift_det,Three.A_swap a b]
  | add _ _ h g => simp only [lift_add,h,g]
  | mul _ _ h => simp only [lift_mul,h]

lemma up {H : Family} (h : Pos H) (a b : ℝ) :
    liftF b (adv a H) = adv a (liftF b H) := by
  funext i j k l
  simp only [liftF,adv,lift_add,lift_mul,commute (h i j k l).span b a]

lemma iter_sub (l : List ℝ) (H K : Family) : iter l (H-K) = iter l H - iter l K := by
  induction l generalizing H K with
  | nil => rfl
  | cons a l ih => rw [iter,adv_sub,ih,iter,iter]

lemma sublift {H P : Family} (h : Pos H) {a : ℝ} (ha : 0 < a)
    (e : Pos (liftF a H - (1+a) • P)) :
    Pos (adv a H - (1+a) • P) := by
  intro i j k l
  have u := e i j k l
  have v := (((((h (i+1) j k l).add ((h i (j+1) k l).mul ha.le)).add
    ((h i j (k+1) l).mul (sq_nonneg a))).add ((h i j k (l+1)).mul
    (pow_nonneg ha.le 3))).mul (by positivity : 0 ≤ 1+a))
  simp only [Pi.sub_apply,liftF,Pi.smul_apply] at u
  simp only [adv,Pi.sub_apply,Pi.smul_apply,add_sub_right_comm]
  exact u.add v

lemma marked {H P : Family} (h : Pos H) (e : ∀ a : ℝ, 0 < a → Pos (liftF a H - (1+a) • P))
    (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Positive ((l.length:ℝ) • iter l H 0 0 0 0 - iter l (m0 P) 0 0 0 0) := by
  induction l generalizing H P with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_smul,iter,m0,sub_zero]
    exact Positive.zero
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ht : ∀ a ∈ l, 0 < a := fun _ hu => hl _ (List.mem_cons_of_mem _ hu)
    have hp (b : ℝ) (hb : 0 < b) :
        Pos (liftF b (adv a H) - (1+b) • adv a P) := by
      rw [up h,← adv_mul,← adv_sub]
      exact (e b hb).adv_of ha.le
    have u := ih (h.adv_of ha.le) hp ht
    have v := (sublift h ha (e a ha)).iterating l ht 0 0 0 0
    rw [iter_sub,iter_mul] at v
    simp only [Pi.sub_apply,Pi.smul_apply] at v
    rw [List.length_cons,Nat.cast_succ,add_smul,one_smul,iter,iter,adv_m0,iter_add,iter_mul]
    simp only [Pi.add_apply,Pi.smul_apply]
    rw [add_sub_add_comm]
    exact u.add v

end DebSokal.Four.MarkTen
