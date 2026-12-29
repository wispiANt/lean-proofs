module

public import Myers.Retain

@[expose] public section

/-! The local estimates. Charge a side only the lower bound
on Λ determined by the four counts, before combining the two sides of a
singleton quadrant. -/
open Finset Myers.Retain
namespace Myers.Small

def g (q i : ℕ) := (q-i).choose 3
def pay (a b A B : ℕ) :=
  max ((min a b + 1).choose 2) (2*a*b+A+B-(a+b).choose 2)
def fee (q a b A B : ℕ) :=
  eta q a b + (q-(a+b))*pay a b A B
def side (q a b A B C E : ℕ) :=
  a*C + b*E + g q (a+b) + phi q (C+E) + phi (q-a) E + phi (q-b) C + fee q a b A B

theorem flip (q a b A B C E : ℕ) : side q a b A B C E = side q b a B A E C := by
  simp only [side,fee,pay,eta, max_comm b a,min_comm b a,add_comm b a]
  ac_rfl

theorem row (p j x : ℕ) :
    p.choose 3 ≤ j*x + phi p x + (p-j).choose 3 := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    cases p with
    | zero => simp
    | succ p =>
      have e : phi (p+1) x = phi p x + (p.choose 2 - x) := sum_range_succ _ _
      rw [e, Nat.succ_sub_succ_eq_sub, Nat.succ_mul, Nat.choose_succ_succ' p 2,
        show 2+1 = (3:ℕ) by rfl]
      have := ih p
      omega

def ex (q a b : ℕ) : Prop :=
  a = 1 ∧ (q = 9 ∧ b = 2 ∨ q = 10 ∧ (b = 2 ∨ b = 3) ∨ q = 11 ∧ (b = 2 ∨ b = 3 ∨ b = 4))
instance (q a b : ℕ) : Decidable (ex q a b) := by unfold ex; infer_instance

def cert (q a b j : ℕ) : Prop :=
  j ≤ a ∧ g q j + 2*g q (a+b-j) ≤
    g q a + g q b + g q (a+b) + eta q a b + (q-(a+b))*(a+1).choose 2
instance (q a b j : ℕ) : Decidable (cert q a b j) := by unfold cert; infer_instance

theorem table : ∀ q a b : Fin 12, a.val ≤ b.val → b.val < q.val →
    ex q.val a.val b.val ∨ ∃ j : Fin 12, cert q.val a.val b.val j.val := by
  decide +kernel

theorem cert_all (q a b : ℕ) (hq : q ≤ 11) (hab : a ≤ b) (he : ¬ ex q a b) :
    ∃ j, cert q a b j := by
  by_cases h : b < q
  · obtain ⟨j,hj⟩ := (table ⟨q,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ hab h).resolve_left he
    exact ⟨j,hj⟩
  have h0 : g q (a+b) = 0 := by simp [g,show q-(a+b)=0 by omega]
  have h1 : g q b = 0 := by simp [g,show q-b=0 by omega]
  -- With the longer side outside the range, take j=a.
  exact ⟨a,le_rfl,by rw [Nat.add_sub_cancel_left,h1]; omega⟩

theorem generic {q a b A B C E : ℕ} (hq : q ≤ 11) (hab : a ≤ b) (he : ¬ ex q a b) :
    q.choose 3 ≤ side q a b A B C E := by
  obtain ⟨j,hj,h⟩ := cert_all q a b hq hab he
  have r1 := row q j (C+E)
  have r2 := row (q-a) (b-j) E
  have r3 := row (q-b) (a-j) C
  rw [show q-a-(b-j) = q-(a+b-j) by omega,
      Nat.sub_mul] at r2
  rw [show q-b-(a-j) = q-(a+b-j) by omega, Nat.sub_mul] at r3
  have hC := Nat.mul_le_mul_right C hj
  have hE := Nat.mul_le_mul_right E (hj.trans hab)
  have hP : (a+1).choose 2 ≤ pay a b A B := by
    unfold pay; rw [min_eq_left hab]; exact le_max_left _ _
  have hp := Nat.mul_le_mul_left (q-(a+b)) hP
  rw [mul_add] at r1
  unfold side fee
  unfold g at *
  omega

private theorem bill {q a b : ℕ} (e : ex q a b) (A B : ℕ) :
    q.choose 3 + g q 2 + 2*B ≤ 2*g q 1 + fee q a b A B ∨
    q = 11 ∧ b = 4 ∧ (B = 2 ∨ B = 3) ∧
      q.choose 3 + g q 2 + 2*B ≤ 2*g q 1 + fee q a b A B + (2*B-3) := by
  rcases e with ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩⟩ <;>
    norm_num [fee,pay,g,eta,Nat.choose] <;> omega

private theorem extra_bill (d B E A : ℕ) (h : B = 2 ∨ B = 3) :
    g 11 1 + (2*B-3) ≤ d*B + phi 10 B + g 11 (d+1) + fee 11 d 1 E A := by
  have e := row 10 8 B
  norm_num [Nat.choose] at e
  by_cases hd : 9 ≤ d
  · have := Nat.mul_le_mul_right B hd
    norm_num [g, Nat.choose]
    omega
  interval_cases d <;> norm_num [g,fee,pay,eta,Nat.choose] <;> omega

theorem paired {q a b d A B C E : ℕ} (e : ex q a b) :
    2*q.choose 3 ≤ side q a b A B C E + side q d a E A B C := by
  have ea := e.1
  subst a
  have cost : q.choose 3 + g q 2 + 2*B ≤ g q 1 + fee q 1 b A B +
      (d*B + phi (q-1) B + g q (d+1) + fee q d 1 E A) := by
    rcases bill e A B with le | ⟨rfl,_,hb,le⟩
    · have r : g q 1 ≤ d*B + phi (q-1) B + g q (d+1) := by
        unfold g
        rw [show q-(d+1) = q-1-d by omega]
        exact row _ _ _
      omega
    · have := extra_bill d B E A hb
      rw [show 11-1 = (10:ℕ) by rfl]
      omega
  have r1 : g q 1 ≤ b*E + phi (q-1) E + g q (1+b) := by
    unfold g
    rw [show q-(1+b) = q-1-b by omega]
    exact row _ _ _
  have r2 : q.choose 3 ≤ 2*(B+C) + phi q (B+C) + g q 2 := row _ _ _
  unfold side
  omega

private theorem options {q a b c d A B C E : ℕ} (hq : q ≤ 11) :
    q.choose 3 ≤ side q a b A B C E ∨
    (9 ≤ q ∧ a = 1 ∧ 2 ≤ b ∧ b ≤ 4 ∧
      2*q.choose 3 ≤ side q a b A B C E + side q d a E A B C) ∨
    (9 ≤ q ∧ b = 1 ∧ 2 ≤ a ∧ a ≤ 4 ∧
      2*q.choose 3 ≤ side q a b A B C E + side q b c B C E A) := by
  rcases le_total a b with h | h
  · by_cases e : ex q a b
    · right; left
      have := paired (d := d) (A := A) (B := B) (C := C) (E := E) e
      unfold ex at e
      exact ⟨by omega,by omega,by omega,by omega,this⟩
    · exact Or.inl (generic hq h e)
  · rw [flip q a b A B C E]
    by_cases e : ex q b a
    · right; right
      have := paired (d := c) (A := B) (B := A) (C := E) (E := C) e
      rw [flip q c b C B A E] at this
      unfold ex at e
      exact ⟨by omega,by omega,by omega,by omega,this⟩
    · exact Or.inl (generic hq h e)

theorem local_bound {q a b c d : ℕ} (A B C E : ℕ) (hq : q ≤ 11)
    (hn : 3*q ≤ a+b+c+d) :
    4*q.choose 3 ≤ side q a b A B C E + side q b c B C E A +
      side q c d C E A B + side q d a E A B C := by
  have f := @options q a b c d A B C E hq
  have g := @options q b c d a B C E A hq
  have h := @options q c d a b C E A B hq
  have i := @options q d a b c E A B C hq
  omega

end Myers.Small
