module
public import CrossMany.Tent
@[expose] public section
noncomputable section
open Real Finset
namespace CrossMany.Heights
variable {α : Type*} {S : Finset α} {i : α} {b l H : ℝ}
    {f g' : Finset α → ℝ} {D : Finset α → ℤ}

def mass (S : Finset α) (b : ℝ) (X : Finset α) := b^X.card*(1-b)^(S.card-X.card)
def avg (S : Finset α) (b : ℝ) (f : Finset α → ℝ) := ∑ X ∈ S.powerset, mass S b X*f X
def Height [DecidableEq α] (S : Finset α) (D : Finset α → ℤ) :=
  ∀ X ⊆ S, ∀ i ∈ S, D X ≤ D (insert i X) ∧ D (insert i X) ≤ D X+1

@[simp] theorem avg_empty (b : ℝ) (f : Finset α → ℝ) : avg ∅ b f = f ∅ := by
  simp [avg,mass]

theorem avg_insert [DecidableEq α] (hi : i ∉ S) (b : ℝ) (f : Finset α → ℝ) :
    avg (insert i S) b f = mix b (avg S b f) (avg S b (fun X => f (insert i X))) := by
  unfold avg mix mass
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro X hx
    have := card_le_card (mem_powerset.mp hx)
    rw [card_insert_of_notMem hi,show S.card+1-X.card = S.card-X.card+1 by omega,pow_succ]
    ring
  apply sum_congr rfl
  intro X hx
  rw [card_insert_of_notMem hi,card_insert_of_notMem (fun h => hi (mem_powerset.mp hx h)),
    Nat.add_sub_add_right,pow_succ]
  ring

@[simp] theorem avg_const (S : Finset α) (b c : ℝ) : avg S b (fun _ => c) = c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [avg_insert hi,ih]; unfold mix; ring

theorem avg_sub (S : Finset α) (b : ℝ) (f g : Finset α → ℝ) :
    avg S b (fun X => f X-g X) = avg S b f-avg S b g := by simp [avg,mul_sub,sum_sub_distrib]
theorem avg_mul (S : Finset α) (b c : ℝ) (f : Finset α → ℝ) :
    avg S b (fun X => c*f X) = c*avg S b f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mass_nn (b0 : 0 ≤ b) (b1 : b ≤ 1) (S X : Finset α) : 0 ≤ mass S b X := by
  have := sub_nonneg.mpr b1
  unfold mass; positivity

theorem avg_mono (b0 : 0 ≤ b) (b1 : b ≤ 1) (h : ∀ X ⊆ S, f X ≤ g' X) :
    avg S b f ≤ avg S b g' :=
  sum_le_sum fun X hx => mul_le_mul_of_nonneg_left (h X (mem_powerset.mp hx)) (mass_nn b0 b1 _ _)

theorem avg_abs (b0 : 0 ≤ b) (b1 : b ≤ 1) (S : Finset α) (f : Finset α → ℝ) :
    |avg S b f| ≤ avg S b (fun X => |f X|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun X _ => by rw [abs_mul,abs_of_nonneg (mass_nn b0 b1 S X)]

def moment (S : Finset α) (b l : ℝ) (D : Finset α → ℤ) :=
  avg S b fun X => exp (l*D X)
def deviation (S : Finset α) (b l : ℝ) (D : Finset α → ℤ) :=
  avg S b fun X => |exp (l*D X)-1|

theorem moment_pos (b0 : 0 < b) (b1 : b < 1) (S : Finset α) (l : ℝ) (D : Finset α → ℤ) :
    0 < moment S b l D := by
  have := sub_pos.mpr b1
  exact sum_pos (fun X _ => mul_pos (by unfold mass; positivity) (exp_pos _))
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩

theorem moment_error (b0 : 0 < b) (b1 : b < 1) (S : Finset α) (l : ℝ) (D : Finset α → ℤ) :
    |moment S b l D-1| ≤ deviation S b l D := by
  have u := avg_abs b0.le b1.le S (fun X => exp (l*D X)-1)
  rw [avg_sub _ _ _ (fun _ => 1),avg_const] at u
  exact u

theorem moment_step [DecidableEq α] (b0 : 0 < b) (b1 : b < 1) (lp : 0 < l) (h : Height (insert i S) D) :
    let D' := fun X => D (insert i X)
    moment S b l D ≤ moment S b l D' ∧
    moment S b l D' ≤ exp l*moment S b l D ∧
    |deviation S b l D'-deviation S b l D| ≤ moment S b l D'-moment S b l D := by
  let D' := fun X => D (insert i X)
  have e (X) (hx : X ⊆ S) := h X (hx.trans (subset_insert _ _)) i (mem_insert_self _ _)
  have u (X) (hx : X ⊆ S) : exp (l*D X) ≤ exp (l*D' X) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast (e X hx).1) lp.le)
  refine ⟨avg_mono b0.le b1.le u,?_,?_⟩
  · unfold moment
    rw [← avg_mul]
    apply avg_mono b0.le b1.le
    intro X hx
    rw [← exp_add,exp_le_exp]
    have v : (D' X:ℝ) ≤ D X+1 := by exact_mod_cast (e X hx).2
    change l*(D' X:ℝ) ≤ _
    nlinarith
  unfold moment deviation
  rw [← avg_sub,← avg_sub]
  apply (avg_abs b0.le b1.le _ _).trans
  apply avg_mono b0.le b1.le
  intro X hx
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [sub_sub_sub_cancel_right,abs_of_nonneg (sub_nonneg.mpr (u X hx))]
end CrossMany.Heights
