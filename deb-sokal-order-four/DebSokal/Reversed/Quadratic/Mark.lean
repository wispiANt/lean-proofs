module

public import DebSokal.Reversed.Quadratic.Cone

/-!
# The cost of marking a cubic term

For a positive factor parameter `a`, the cubic weight `(1 + a) * a^3` equals `(1 + 1/a) *
a^4`. Apply the partial advance estimate to bound the marked contribution by the sum of `1
+ 1/a` over the factors times the unmarked value.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four.Charge
set_option maxHeartbeats 2000000

def cost (l : List ℝ) := (l.length : ℝ) + (l.map (fun a => a⁻¹)).sum

lemma cost_step (a : ℝ) (l : List ℝ) : cost (a::l) = cost l + (1+a⁻¹) := by
  simp only [cost,List.length_cons,Nat.cast_succ,List.map_cons,List.sum_cons]
  ring

lemma iter_sub (l : List ℝ) (H K : Family) : iter l (H-K) = iter l H - iter l K := by
  rw [sub_eq_add_neg,sub_eq_add_neg,← neg_one_smul ℝ K,iter_add,iter_mul,neg_one_smul]

lemma account {a : ℝ} (ha : 0 < a) (t : ℝ) (X Y Z : Quad) :
    (t+(1+a⁻¹)) • X - (Y + ((1+a)*a^3) • Z) =
      t • X - Y + (1+a⁻¹) • (X - a^4 • Z) := by
  have e : (1+a⁻¹)*a^4=(1+a)*a^3 := by
    rw [pow_succ, mul_left_comm,add_mul,inv_mul_cancel₀ ha.ne']
    ring
  rw [add_smul,smul_sub,← mul_smul,e]
  abel

/-- Marking one cubic term from a root is dominated by the unmarked
family multiplied by the sum of 1 + 1/a over all roots. -/
lemma Cone.mark {H} (h : Cone H) (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Positive (cost l • iter l H 0 0 0 0 - iter l (m3 H) 0 0 0 0) := by
  induction l generalizing H with
  | nil =>
    simp only [iter,cost,List.length_nil,Nat.cast_zero,List.map_nil,List.sum_nil,
      add_zero,m3,zero_smul,sub_zero]
    exact .zero
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ht : ∀ a ∈ l, 0 < a := fun _ hu => hl _ (List.mem_cons_of_mem _ hu)
    have p := ih (h.adv_mem ha) ht
    have q := (h.cut_mem ha).iter_pos l ht
    rw [cut,iter_sub,iter_mul] at q
    rw [cost_step,iter,iter,adv_m3,iter_add,iter_mul]
    simp only [Pi.add_apply,Pi.smul_apply]
    rw [account ha]
    exact p.add (q.mul (by positivity : 0 ≤ 1+a⁻¹))

end DebSokal.Four.Charge
