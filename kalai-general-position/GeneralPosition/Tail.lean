module

public import GeneralPosition.Plan
public import GeneralPosition.Initial
public import GeneralPosition.BasicBounds

@[expose] public section

open Finset
namespace Cascade.Failure
open Scalar
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

def above (c : ℕ) := univ.filter fun i => c ≤ f.rank i
def tail (e : ℕ) := ∑ i, (f.rank i - e)

theorem cost_bound (J : Finset (Fin r)) (e : ℕ) :
    (∑ i ∈ J, (f.rank i+1)) ≤ f.tail e + (e+1)*J.card := by
  have he := sum_le_sum (s := J) (f := fun i => f.rank i+1)
    (g := fun i => (f.rank i-e)+(e+1)) (fun _ _ => by omega)
  rw [sum_add_distrib (f := fun i => f.rank i-e),sum_const,smul_eq_mul,mul_comm J.card] at he
  exact he.trans (Nat.add_le_add_right (sum_le_sum_of_subset_of_nonneg
    (f := fun i => f.rank i-e) (subset_univ J) (fun _ _ _ => Nat.zero_le _)) _)

theorem update_tail {c e T P : ℕ} (hc : 1 ≤ c) (he : c ≤ e)
    (hp : f.tail e ≤ P) (ht : (f.above c).card ≤ T) :
    f.tail (c-1) ≤ P+(e-c+1)*T := by
  have h : ∀ i, f.rank i-(c-1) ≤ (f.rank i-e) + if c ≤ f.rank i then e-c+1 else 0 :=
    fun i => by split <;> omega
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm _ (e-c+1)]
  exact Nat.add_le_add hp (Nat.mul_le_mul_left _ ht)

theorem no_plan {c b M : ℕ} (hb : transverse f.X f.x ≤ b)
    (J : Finset (Fin r)) (hj : J.Nonempty) (hr : J ⊆ f.above c)
    (hc : ∑ i ∈ J, (f.rank i+1) ≤ transverse f.X f.x+1)
    (hm : M + ∑ i ∈ J, (f.rank i+1) ≤ f.U.ncard)
    (ps : List (ℕ × List ℕ)) (hp : plan b c ps J.card M (cap b c+1) = true) : False := by
  obtain ⟨L,hL,he⟩ := f.initial J hc
  obtain ⟨i,hi⟩ := hj
  have hc' : c ≤ d+1 := ((mem_filter.mp (hr hi)).2).trans (Nat.sub_le _ _)
  have hf := f.ground_floor J hc' (fun j h => (mem_filter.mp (hr h)).2)
  obtain ⟨S,hs⟩ := hL.edge i hi
  have h := plan_sound hb ps hL (f.ground_sub J) hf (Nat.le_of_add_le_add_right
    (hm.trans_eq he.symm)) hp hi hs
  exact (Nat.not_succ_le_self _) (h.trans (min_le_right _ _))

theorem exit_supply {c a : ℕ} (ha : a ≤ transverse f.X f.x)
    (h : (∑ i ∈ f.above c, f.rank i) < 2*a) :
    2*a+1-(c*(c-1)/2) ≤ f.U.ncard := by
  have he : 3 * transverse f.X f.x ≤ (∑ i, rowRank (f.A i)) + c.choose 2 := by
    by_contra! hn
    have hz := f.exit c hn
    exact (h.trans_le (Nat.mul_le_mul_left 2 ha)).not_ge hz
  rw [Nat.choose_two_right] at he
  rw [f.count]
  omega

theorem step_sound {a b n P c e T : ℕ} (ha : a ≤ transverse f.X f.x)
    (hb : transverse f.X f.x ≤ b) (hn : n ≤ f.U.ncard) (hp : f.tail e ≤ P)
    {ps : List (ℕ × List ℕ)} (h : step a b n P c e T ps = true) :
    (f.above c).card ≤ T ∧ f.tail (c-1) ≤ P+(e-c+1)*T ∧
      max n (2*a+1-c*(c-1)/2) ≤ f.U.ncard := by
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,he,_,hl,hm,hx⟩,hplan⟩ := h
  have ht : (f.above c).card ≤ T := by
    by_contra! hT
    obtain ⟨J,hj,hcard⟩ := exists_subset_card_eq hT
    rw [Nat.succ_eq_add_one] at hcard
    have hcst := (f.cost_bound J e).trans (Nat.add_le_add_right hp _)
    rw [hcard] at hcst
    rw [← hcard] at hplan
    apply f.no_plan hb J (card_pos.mp (by omega)) hj (by omega) _ ps hplan
    rw [hcard]
    omega
  refine ⟨ht,f.update_tail hc he hp ht,max_le hn (f.exit_supply ha ?_)⟩
  have hcost := f.cost_bound (f.above c) e
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,add_mul,one_mul] at hcost
  have := Nat.mul_le_mul_left e ht
  omega

theorem supply_start {a : ℕ} (ha : a ≤ transverse f.X f.x) :
    a+up (707*a) 1000+1 ≤ f.U.ncard := by
  have h := f.certified_start.1
  unfold up
  omega

theorem rank_limit {b n B : ℕ} (hb : transverse f.X f.x ≤ b)
    (hn : n ≤ f.U.ncard) (ht : cap b (B+1) < (n-(B+1))*(B+1)*(B+2))
    (i : Fin r) : f.rank i ≤ B := by
  by_contra! h
  let s := f.rank i
  let N := f.U.ncard
  let m := transverse f.X f.x
  let j := B+1
  have hjs : j ≤ s := h
  have hx : s*(s+1) ≤ m-s := f.rank_cap i
  have hs : s < m := f.rank_lt i
  have hp : m+1 ≤ N := f.pool_min
  have he : (n-j)*j ≤ (N-s)*s := by
    apply (Nat.mul_le_mul_right j (Nat.sub_le_sub_right hn j)).trans
    have h1 : N-j+j = N := by omega
    have h2 : N-s+s = N := by omega
    have h3 : j+s ≤ N := by nlinarith [show m-s+s=m by omega]
    nlinarith [Nat.mul_le_mul hjs h3, Nat.mul_le_mul_right j (le_refl (N-j))]
  have hc : s*(s+1)*(N-s) ≤ (m-s)*(m-s+1) := f.common i
  have hu : m-s ≤ b-j := tsub_le_tsub hb hjs
  apply ht.not_ge
  apply (Nat.mul_le_mul he (Nat.add_le_add_right hjs 1)).trans
  rw [mul_assoc,mul_comm (N-s)]
  exact hc.trans (Nat.mul_le_mul hu (Nat.add_le_add_right hu _))

theorem tail_start {a b n B : ℕ} (ha : a ≤ transverse f.X f.x)
    (hb : transverse f.X f.x ≤ b) (hn : n ≤ f.U.ncard)
    (ht : cap b (B+1) < (n-(B+1))*(B+1)*(B+2)) :
    f.tail B ≤ 0 ∧ max n (2*a+1-tri B) ≤ f.U.ncard := by
  have hl := f.rank_limit hb hn ht
  have he := f.exit_max B hl
  rw [Nat.choose_two_right,Nat.add_sub_cancel,mul_comm (B+1)] at he
  refine ⟨le_of_eq (sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hl i)),max_le hn ?_⟩
  unfold tri
  rw [f.count]
  omega

end
end Cascade.Failure
