module

public import ChanPak.QuotientBasic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Size
public import ChanPak.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section


open Finset
open scoped Classical
noncomputable section
namespace ChanPak.Quotients

def hits (N u r b : ℕ) : Prop := (u*b ≡ r [MOD N]) ∨ (u*b+r ≡ 0 [MOD N])

def state (N b a r v u : ℕ) : Prop :=
  ((u*b ≡ r [MOD N]) ∧ (v*b+a ≡ 0 [MOD N])) ∨
  ((u*b+r ≡ 0 [MOD N]) ∧ (v*b ≡ a [MOD N]))

theorem advance {N b a r v u : ℕ} (s : state N b a r v u) :
    state N b r (a%r) u (v + a/r*u) := by
  have e : a/r*r + a%r = a := by rw [mul_comm, Nat.div_add_mod]
  rcases s with ⟨h,k⟩|⟨h,k⟩
  · refine Or.inr ⟨?_, h⟩
    rw [add_mul, mul_assoc]
    have z := ((h.mul_left (a/r)).add_left (v*b)).add_right (a%r)
    rw [add_assoc (v*b) (a/r*r), e] at z
    exact z.trans k
  · refine Or.inl ⟨?_, h⟩
    apply Nat.ModEq.add_right_cancel' (a/r*r)
    rw [add_mul, mul_assoc, add_assoc, ← mul_add, add_comm (a%r), e]
    simpa only [mul_zero, add_zero] using k.add (h.mul_left (a/r))

def box (N : ℕ) := Icc 1 N ×ˢ Icc 1 N
def weight (N : ℕ) (i : ℕ × ℕ) : ℝ :=
  (N : ℝ) / (i.1 * ((N.gcd i.1 : ℝ) * i.2))
def cost (N b : ℕ) (i : ℕ × ℕ) : ℝ :=
  if hits N i.1 (N.gcd i.1 * i.2) b then weight N i else 0

theorem nonneg (N b : ℕ) (i : ℕ × ℕ) : 0 ≤ cost N b i := by
  unfold cost weight
  split <;> positivity

theorem run_le {N b a r v u : ℕ} (hN : 0 < N) (hu : 0 < u) (har : r ≤ a)
    (h : u*a+v*r=N) (s : state N b a r v u) :
    (quotientSum a r : ℝ) ≤
      ∑ i ∈ (box N).filter (fun i => N.gcd i.1 * i.2 ≤ r), cost N b i := by
  induction r using Nat.strong_induction_on generalizing a v u with
  | ind r ih =>
    by_cases hr : r = 0
    · rw [hr, quotientSum_zero, Nat.cast_zero]
      exact sum_nonneg fun i _ => nonneg _ _ _
    have hr' := Nat.pos_of_ne_zero hr
    have hm := Nat.mod_lt a hr'
    have hn : (v+a/r*u)*r + u*(a%r) = N := by
      calc
        _ = u*(r*(a/r)+a%r)+v*r := by ring
        _ = N := by rw [Nat.div_add_mod, h]
    have hu' : 0 < v+a/r*u :=
      Nat.add_pos_right _ (Nat.mul_pos (Nat.div_pos har hr') hu)
    have recle := ih (a%r) hm hu' hm.le hn (advance s)
    have hit : hits N u r b := s.imp And.left And.left
    have hd : N.gcd u ∣ r := by
      have hu0 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right N u) b
      rcases hit with hs|hs
      · exact (hs.dvd_iff (Nat.gcd_dvd_left _ _)).mp hu0
      · exact (Nat.dvd_add_iff_right hu0).mpr (dvd_trans (Nat.gcd_dvd_left N u)
          (Nat.modEq_zero_iff_dvd.mp hs))
    have he := Nat.mul_div_cancel' hd
    let i := (u,r/N.gcd u)
    have hpair : N.gcd i.1 * i.2 = r := he
    have hau := Nat.le.intro h
    have haN := (Nat.le_mul_of_pos_left a hu).trans hau
    have hi : i ∈ box N := by
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨hu,(Nat.le_mul_of_pos_right u (hr'.trans_le har)).trans hau⟩,
        mem_Icc.mpr ⟨?_, (Nat.div_le_self _ _).trans (har.trans haN)⟩⟩
      exact Nat.div_pos (Nat.le_of_dvd hr' hd) (Nat.gcd_pos_of_pos_left _ hN)
    have hc : ((a/r : ℕ) : ℝ) ≤ cost N b i := by
      unfold cost
      rw [hpair, ite_eq_left (show hits N i.1 r b from hit)]
      unfold weight
      rw [← Nat.cast_mul, hpair]
      change ((a/r : ℕ) : ℝ) ≤ (N : ℝ) / ((u : ℝ) * r)
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast (show a/r*(u*r) ≤ N by
        rw [mul_left_comm, Nat.mul_comm (a/r)]
        exact (Nat.mul_le_mul_left u (Nat.mul_div_le a r)).trans hau)
    rw [quotientSum_step a r hr', Nat.cast_add]
    refine (add_le_add hc recle).trans ?_
    rw [← sum_insert (a := i) (by simp [hpair, hm.not_ge] : i ∉ (box N).filter
      (fun j => N.gcd j.1 * j.2 ≤ a%r))]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => nonneg _ _ _)
    exact insert_subset (mem_filter.mpr ⟨hi,hpair.le⟩) fun j hj =>
      mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2.trans hm.le⟩

end ChanPak.Quotients
