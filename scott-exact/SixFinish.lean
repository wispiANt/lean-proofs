module

public import SixLocal

@[expose] public section

/-! Assemble local checks with the rank-six pointwise criterion. -/
open Set
noncomputable section
namespace TwoColours.Six

variable {C : Clock 6} {A B : ℕ → ℝ} {v p : ℝ} {dh dy m R S : ℝ → ℝ}

private lemma scale_two (ht : C.τ = tau) (hv : v ∈ Ioo (0:ℝ) 1) :
    scaleB C m 2 v * Cells.factor C v = c6 v (C.h v) (m v) := by
  have h0 := hv.1
  have he : v * Cells.factor C v = max v (C.h v/(3*(1-eta C v))) := by
    rw [Cells.factor,mul_max_of_nonneg _ _ h0.le,mul_one]
    congr 1
    rw [show 3*v*(1-eta C v) = 3*(1-eta C v)*v by ring]
    field_simp
  rw [scaleB,← mul_div_right_comm,mul_assoc _ v _,he,ratio,ht]
  rfl

private lemma many_of_local (ht : C.τ = tau) (ha : AntitoneOn S (Ico 0 1))
    (hsh : Shape C R (z C))
    (hl : ∀ v ∈ Ioo (0:ℝ) 1, Local A B v (C.h v) (dh v) (R v) (m v) (S v)) :
    ManyTest C R (z C) dh m (1/4) 0.36 0.12 := by
  apply Cells.many (E := 1) (by decide) hsh (by constructor <;> norm_num)
    (fun v hv => (hl v hv).cap) (fun v hv h => False.elim ((not_lt.mpr h) hv.2))
    (by norm_num) (by norm_num) S
  · intro v hv _ p hp hvp
    exact (hl p hp).suffix.trans (ha (Ioo_subset_Ico_self hv) (Ioo_subset_Ico_self hp) hvp)
  · intro v hv _
    rw [scale_two ht hv,show ((6:ℕ):ℝ) - 2 = 4 by norm_num,
      show 4*eta C v/2 = 2*eta C v by ring]
    exact (hl v hv).manyE
  · intro v hv _
    rw [ratio,ht]
    exact (hl v hv).manyL
  · intro v hv _ k hk _
    rw [z,ite_eq_right (show k ≠ 0 by omega)]
    exact le_mul_of_one_le_right (survival_nn C (Ioo_subset_Icc_self hv)) (by norm_num)
  · norm_num

private lemma early_of_local (hs : SmoothClock C dh dy m) (ht : C.τ = tau)
    (ha : AntitoneOn S (Ico 0 1)) (anti : AntitoneOn (eta C) (Ico 0 1))
    (hl : ∀ v ∈ Ioo (0:ℝ) 1, Local A B v (C.h v) (dh v) (R v) (m v) (S v))
    {j : ℕ} (hj : j < 5) (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hvp : v ≤ p) :
    charge j (scaleB C m 1 v) (eta C v) (dh v) (1-v)
      (if j=0 then 0 else R p*(1-p)^(j+1)*(eta C p)^j) ≤ A j := by
  have he : scaleB C m 1 v = b6 v (C.h v) (m v) := by
    rw [scaleB,pow_one,ratio,ht]; rfl
  have hb := (hl v hv).early j hj
  rw [← he] at hb
  apply le_trans _ hb
  have hq := sub_pos.mpr hv.2
  have hq' := sub_pos.mpr hp.2
  have hy := eta_nn C hp
  have hR := (hl p hp).nn
  have hb0 := hs.scale_nn 1 hv
  have hd := hs.dh_nn hv
  have h1 : 0 ≤ 1-eta C v := by
    have hcap : eta C v ≤ 1/4 := (hl v hv).cap
    linarith
  rw [show y v (C.h v) = eta C v from rfl]
  unfold charge
  gcongr ?_ * (_ + _ * ?_ / _)
  split
  · exact le_rfl
  next hj0 =>
    have hη := anti (Ioo_subset_Ico_self hv) (Ioo_subset_Ico_self hp) hvp
    have hS : R p * eta C p * (1-p)^2 ≤ S v :=
      (hl p hp).suffix.trans (ha (Ioo_subset_Ico_self hv) (Ioo_subset_Ico_self hp) hvp)
    calc
      _ = R p * eta C p * (1-p)^2 * ((1-p)*eta C p)^(j-1) := by
        rw [mul_pow,show j+1 = j-1+2 by omega,pow_add,show (eta C p)^j =
          (eta C p)^(j-1)*eta C p by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
        ring
      _ ≤ _ := by
        have hS0 := (show 0 ≤ R p * eta C p * (1-p)^2 by positivity).trans hS
        gcongr

theorem finish {A B : ℕ → ℝ} {h0 : ℝ} {S : ℝ → ℝ} (hz : 0 < h0)
    (ha : AntitoneOn S (Ico 0 1))
    (h : Segment (fun v h d R => 0 < v → Regular v h d ∧ Local A B v h d R
      (growth v h d) (S v)) 0 1 h0 1)
    (hn : ∀ j < 5, 0 ≤ A j)
    (ht : (∑ j ∈ Finset.range 5, (A j+B j)) ≤ 127/128) : Weighted 6 := by
  obtain ⟨D,R,hτ,hD⟩ := assemble (P := fun v h d R =>
    Local A B v h d R (growth v h d) (S v)) hz h
  let C := D.clock (by decide)
  have hl (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
      Local A B v (C.h v) (D.dh v) (R v) (D.m v) (S v) := by
    rw [(hD v hv).1]
    exact (hD v hv).2
  have hc : C.τ = tau := hτ
  have anti : AntitoneOn (eta C) (Ico 0 1) := D.anti
  have nn : ∀ v ∈ Ioo (0:ℝ) 1, 0 ≤ R v := fun v hv => (hl v hv).nn
  have hs : SmoothClock C D.dh D.dy D.m := D.smooth (by decide)
  apply point hs anti nn _ _ (many_of_local hc ha (shape anti nn) hl) A B hn
    (fun _ hj _ hv _ hp hvp => early_of_local hs hc ha anti hl hj hv hp hvp) _ ht
  · intro p hp
    rw [hc]; exact tau_budget (Ioo_subset_Ico_self hp)
  · intro p hp hp'
    rw [hc]
    exact ((hl p hp).price hp').sound (by decide) (div_pos hp.1 (sub_pos.mpr hp.2))
      (tau_mem (Ioo_subset_Ico_self hp)).1
  · intro j hj p hp
    rw [ratio,hc]
    exact (hl p hp).late j hj

end TwoColours.Six
