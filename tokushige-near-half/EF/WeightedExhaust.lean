module

public import EF.WeightedBudget

@[expose] public section

open Finset
noncomputable section
namespace EF.Weighted
open ThreeWise.General (width scale base scale_pos scale_bound base_ge budget_numeric)
open ThreeWise (Peak sparse_rank)
variable {q : ℝ} {n k d r t : ℕ} {F : Family (n+1)}

theorem cap_ratio (hw : 1 ≤ q) (hs : Right F) (hn : F.Nonempty)
    (hk : Peak F d k) {ρ : ℝ} (hf : freq q F ≤ ρ) :
    (1-d*ρ) * rel q F k ≤ 1-d*ThreeWise.z (n+1) k := by
  have hq : 0 < q := by linarith
  have he : deg q F (Fin.last n) ≤ ρ * weight q F := by
    rw [deg_last]
    exact (div_le_iff₀ (positive hq hn)).mp hf
  have h : d*k < n+1 := by
    obtain ⟨X,_,rfl,hsp⟩ := hk.attained
    exact sparse_rank (by omega) hsp
  exact (shadow_bound hq hs Fin.le_last hk.cap h he).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (z_compare hw (by omega) _) (Nat.cast_nonneg _)) _)

theorem zero_ratio (hw : 1 ≤ q) (hs : Right F) (hn : F.Nonempty)
    (hf : freq q F < 191/1000) (hb : 236/1000 * rel q F 0 ≤ 1) :
    rel q F 0 ≤ 1 := by
  have hq : 0 < q := by linarith
  have he : weight q F ≤ 1000/236 := by
    simp [rel,S] at hb
    linarith
  have lt : deg q F (Fin.last n) < 1 := by
    rw [deg_last]
    have := (div_lt_iff₀ (positive hq hn)).mp hf
    linarith
  have hd : ThreeWise.degree F (Fin.last n) = 0 := by
    by_contra! hh
    obtain ⟨A,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
    have h := single_le_sum (f := fun X : PointSet (n+1) => q^X.card)
      (fun _ _ => by positivity) ha
    exact lt.not_ge ((one_le_pow₀ hw).trans h)
  have sub : F ⊆ {∅} := by
    intro A ha
    have hh := ThreeWise.total_degree (E := F) hs Fin.le_last
    rw [hd,mul_zero] at hh
    rw [mem_singleton,← card_eq_zero]
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := Finset.card)
      (fun _ _ => Nat.zero_le _) ha).trans hh)
  simpa [rel,S,weight] using mono hq sub

theorem exhaust_four (hw : 1 ≤ q) (hr : 4 ≤ r) {G : Fin r → Family (n+1)}
    {K : Fin r → ℕ} (hu : UnionBound (n+1-t) G) (hs : ∀ i, Right (G i))
    (hb : M q r (n+1) t ≤ N q G)
    (hf : ∀ i, Small r q (freq q (G i)))
    (hn : ∀ i, (G i).Nonempty) (hk : ∀ i, Peak (G i) (width r) (K i)) :
    (∑ i, K i) = n+1-t := by
  have hq : 0 < q := by linarith
  have hwidth : r ≤ width r := by unfold width;omega
  choose X hx hc hsp using fun i => (hk i).attained
  have le := sparse_budget (b := width r) hs hu X hx hwidth (by omega) hsp
  simp_rw [hc] at le
  have bound (i) : base r * rel q (G i) (K i) ≤ 1-(width r:ℝ)*ThreeWise.z (n+1) (K i) := by
    have h : freq q (G i) ≤ 1/scale r := by
      rw [le_div_iff₀ (scale_pos r)]
      have h := ((hf i).2 hr).2.1
      change scale r * q * freq q (G i) < 1 at h
      linarith only [h,mul_le_mul_of_nonneg_right hw
        (mul_nonneg (scale_pos r).le (freq_nonneg hq (G i)))]
    simpa [base,div_eq_mul_inv] using cap_ratio hw (hs i) (hn i) (hk i) h
  apply budget_numeric hr le (fun i => rel q (G i) (K i)) (fun _ => rel_nn hq _ _)
    (fun lt j => budget_increment hw (by omega) lt hb j) bound
  intro i hi
  rw [hi]
  apply zero_ratio hw (hs i) (hn i) (hf i).1.1
  have h := bound i
  rw [hi,ThreeWise.z_zero,mul_zero,sub_zero] at h
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [base_ge hr]) (rel_nn hq _ _)) h
end EF.Weighted
