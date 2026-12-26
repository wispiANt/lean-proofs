module
public import CrossMany.LeakCost
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal EMC Real
open ThreeWise (degree count bin)
namespace CrossMany
variable {r n t k j : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε s : ℝ}
    {a : Fin r → ℕ}
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)
local notation "w" => oddsVec p
local notation "ℓ" => H r ε ^ 3
local notation "N" => H r ε ^ 18
local notation "E₀" => leaks p θ ε a G
local notation "T" => scale p G a

theorem layers_cap {m b : ℕ} {F : Family m} (v : ℝ) (f : ∀ X ∈ F, X.card ≤ b) :
    weight v F = ∑ j ∈ range (b+1), (count F j:ℝ)*v^j := by
  rw [layers _ _ (le_max_left m b)]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ (le_max_right m b)))
  intro j _ hj
  have e : layer j univ ∩ F = ∅ := by
    apply eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨u,y⟩ := mem_inter.mp hx
    exact hj (mem_range.mpr (Nat.lt_succ_of_le ((mem_powersetCard.mp u).2 ▸ f X y)))
  simp [count,e]

theorem partial_weight {m b : ℕ} {F : Family m} {v : ℝ} (hv : 0 < v) :
    ∑ j ∈ range (b+1), (count F j:ℝ)*v^j ≤ weight v F := by
  rw [layers _ _ (le_max_left m b)]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (le_max_right m b)))
    fun _ _ _ => by positivity

def leakage (p : Fin r → ℝ) (θ ε : ℝ) (a : Fin r → ℕ) (G : Fin r → Family (n+1))
    (k : ℕ) (i : Fin r) :=
  weight (oddsVec p i) (leaks p θ ε a G i k)/S (oddsVec p i) (n+1) (a i)

namespace Deep
variable (h : Deep r ε p θ t n G a s)
include h

theorem layer_cost (i : Fin r) (hi : ActiveRow (H r ε) (n+1) (a i)) (hj : j ≤ a i+ℓ) :
    2*(1/(8*K))^2*(∑ k ∈ range N, (count (E₀ i k) j:ℝ)*(w i)^j) ≤
      (if j ≤ a i then missing (G i) (w i) j else 0) +
      K^5*((count ((G i).filter (fun X => a i < X.card)) j:ℝ)*(w i)^j) +
      exp (-(K^5))*topAtom (w i) (n+1) j := by
  have hw : 0 < w i := odds_pos (h.valid i)
  rw [← sum_mul,← mul_assoc]
  split
  next l =>
    have v := h.leak_info i hi hj 0
    rw [neg_zero,exp_zero] at v
    have e := mul_le_mul_of_nonneg_right v (pow_pos hw j).le
    unfold missing topAtom
    apply le_trans _ (le_add_of_nonneg_right (by unfold bin; positivity))
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    linarith
  next l =>
    have eq : layer j univ ∩ (G i).filter (fun X => a i < X.card) = layer j univ ∩ G i := by
      ext X
      simp only [mem_inter,mem_filter]
      exact ⟨fun g => ⟨g.1,g.2.1⟩, fun g => ⟨g.1,g.2,by
        rw [(mem_powersetCard.mp g.1).2]; omega⟩⟩
    have e := mul_le_mul_of_nonneg_right (h.leak_info i hi hj (K^5)) (pow_pos hw j).le
    have u : (count ((G i).filter (fun X => a i < X.card)) j) = count (G i) j := by rw [count,eq]; rfl
    rw [u,topAtom]
    linarith [(show 0 ≤ (count (G i) j:ℝ)*(w i)^j by positivity)]

theorem row_leak (i : Fin r) :
    2*(1/(8*K))^2*(∑ k ∈ range N, leakage p θ ε a G k i) ≤
      loss (w i) (G i) (a i)+K^5*gain (w i) (G i) (a i)+T/K^4 := by
  classical
  have hw : 0 < w i := odds_pos (h.valid i)
  have sp := S_pos hw (n+1) (a i)
  have e := h.scale_pos
  by_cases hi : ActiveRow (H r ε) (n+1) (a i)
  case neg =>
    have z (k) : E₀ i k = ∅ := by simp [leaks,hi]
    simp only [leakage,z,weight,sum_empty,zero_div,sum_const_zero,mul_zero]
    exact add_nonneg (add_nonneg (h.loss_nn i) (mul_nonneg (by positivity) (h.gain_nn i)))
      (div_nonneg e.le (by positivity))
  have eq (k) : weight (w i) (E₀ i k) =
      ∑ j ∈ range (a i+ℓ+1), (count (E₀ i k) j:ℝ)*(w i)^j :=
    layers_cap _ fun X hx => (mem_filter.mp hx).2.2.1
  unfold leakage
  rw [← sum_div,← mul_div_assoc,div_le_iff₀ sp]
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  apply (sum_le_sum (fun j hj => h.layer_cost i hi (Nat.le_of_lt_succ (mem_range.mp hj)))).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter]
  have eq' : (range (a i+ℓ+1)).filter (· ≤ a i) = range (a i+1) := by ext; simp; omega
  rw [eq',loss,gain,add_mul,add_mul,div_mul_cancel₀ _ sp.ne',mul_assoc _ (_ / _),
    div_mul_cancel₀ _ sp.ne']
  apply add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (partial_weight hw) (by positivity)))
  change exp (-(K^5))*S (w i) (n+1) (a i+ℓ) ≤ _
  apply (mul_le_mul_of_nonneg_left (h.tail_shift i hi ℓ) (exp_pos _).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.overhead sp.le

theorem common :
    ∃ k < N, ∑ i, leakage p θ ε a G k i ≤ T/K^10 := by
  have k0 := h.pos
  have e := h.scale_pos
  have v := sum_le_sum (s := univ) (fun i _ => h.row_leak i)
  rw [← mul_sum,sum_comm,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  change _ ≤ losses p G a + K^5*gains p G a + _ at v
  have g : 0 ≤ gains p G a := sum_nonneg fun i _ => h.gain_nn i
  have l : 0 ≤ losses p G a := sum_nonneg fun i _ => h.loss_nn i
  have f : (r:ℝ) ≤ K^4 := (cutoff_gaps h.rows h.valid h.root h.eps h.drift_le).1.trans
    (by simpa using h.pow (by decide : 1 ≤ 4))
  have x : (r:ℝ)*(T/K^4) ≤ T := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right f e.le).trans_eq (mul_comm _ _)
  have y : losses p G a + K^5*gains p G a ≤ K^5*T := by
    unfold scale
    nlinarith [one_le_pow₀ h.one (n := 5)]
  by_contra! no
  have q := sum_le_sum (s := range N) fun k hk => (no k (mem_range.mp hk)).le
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow] at q
  have bound := (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2*(1/(8*K))^2)).trans
    (v.trans (add_le_add y x))
  field_simp at bound
  linarith only [bound,mul_le_mul_of_nonneg_right h.big (pow_pos k0 5).le,one_le_pow₀ h.one (n := 5)]
end Deep
end CrossMany
