module

public import EK.Square
public import EMC.MomentsProj

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.Square
variable {α : Type*} [DecidableEq α] {k : ℕ} {s : Finset α}

omit [DecidableEq α] in
private lemma on_subtype (f : Finset α → ℝ) :
    avg (layer k s) f =
    avg (layer k (univ : Finset ↥s)) (fun X => f (X.map (Function.Embedding.subtype _))) := by
  have e : layer k s = (layer k (univ : Finset ↥s)).map
      (mapEmbedding (Function.Embedding.subtype _)).toEmbedding := by
    unfold layer
    rw [← powersetCard_map]
    exact congrArg (powersetCard k) attach_map_val.symm
  unfold avg
  rw [e, sum_map, card_map]
  rfl

theorem centered (hk : 0 < k) (hs : k < s.card) (c : α → ℝ)
    (hc : ∑ i ∈ s, c i = 0) :
    avg (layer k s) (fun X => lin c X ^ 2) =
    kap s.card k * ∑ i ∈ s, c i ^ 2 := by
  have hh : k < Fintype.card ↥s := by simpa
  have h : ∑ i : ↥s, c i = 0 := (sum_attach s c).trans hc
  rw [on_subtype]
  simp only [lin, sum_map, Function.Embedding.coe_subtype]
  have H := avg_lin_sq hk hh h
  rw [Fintype.card_coe] at H
  exact H.trans (congrArg (kap s.card k * ·) (sum_attach s (fun i => c i^2)))

omit [DecidableEq α] in
lemma shift_sum (s : Finset α) (c : α → ℝ) (r : ℝ) :
    ∑ i ∈ s, (c i+r)^2 =
    (∑ i ∈ s, c i^2) + 2*r*lin c s + s.card*r^2 := by
  simp_rw [add_sq, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum, lin]
  ring

def V (k : ℝ) := 2*k/(9*k-3)

theorem variance (hk : 0 < k) (hs : s.card = 3*k) (c : α → ℝ) (z : ℝ)
    (hz : lin c s = -z) :
    avg (layer k s) (fun X => (lin c X + z/3)^2) =
    V k * ((∑ i ∈ s, c i^2) - z^2/(3*k)) := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  let r := z/(3*k)
  have hr : (k:ℝ)*r = z/3 := by unfold r; field_simp
  have zero : ∑ i ∈ s, (c i + r) = 0 := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hs, Nat.cast_mul, Nat.cast_ofNat]
    change lin c s + 3*(k:ℝ)*r = 0
    rw [hz, mul_assoc, hr]
    ring
  have e := centered hk (show k < s.card by omega) _ zero
  have l : avg (layer k s) (fun X => lin (fun i => c i + r) X ^ 2) =
      avg (layer k s) (fun X => (lin c X + z/3)^2) := by
    apply avg_congr
    intro X hx
    rw [lin, sum_add_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hx).2, hr]
    rfl
  rw [l, shift_sum, hz, hs, Nat.cast_mul, Nat.cast_ofNat] at e
  rw [e]
  congr 1
  · unfold kap V
    rw [show 9*(k:ℝ)-3 = 3*(3*k-1) by ring]
    have hp : 0 < 3*(k:ℝ)-1 := by
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    field_simp
    ring
  · unfold r
    field_simp
    ring

theorem V_nonneg (hk : 0 < k) : 0 ≤ V k := by
  have : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact div_nonneg (by positivity) (by linarith)

def penalty (k : ℝ) (z : ℝ) := V k * (1/(k+1)+1/(3*k))*z^2

theorem penalty_nonneg (hk : 0 < k) (z : ℝ) : 0 ≤ penalty k z := by
  have := V_nonneg hk
  unfold penalty
  positivity

omit [DecidableEq α] in
lemma lin_cauchy (c : α → ℝ) (s : Finset α) (hs : 0 < s.card) :
    (lin c s)^2/s.card ≤ ∑ i ∈ s, c i^2 := by
  have pos : (0:ℝ) < s.card := by exact_mod_cast hs
  have nn : 0 ≤ ∑ i ∈ s, (c i + (-lin c s/s.card))^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [shift_sum] at nn
  field_simp at nn ⊢
  linarith

variable [Fintype α]

def cost (k : ℕ) (c : α → ℝ) (D X : Finset α) :=
  (lin c X + lin c D/3)^2 + penalty k (lin c D)

/-- Charge the conditional variance plus the loss in the second moment
due to the missing complement. -/
lemma cost_bound (hk : 0 < k) (hn : Fintype.card α = 4*k+1)
    (c : α → ℝ) (hc : ∑ i, c i = 0) {D : Finset α} (hd : D.card = k+1) :
    avg (layer k (univ \ D)) (cost k c D) ≤ V k * ∑ i, c i^2 := by
  have hs : (univ \ D).card = 3*k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hn, hd]
    omega
  have hz : lin c (univ \ D) = -lin c D := by
    unfold lin
    exact eq_neg_of_add_eq_zero_left ((sum_sdiff (subset_univ D)).trans hc)
  have all := sum_sdiff (f := fun i => c i^2) (subset_univ D)
  have h := lin_cauchy c D (by omega)
  rw [hd, Nat.cast_add, Nat.cast_one] at h
  have ne : (layer k (univ \ D)).Nonempty := powersetCard_nonempty.mpr (by omega)
  unfold cost
  rw [avg_add, avg_const ne, variance hk hs c _ hz, ← all, penalty]
  have := V_nonneg hk
  linear_combination V k * h

end EK.Square
