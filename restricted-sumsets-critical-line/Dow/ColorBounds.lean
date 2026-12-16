module

public import Dow.Color
public import Dow.Transport

@[expose] public section

open Finset
namespace Dow

lemma exceptional_arith {r h e L : ℕ} (hr : 0 < r)
    (he : h < 10000 * e) (ha : 100 * r * (e - L) ≤ (r - 1) * e) :
    (4 * r - 2) * e + 2 * r * h < 21000 * r * L := by
  have h1 : 100 * (e - L) ≤ e := by
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [← mul_assoc, mul_comm r 100]
    exact ha.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  calc
    _ ≤ 4 * r * e + 2 * r * h := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) le_rfl
    _ = r * (4 * e + 2 * h) := by ring
    _ < r * (21000 * L) := Nat.mul_lt_mul_of_pos_left (by omega) hr
    _ = _ := by ring

private lemma high_arith {r h e L : ℕ} (hr : 0 < r) (he : 0 < e)
    (hh : 8 * r * h ≤ e) (ha : 8 * r ^ 2 * (e - L) ≤ (r - 1) * e) :
    (4 * r - 2) * e + 2 * r * h < (4 * r - 1) * L := by
  have h1 : 8 * r * (e - L) ≤ e := by
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [← mul_assoc, show r * (8 * r) = 8 * r ^ 2 by ring]
    exact ha.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h2 : 2 * ((4 * r - 1) * (e - L)) ≤ e := by
    rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (show 2 * (4 * r - 1) ≤ 8 * r by omega)) h1
  have h3 : 4 * (2 * r * h) ≤ e := by linarith
  have h4 : (4 * r - 1) * e = (4 * r - 2) * e + e := by
    rw [show 4 * r - 1 = (4 * r - 2) + 1 by omega, add_mul, one_mul]
  rw [Nat.mul_sub, h4] at h2
  omega

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {X Y D : Finset G} {r h k q : ℕ}

/-- A pool is retained in the output to allow control of the anchor multiplicities. -/
theorem transport_colors (hd : Degree X Y D r) (hg : Fintype.card G ≤ #X + #Y + h)
    (hq : 0 < q) (hk : 0 < k)
    (harith : ∀ j ∈ D, ∀ L : ℕ, q * (#(fiber X Y j) - L) ≤ (r-1) * #(fiber X Y j) →
      (4*r-2) * #(fiber X Y j) + 2*r*h < k * L) :
    ∃ P ⊆ D, #P ≤ q ∧ ∃ a : G → G,
      (∀ j ∈ D \ P, a j ∈ P ∧ #(fiber X Y (a j)) ≤ #(fiber X Y j)) ∧
      ∃ c : G → Fin k, ∀ d, DistinctSums (fun i => i - a i) ((D \ P).filter fun i => c i = d) := by
  obtain ⟨P, hp, hpc, a, ha⟩ := anchors hd hg hq
  refine ⟨P, hp, hpc, a, fun j hj => ⟨(ha j hj).1, (ha j hj).2.1⟩,
    outgoing_colors _ (fiber X Y) _ hk ?_⟩
  intro j hj
  exact lt_of_le_of_lt (ha j hj).2.2.2 (harith j (mem_sdiff.mp hj).1 _ (ha j hj).2.2.1)

theorem transport_card (hd : Degree X Y D r) (hg : Fintype.card G ≤ #X + #Y + h)
    (hq : 0 < q) (hk : 0 < k)
    (harith : ∀ j ∈ D, ∀ L : ℕ, q * (#(fiber X Y j) - L) ≤ (r-1) * #(fiber X Y j) →
      (4*r-2) * #(fiber X Y j) + 2*r*h < k * L) :
    #D ≤ q + k * Nat.log 2 (Fintype.card G) := by
  obtain ⟨P, hp, hpc, a, ha, c, hc⟩ := transport_colors hd hg hq hk harith
  have ht := sum_le_sum (s := univ) (fun d _ => (hc d).card_le_log)
  rw [sum_card_fiberwise_eq_card_filter] at ht
  simp only [mem_univ, filter_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    card_sdiff_of_subset hp] at ht
  omega

theorem exceptional_card (hd : Degree X Y D r) (hg : Fintype.card G ≤ #X + #Y + h)
    (hr : 0 < r) (he : ∀ j ∈ D, h < 10000 * #(fiber X Y j)) :
    #D ≤ 100 * r + 21000 * r * Nat.log 2 (Fintype.card G) :=
  transport_card hd hg (by omega) (by omega) fun j hj _ => exceptional_arith hr (he j hj)

/-- Sharper high-label coefficient from weighting only outgoing edges. -/
theorem high_card (hd : Degree X Y D r) (hg : Fintype.card G ≤ #X + #Y + h)
    (hr : 0 < r) (he : ∀ j ∈ D, 0 < #(fiber X Y j))
    (hh : ∀ j ∈ D, 8 * r * h ≤ #(fiber X Y j)) :
    #D ≤ 8 * r ^ 2 + (4 * r - 1) * Nat.log 2 (Fintype.card G) :=
  transport_card hd hg (by positivity) (by omega) fun j hj _ => high_arith hr (he j hj) (hh j hj)

end Dow
