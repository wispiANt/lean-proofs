module

public import FixedProof.MarkedSubset
public import FixedProof.Shift

@[expose] public section

open Finset LastTools

namespace Last.Signs

variable {α : Type*} [DecidableEq α] {I G : Finset α} {k : ℕ}

theorem one_unmarked {x : α} (hx : x ∈ I) (hk₀ : 0 < k) (hk : k ≤ I.card)
    (f : Finset α → ℝ) :
    smean I k (fun A => if x ∉ A then f A else 0) =
      (1 - (k : ℝ) / I.card) * smean (I.erase x) k f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  have h : I = insert x (I.erase x) := (insert_erase hx).symm
  have fit : k ≤ (I.erase x).card := by rw [card_erase_of_mem hx]; omega
  nth_rw 1 [h]
  rw [smean_insert (notMem_erase x I) fit]
  have zero :
      smean (I.erase x) k (fun A => if x ∉ insert x A then f (insert x A) else 0) = 0 := by
    simp [smean]
  rw [zero, mul_zero, add_zero]
  have same : smean (I.erase x) (k + 1) (fun A => if x ∉ A then f A else 0) =
      smean (I.erase x) (k + 1) f :=
    smean_congr fun A sub _ => ite_eq_left fun hxA => notMem_erase _ _ (sub hxA)
  have cards : (#(I.erase x) : ℝ) + 1 = I.card := by
    exact_mod_cast (card_insert_of_notMem (notMem_erase x I)).symm.trans
      (congrArg card (insert_erase hx))
  rw [same, Nat.cast_succ, cards]

/-- Mixing the conditional first moments over G gives the exact
signed linear shift under either type of eligibility. -/
theorem side_central_score (hG : G ⊆ I) (hG₀ : G.Nonempty)
    (hk₀ : 0 < k) (hk : k < I.card) (c : α → ℝ) (centre : ∑ x ∈ I, c x = 0)
    (included : Bool) :
    smean I k (fun A =>
      labelDensity I G (if included then k else I.card - k) (if included then A else I \ A) *
        ∑ x ∈ A, c x) = rowShift I.card k included (mean G c) := by
  classical
  have G₀ : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr hG₀
  cases included
  · let q := 1 - (k : ℝ) / I.card
    let f := fun (A : Finset α) => ∑ x ∈ A, c x
    have I₀ : (0 : ℝ) < I.card := by exact_mod_cast hk₀.trans hk
    have q₀ : 0 < q := by
      dsimp [q]
      apply sub_pos.mpr
      rw [div_lt_one I₀]
      exact_mod_cast hk
    have eq : (fun A =>
        labelDensity I G (I.card - k) (I \ A) * f A) =
        fun A => (q * G.card)⁻¹ * ∑ x ∈ G, if x ∉ A then f A else 0 := by
      funext A
      unfold labelDensity hits
      rw [Nat.cast_sub hk.le]
      have hq : ((I.card : ℝ) - k) / I.card = q := by dsimp [q]; field_simp
      rw [hq, div_eq_inv_mul, mul_assoc, ← sum_filter]
      have inter : G ∩ (I \ A) = G.filter (· ∉ A) := by
        ext x; simp only [mem_inter, mem_sdiff, mem_filter]
        exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hG h.1,h.2⟩⟩
      rw [inter, sum_const, nsmul_eq_mul]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change smean I k _ = _
    rw [eq, smean_mul_left, smean_sum]
    have means : (∑ x ∈ G, smean I k (fun A => if x ∉ A then f A else 0)) =
        ∑ x ∈ G, q * rowShift I.card k false (c x) := by
      refine sum_congr rfl fun x hx => ?_
      rw [one_unmarked (hG hx) hk₀ hk.le]
      congr 1
      have h := fixed_status_mean I (hG hx) c centre false hk.le (fun _ => hk) (by simp)
      simpa [f] using h
    rw [means]
    simp only [rowShift, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_sub, ← mul_sum, mean]
    field_simp [G₀.ne', q₀.ne']
  · simp only [↓reduceIte]
    rw [marked_subset hG hG₀ hk₀ hk.le]
    have means : (∑ x ∈ G, smean (I.erase x) (k - 1) (fun A => ∑ z ∈ insert x A, c z)) =
        ∑ x ∈ G, rowShift I.card k true (c x) := by
      refine sum_congr rfl fun x hx => ?_
      have h := fixed_status_mean I (hG hx) c centre true hk.le (by simp) (fun _ => hk₀)
      simpa using h
    rw [means]
    simp only [rowShift, ↓reduceIte, one_mul, ← mul_sum, mean]
    ring

end Last.Signs
