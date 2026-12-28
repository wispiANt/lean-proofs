module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Joined.WindowHomogeneous.PairDecouple

@[expose] public section

/-! The derivative in the tilt of the law of a row, as the mean over one fresh pair. -/

namespace WindowHomogeneous

open Finset
open scoped BigOperators

variable {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]

/-- `α i ∈ T` and `β i ∉ T`, `i < K`, are distinct positions; `T` is the row. -/
structure Slots (T : Finset Q) (α β : ℕ → Q) (K : ℕ) : Prop where
  injα : Set.InjOn α (range K : Set ℕ)
  injβ : Set.InjOn β (range K : Set ℕ)
  memα : ∀ i < K, α i ∈ T
  memβ : ∀ i < K, β i ∉ T

variable {T : Finset Q} {α β : ℕ → Q} {K n : ℕ} {v : L → ℝ} {c : ℝ}

theorem Slots.ne (h : Slots T α β K) {i j : ℕ} (hi : i < K) (hj : j < K) : α i ≠ β j :=
  fun he => h.memβ j hj (he ▸ h.memα i hi)

theorem Slots.marked (h : Slots T α β K) (hn : n < K) :
    Marked (T.erase (α n)) α β n (α n) (β n) := by
  have hs {i : ℕ} (hi : i < n) : i < K := hi.trans hn
  refine ⟨?_,?_,fun i hi => ⟨?_,h.ne (hs hi) hn⟩,fun i hi => ⟨(h.ne hn (hs hi)).symm,?_⟩,
    fun t ht => ⟨(mem_erase.mp ht).1,fun he => h.memβ n hn (he ▸ (mem_erase.mp ht).2)⟩⟩
  · exact h.injα.mono (by intro i hi; simp only [coe_range,Set.mem_Iio] at *; omega)
  · exact h.injβ.mono (by intro i hi; simp only [coe_range,Set.mem_Iio] at *; omega)
  · intro he
    exact hi.ne (h.injα (by simpa using hs hi) (by simpa using hn) he)
  · intro he
    exact hi.ne (h.injβ (by simpa using hs hi) (by simpa using hn) he)

/-- The score gap of the pair `i`. -/
def pairGap (v : L → ℝ) (α β : ℕ → Q) (i : ℕ) (p : Q ≃ L) : ℝ := v (p (α i))-v (p (β i))

theorem arrMean_relabel (e : Equiv.Perm Q) (F : (Q ≃ L) → ℝ) :
    arrMean (fun p => F (e.trans p)) = arrMean F := by
  unfold arrMean
  congr 1
  refine Fintype.sum_equiv ((Equiv.equivCongr e.symm (Equiv.refl L))) _ _ fun p => ?_
  congr 1

theorem rowScore_relabel (e : Equiv.Perm Q) (he : ∀ t, e t ∈ T ↔ t ∈ T) (p : Q ≃ L) :
    rowScore v T (e.trans p) = rowScore v T p := by
  unfold rowScore
  exact sum_nbij' e e.symm (fun t ht => (he t).mpr ht)
    (fun t ht => (he _).mp (by simpa using ht)) (by simp) (by simp) (by simp)

/-- The two lists are exchangeable: the pair `j` may be taken last. -/
theorem slot_last (h : Slots T α β K) (hn : n < K) {j : ℕ} (hj : j ≤ n) (φ : ℝ → ℝ) :
    arrMean (fun p : Q ≃ L => (∏ i ∈ (range (n+1)).erase j, (1+c*pairGap v α β i p))*
        pairGap v α β j p*φ (rowScore v T p)) =
      arrMean (fun p : Q ≃ L => pairWeight v α β c n p*pairGap v α β n p*
        φ (rowScore v T p)) := by
  have hjK : j < K := hj.trans_lt hn
  let e : Equiv.Perm Q := (Equiv.swap (α j) (α n)).trans (Equiv.swap (β j) (β n))
  have eα {i : ℕ} (hi : i < K) : e (α i) = Equiv.swap (α j) (α n) (α i) := by
    change Equiv.swap (β j) (β n) (Equiv.swap (α j) (α n) (α i)) = _
    rw [Equiv.swap_apply_def (α j) (α n)]
    split_ifs
    · exact Equiv.swap_apply_of_ne_of_ne (h.ne hn hjK) (h.ne hn hn)
    · exact Equiv.swap_apply_of_ne_of_ne (h.ne hjK hjK) (h.ne hjK hn)
    · exact Equiv.swap_apply_of_ne_of_ne (h.ne hi hjK) (h.ne hi hn)
  have eβ {i : ℕ} (hi : i < K) : e (β i) = Equiv.swap (β j) (β n) (β i) := by
    change Equiv.swap (β j) (β n) (Equiv.swap (α j) (α n) (β i)) = _
    rw [Equiv.swap_apply_of_ne_of_ne (h.ne hjK hi).symm (h.ne hn hi).symm]
  have eT (t : Q) : e t ∈ T ↔ t ∈ T := by
    have h₁ (x a b : Q) (hab : a ∈ T ↔ b ∈ T) : Equiv.swap a b x ∈ T ↔ x ∈ T := by
      rw [Equiv.swap_apply_def]; split_ifs with h₁ h₂
      · rw [h₁]; exact hab.symm
      · rw [h₂]; exact hab
      · exact Iff.rfl
    exact (h₁ _ _ _ (iff_of_false (h.memβ j hjK) (h.memβ n hn))).trans
      (h₁ _ _ _ (iff_of_true (h.memα j hjK) (h.memα n hn)))
  rw [← arrMean_relabel e (fun p : Q ≃ L => (∏ i ∈ (range (n+1)).erase j,
    (1+c*pairGap v α β i p))*pairGap v α β j p*φ (rowScore v T p))]
  congr 1; funext p
  rw [rowScore_relabel e eT]
  have tr (x : Q) : (e.trans p) x = p (e x) := rfl
  have gj : pairGap v α β j (e.trans p) = pairGap v α β n p := by
    unfold pairGap
    rw [tr,tr,eα hjK,eβ hjK,Equiv.swap_apply_left,
      Equiv.swap_apply_left]
  have gn : pairGap v α β n (e.trans p) = pairGap v α β j p := by
    unfold pairGap
    rw [tr,tr,eα hn,eβ hn,Equiv.swap_apply_right,
      Equiv.swap_apply_right]
  have gi {i : ℕ} (hi : i < K) (h₁ : i ≠ j) (h₂ : i ≠ n) :
      pairGap v α β i (e.trans p) = pairGap v α β i p := by
    have iK {m : ℕ} (hm : m < K) : m ∈ (range K : Set ℕ) := by simpa using hm
    unfold pairGap
    rw [tr,tr,eα hi,eβ hi,
      Equiv.swap_apply_of_ne_of_ne (h.injα.ne (iK hi) (iK hjK) h₁)
        (h.injα.ne (iK hi) (iK hn) h₂),
      Equiv.swap_apply_of_ne_of_ne (h.injβ.ne (iK hi) (iK hjK) h₁)
        (h.injβ.ne (iK hi) (iK hn) h₂)]
  rw [gj]
  congr 2
  change _ = ∏ i ∈ range n, (1+c*pairGap v α β i p)
  rcases hj.eq_or_lt with rfl | hj
  · rw [range_add_one,erase_insert (by simp)]
    exact prod_congr rfl fun i hi => by
      have := mem_range.mp hi
      rw [gi (by omega) (by omega) (by omega)]
  · rw [range_add_one,erase_insert_of_ne (by omega),prod_insert (by simp),gn,
      ← mul_prod_erase (range n) _ (mem_range.mpr hj)]
    congr 1
    exact prod_congr rfl fun i hi => by
      have h₁ := mem_erase.mp hi
      have h₂ := mem_range.mp h₁.2
      rw [gi (by omega) h₁.1 (by omega)]

/-- `d/dc E[∏_{i≤n}(1+cD_i)φ(V)] = (n+1)E[∏_{i<n}(1+cD_i)D_nφ(V)]`. -/
theorem hasDerivAt_weight (h : Slots T α β K) (hn : n < K) (φ : ℝ → ℝ) (c : ℝ) :
    HasDerivAt (fun c => arrMean fun p : Q ≃ L => pairWeight v α β c (n+1) p*
        φ (rowScore v T p))
      ((n+1)*arrMean fun p : Q ≃ L => pairWeight v α β c n p*pairGap v α β n p*
        φ (rowScore v T p)) c := by
  have hp (p : Q ≃ L) : HasDerivAt (fun c => pairWeight v α β c (n+1) p*φ (rowScore v T p))
      (∑ j ∈ range (n+1), (∏ i ∈ (range (n+1)).erase j, (1+c*pairGap v α β i p))*
        pairGap v α β j p*φ (rowScore v T p)) c := by
    have h₁ (i : ℕ) : HasDerivAt (fun c => 1+c*pairGap v α β i p) (pairGap v α β i p) c := by
      simpa using ((hasDerivAt_id c).mul_const (pairGap v α β i p)).const_add 1
    have h₂ := (HasDerivAt.fun_finsetProd (u := range (n+1))
      (f := fun i c => 1+c*pairGap v α β i p) (f' := fun i => pairGap v α β i p)
      fun i _ => h₁ i).mul_const (φ (rowScore v T p))
    simp only [smul_eq_mul,sum_mul] at h₂
    exact h₂
  have h₃ := (HasDerivAt.fun_sum (u := univ) fun p (_ : p ∈ univ) => hp p).div_const
    (Fintype.card (Q ≃ L) : ℝ)
  refine h₃.congr_deriv ?_
  rw [sum_comm,sum_div]
  have h₄ (j : ℕ) (hj : j ∈ range (n+1)) := slot_last (v := v) (c := c) h hn
    (Nat.lt_succ_iff.mp (mem_range.mp hj)) φ
  refine (sum_congr rfl h₄).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast; ring

/-- Exchange inside the fresh pair. -/
theorem fresh_antisymm (h : Slots T α β K) (hn : n < K) (φ : ℝ → ℝ) :
    arrMean (fun p : Q ≃ L => pairWeight v α β c n p*pairGap v α β n p*
        φ (rowScore v T p)) =
      arrMean fun p : Q ≃ L => pairWeight v α β c n p*(pairGap v α β n p/2*
        (φ (v (p (α n))+rowScore v (T.erase (α n)) p)-
          φ (v (p (β n))+rowScore v (T.erase (α n)) p))) := by
  let e : Equiv.Perm Q := Equiv.swap (α n) (β n)
  have hm := h.marked hn
  have hS (p : Q ≃ L) : rowScore v T p = v (p (α n))+rowScore v (T.erase (α n)) p :=
    (add_sum_erase T (fun t => v (p t)) (h.memα n hn)).symm
  have hS' (p : Q ≃ L) : rowScore v (T.erase (α n)) (e.trans p) =
      rowScore v (T.erase (α n)) p := sum_congr rfl fun t ht => by
    rw [Equiv.trans_apply]
    exact congrArg (fun x => v (p x))
      (Equiv.swap_apply_of_ne_of_ne (hm.S₁ t ht).1 (hm.S₁ t ht).2)
  have hw (p : Q ≃ L) : pairWeight v α β c n (e.trans p) = pairWeight v α β c n p :=
    prod_congr rfl fun i hi => by
      have hi := mem_range.mp hi
      rw [Equiv.trans_apply,Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (hm.α₁ i hi).1 (hm.α₁ i hi).2,
        Equiv.swap_apply_of_ne_of_ne (hm.β₁ i hi).1 (hm.β₁ i hi).2]
  have h₁ := arrMean_relabel e (fun p : Q ≃ L => pairWeight v α β c n p*pairGap v α β n p*
    φ (rowScore v T p))
  have h₂ : (fun p : Q ≃ L => pairWeight v α β c n (e.trans p)*pairGap v α β n (e.trans p)*
      φ (rowScore v T (e.trans p))) = fun p => -(pairWeight v α β c n p*pairGap v α β n p*
        φ (v (p (β n))+rowScore v (T.erase (α n)) p)) := by
    funext p
    rw [hw,hS,hS']
    unfold pairGap
    simp only [Equiv.trans_apply,e,Equiv.swap_apply_left,Equiv.swap_apply_right]
    ring
  rw [h₂] at h₁
  have h₃ : arrMean (fun p : Q ≃ L => pairWeight v α β c n p*(pairGap v α β n p/2*
        (φ (v (p (α n))+rowScore v (T.erase (α n)) p)-
          φ (v (p (β n))+rowScore v (T.erase (α n)) p)))) =
      1/2*arrMean (fun p : Q ≃ L => pairWeight v α β c n p*pairGap v α β n p*
        φ (rowScore v T p))+1/2*arrMean (fun p : Q ≃ L => -(pairWeight v α β c n p*
          pairGap v α β n p*φ (v (p (β n))+rowScore v (T.erase (α n)) p))) := by
    rw [← arrMean_mul,← arrMean_mul,← arrMean_add]
    congr 1; funext p; rw [hS]; ring
  rw [h₃,h₁]; ring

end WindowHomogeneous
