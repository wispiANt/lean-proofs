module

public import StarProof.Low.Step

@[expose] public section

open Finset
namespace Low
open StarProofLastStretch
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {z k : ℕ} {θ : ℝ} {d : ι → ℕ} {g : ι → Finset ℕ → ℝ}

/-- average over the block (or none) that receives the point `m` -/
noncomputable def av (s : Finset ι) (m : ℕ) (F : (ι → ℕ) → (ι → Finset ℕ → ℝ) → ℝ) (d : ι → ℕ)
    (g : ι → Finset ℕ → ℝ) : ℝ :=
  (∑ i ∈ s, (d i : ℝ) * F (dU d i) (gU m g i) + (((m+1:ℕ):ℝ) - ((∑ i ∈ s, d i : ℕ):ℝ)) * F d g) / ((m+1:ℕ):ℝ)

open Classical in
/-- expected value of `f` at the stopping time -/
noncomputable def St (s : Finset ι) (z : ℕ) (θ : ℝ) (f : ℕ → (ι → ℕ) → (ι → Finset ℕ → ℝ) → ℝ) :
    ℕ → (ι → ℕ) → (ι → Finset ℕ → ℝ) → ℝ
  | 0 => f 0
  | k+1 => fun d g => if θ * ((z+(k+1):ℕ):ℝ) < ((∑ i ∈ s, d i : ℕ):ℝ) then f (k+1) d g
      else av s (z+k) (St s z θ f k) d g

/-- admissible states -/
structure Adm (s : Finset ι) (z k : ℕ) (d : ι → ℕ) (g : ι → Finset ℕ → ℝ) : Prop where
  hs : ∑ i ∈ s, d i ≤ z + k
  h01 : ∀ i ∈ s, ∀ A, g i A = 0 ∨ g i A = 1
  dec : ∀ i ∈ s, Inc (range (z+k)) (fun A => - g i A)
  dep : ∀ i ∈ s, Dep z (z+k) (g i)

namespace Adm

theorem nn (h : Adm s z k d g) {i : ι} (hi : i ∈ s) (A : Finset ℕ) : 0 ≤ g i A ∧ g i A ≤ 1 := by
  rcases h.h01 i hi A with e | e <;> rw [e] <;> norm_num

theorem dle (h : Adm s z k d g) {i : ι} (hi : i ∈ s) : d i ≤ z + k :=
  (single_le_sum (fun _ _ => Nat.zero_le _) hi).trans h.hs

theorem stay (h : Adm s z (k+1) d g) (h1 : ∑ i ∈ s, d i ≤ z + k) : Adm s z k d g := by
  have hsub : range (z+k) ⊆ range (z+(k+1)) := range_subset_range.mpr (by omega)
  exact ⟨h1, h.h01, fun i hi => (h.dec i hi).mono hsub,
    fun i hi A B hA hB => h.dep i hi A B (hA.trans hsub) (hB.trans hsub)⟩

theorem sum_dU {i : ι} (hi : i ∈ s) (h0 : 0 < d i) : ∑ j ∈ s, dU d i j + 1 = ∑ j ∈ s, d j := by
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ d hi, dU, Function.update_self,
    sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _]
  omega

theorem take (h : Adm s z (k+1) d g) {i : ι} (hi : i ∈ s) (h0 : 0 < d i) :
    Adm s z k (dU d i) (gU (z+k) g i) := by
  have hsub : range (z+k) ⊆ range (z+(k+1)) := range_subset_range.mpr (by omega)
  have hmV : z+k ∈ range (z+(k+1)) := by simp
  have hc : ∀ j, (gU (z+k) g i j = fun A => g i (insert (z+k) A)) ∧ j = i ∨ gU (z+k) g i j = g j ∧ j ≠ i := by
    intro j
    by_cases h : j = i
    · subst h; exact Or.inl ⟨by simp [gU], rfl⟩
    · exact Or.inr ⟨by simp [gU, Function.update_of_ne h], h⟩
  refine ⟨?_, fun j hj A => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := sum_dU hi h0; have := h.hs; omega
  · rcases hc j with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact h.h01 i hi _
    · exact h.h01 j hj _
  · rcases hc j with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · have := (h.dec i hi).ins hmV
      rwa [show (range (z+(k+1))).erase (z+k) = range (z+k) from range_erase _] at this
    · exact (h.dec j hj).mono hsub
  · rcases hc j with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · intro A B hA hB hAB hz
      have hmA : z+k ∉ A := fun h => by simpa using hA h
      have hmB : z+k ∉ B := fun h => by simpa using hB h
      refine h.dep i hi _ _ (insert_subset hmV (hA.trans hsub)) (insert_subset hmV (hB.trans hsub)) ?_ ?_
      · rw [card_insert_of_notMem hmA, card_insert_of_notMem hmB, hAB]
      · have : z+k ∉ range z := by simp
        rw [insert_sdiff_of_notMem _ this, insert_sdiff_of_notMem _ this, hz]
    · exact fun A B hA hB => h.dep j hj A B (hA.trans hsub) (hB.trans hsub)

end Adm

theorem av_mono {F F' : (ι → ℕ) → (ι → Finset ℕ → ℝ) → ℝ} {m : ℕ} (hs : ∑ i ∈ s, d i ≤ m + 1)
    (h1 : ∀ i ∈ s, 0 < d i → F (dU d i) (gU m g i) ≤ F' (dU d i) (gU m g i)) (h2 : F d g ≤ F' d g) :
    av s m F d g ≤ av s m F' d g := by
  unfold av
  have h3 : (0:ℝ) ≤ ((m+1:ℕ):ℝ) - ((∑ i ∈ s, d i : ℕ):ℝ) := by
    rw [sub_nonneg]; exact_mod_cast hs
  refine div_le_div_of_nonneg_right (add_le_add (sum_le_sum fun i hi => ?_) (mul_le_mul_of_nonneg_left h2 h3))
    (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos (d i) with h0 | h0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h1 i hi h0) (Nat.cast_nonneg _)

theorem not_stop (hθ : θ < 1) (h : ¬ θ * ((z+(k+1):ℕ):ℝ) < ((∑ i ∈ s, d i : ℕ):ℝ)) :
    ∑ i ∈ s, d i ≤ z + k := by
  push Not at h
  have h1 : (0:ℝ) < ((z+(k+1):ℕ):ℝ) := by positivity
  have h2 : ((∑ i ∈ s, d i : ℕ):ℝ) < ((z+(k+1):ℕ):ℝ) := by nlinarith
  have : ∑ i ∈ s, d i < z + (k+1) := by exact_mod_cast h2
  omega

variable {f F : ℕ → (ι → ℕ) → (ι → Finset ℕ → ℝ) → ℝ}

/-- a function below its averages is below the stopped expectation -/
theorem le_St (hθ : θ < 1)
    (h1 : ∀ k d g, Adm s z k d g → k = 0 ∨ θ * ((z+k:ℕ):ℝ) < ((∑ i ∈ s, d i : ℕ):ℝ) → F k d g ≤ f k d g)
    (h2 : ∀ k d g, Adm s z (k+1) d g → ∑ i ∈ s, d i ≤ z + k → ((∑ i ∈ s, d i : ℕ):ℝ) ≤ θ * ((z+(k+1):ℕ):ℝ) →
      F (k+1) d g ≤ av s (z+k) (F k) d g) :
    ∀ k d g, Adm s z k d g → F k d g ≤ St s z θ f k d g := by
  intro k
  induction k with
  | zero => intro d g h; exact h1 0 d g h (Or.inl rfl)
  | succ k ih =>
    intro d g h
    simp only [St]
    split_ifs with hc
    · exact h1 _ d g h (Or.inr hc)
    · have h3 := not_stop hθ hc
      exact (h2 k d g h h3 (not_lt.mp hc)).trans (av_mono (by omega) (fun i hi h0 => ih _ _ (h.take hi h0)) (ih _ _ (h.stay h3)))

/-- a function above its averages is above the stopped expectation -/
theorem St_le (hθ : θ < 1)
    (h1 : ∀ k d g, Adm s z k d g → k = 0 ∨ θ * ((z+k:ℕ):ℝ) < ((∑ i ∈ s, d i : ℕ):ℝ) → f k d g ≤ F k d g)
    (h2 : ∀ k d g, Adm s z (k+1) d g → ∑ i ∈ s, d i ≤ z + k → ((∑ i ∈ s, d i : ℕ):ℝ) ≤ θ * ((z+(k+1):ℕ):ℝ) →
      av s (z+k) (F k) d g ≤ F (k+1) d g) :
    ∀ k d g, Adm s z k d g → St s z θ f k d g ≤ F k d g := by
  intro k
  induction k with
  | zero => intro d g h; exact h1 0 d g h (Or.inl rfl)
  | succ k ih =>
    intro d g h
    simp only [St]
    split_ifs with hc
    · exact h1 _ d g h (Or.inr hc)
    · have h3 := not_stop hθ hc
      exact (av_mono (by omega) (fun i hi h0 => ih _ _ (h.take hi h0)) (ih _ _ (h.stay h3))).trans (h2 k d g h h3 (not_lt.mp hc))

theorem av_lin (F G : (ι → ℕ) → (ι → Finset ℕ → ℝ) → ℝ) (a b : ℝ) (m : ℕ) :
    av s m (fun d g => a * F d g + b * G d g) d g = a * av s m F d g + b * av s m G d g := by
  unfold av
  have : ∑ i ∈ s, (d i : ℝ) * (a * F (dU d i) (gU m g i) + b * G (dU d i) (gU m g i)) =
      a * ∑ i ∈ s, (d i : ℝ) * F (dU d i) (gU m g i) + b * ∑ i ∈ s, (d i : ℝ) * G (dU d i) (gU m g i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [this]; ring

theorem St_lin (f f' : ℕ → (ι → ℕ) → (ι → Finset ℕ → ℝ) → ℝ) (a b : ℝ) : ∀ k d g,
    St s z θ (fun k d g => a * f k d g + b * f' k d g) k d g = a * St s z θ f k d g + b * St s z θ f' k d g := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro d g
    simp only [St]
    split_ifs
    · rfl
    · rw [← av_lin]; congr 1; funext d g; exact ih d g

theorem St_mono (hθ : θ < 1) {f f' : ℕ → (ι → ℕ) → (ι → Finset ℕ → ℝ) → ℝ}
    (h : ∀ k d g, Adm s z k d g → f k d g ≤ f' k d g) : ∀ k d g, Adm s z k d g →
      St s z θ f k d g ≤ St s z θ f' k d g := by
  intro k
  induction k with
  | zero => intro d g h1; exact h 0 d g h1
  | succ k ih =>
    intro d g h1
    simp only [St]
    split_ifs with hc
    · exact h _ d g h1
    · have h3 := not_stop hθ hc
      exact av_mono (by omega) (fun i hi h0 => ih _ _ (h1.take hi h0)) (ih _ _ (h1.stay h3))

/-! ### the product of the conditional densities -/
/-- `Z` -/
noncomputable def ZZ (s : Finset ι) (z : ℕ) (k : ℕ) (d : ι → ℕ) (g : ι → Finset ℕ → ℝ) : ℝ :=
  ∏ i ∈ s, avg (range (z+k)) (d i) (g i)

theorem zz_nonneg (h : Adm s z k d g) : 0 ≤ ZZ s z k d g :=
  prod_nonneg fun _ hi => avg_nonneg fun A _ _ => (h.nn hi A).1

theorem zz_le (h : Adm s z k d g) : ZZ s z k d g ≤ 1 :=
  prod_le_one₀ (fun _ hi => avg_nonneg fun A _ _ => (h.nn hi A).1)
    fun _ hi => avg_le (by simpa using h.dle hi) fun A _ _ => (h.nn hi A).2

/-- the values before and after one exposure -/
theorem zz_step (h : Adm s z (k+1) d g) (hs : ∑ i ∈ s, d i ≤ z + k) : ∃ x y : ι → ℝ,
    (∀ i ∈ s, 0 ≤ y i ∧ y i ≤ x i) ∧ ZZ s z k d g = ∏ i ∈ s, x i ∧
    (∀ i ∈ s, 0 < d i → ZZ s z k (dU d i) (gU (z+k) g i) = y i * ∏ j ∈ s.erase i, x j) ∧
    ZZ s z (k+1) d g = ∏ i ∈ s, ((d i : ℝ) / ((z+k+1:ℕ):ℝ) * y i + (1 - d i / ((z+k+1:ℕ):ℝ)) * x i) := by
  set m := z + k with hm
  have hmV : m ∈ range (m+1) := by simp
  have hcV : ((range (m+1)).card : ℝ) = ((m+1:ℕ):ℝ) := by simp
  have hle : ∀ i ∈ s, d i ≤ m := fun i hi => (single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hs
  set x : ι → ℝ := fun i => avg (range m) (d i) (g i) with hx
  set y0 : ι → ℝ := fun i => avg (range m) (d i - 1) (fun A => g i (insert m A)) with hy0
  refine ⟨x, fun i => if d i = 0 then x i else y0 i, fun i hi => ?_, rfl, fun i hi h0 => ?_, ?_⟩
  · have hx0 : 0 ≤ x i := avg_nonneg fun A _ _ => (h.nn hi A).1
    simp only
    split_ifs with h0
    · exact ⟨hx0, le_rfl⟩
    · refine ⟨avg_nonneg fun A _ _ => (h.nn hi _).1, ?_⟩
      have hd := hle i hi
      have h1 := inc_last (V := range m) (m := m) (a := d i - 1) (fun x hx => mem_range.mp hx) (by simp)
        (by rw [← range_add_one]; exact h.dec i hi) (by simp; omega)
      have e : ∀ (V : Finset ℕ) a (f : Finset ℕ → ℝ), avg V a (fun A => - f A) = - avg V a f := by
        intro V a f
        rw [avg_congr (g := fun A => (-1) * f A) fun _ _ _ => by ring, avg_mul_left]; ring
      rw [e, e (range m) (d i - 1) (fun A => g i (insert m A)), show d i - 1 + 1 = d i by omega] at h1
      exact neg_le_neg_iff.mp h1
  · unfold ZZ
    rw [← mul_prod_erase _ _ hi]
    congr 1
    · simp only [dU, gU, Function.update_self, hy0, ite_eq_right h0.ne']; rfl
    · refine prod_congr rfl fun j hj => ?_
      simp only [dU, gU, Function.update_of_ne (mem_erase.mp hj).1, hx]; rfl
  · refine prod_congr rfl fun i hi => ?_
    have h1 := split_all hmV (by have := hle i hi; simp; omega : d i ≤ (range (m+1)).card) (g i)
    rw [hcV, range_erase] at h1
    have h2 : (d i : ℝ) * avg (range m) (d i - 1) (fun A => g i (insert m A)) =
        d i * (if d i = 0 then x i else y0 i) := by
      split_ifs with h0
      · simp [h0]
      · rfl
    rw [h2] at h1
    have h3 : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
    simp only
    change avg (range (m+1)) (d i) (g i) = _
    field_simp
    linear_combination h1

/-- **drift** -/
theorem drift {a : ℝ} (pwr : DriftPower θ a) (h : Adm s z (k+1) d g)
    (hs : ∑ i ∈ s, d i ≤ z + k) (hQ : ((∑ i ∈ s, d i : ℕ):ℝ) ≤ θ * ((z+(k+1):ℕ):ℝ)) :
    ZZ s z (k+1) d g ^ a ≤ av s (z+k) (fun d g => ZZ s z k d g ^ a) d g := by
  obtain ⟨x, y, h1, h2, h3, h4⟩ := zz_step h hs
  have hM : (0:ℝ) < ((z+k+1:ℕ):ℝ) := by positivity
  have e : ∑ i ∈ s, (d i : ℝ)/((z+k+1:ℕ):ℝ) = ((∑ i ∈ s, d i : ℕ):ℝ)/((z+k+1:ℕ):ℝ) := by
    rw [← sum_div]; push_cast; rfl
  have h5 := step pwr s (fun i => (d i : ℝ)/((z+k+1:ℕ):ℝ)) x y (fun i _ => by positivity)
    (by rw [e, div_le_iff₀ hM]; exact hQ) (fun i hi => (h1 i hi).1) (fun i hi => (h1 i hi).2)
  rw [h4]
  refine h5.trans (le_of_eq ?_)
  rw [e, ← h2]
  unfold av
  have h6 : ∑ i ∈ s, (d i : ℝ) * ZZ s z k (dU d i) (gU (z+k) g i) ^ a =
      ∑ i ∈ s, (d i : ℝ) * (y i * ∏ j ∈ s.erase i, x j) ^ a := by
    refine sum_congr rfl fun i hi => ?_
    rcases Nat.eq_zero_or_pos (d i) with h0 | h0
    · simp [h0]
    · rw [h3 i hi h0]
  rw [h6]
  have h7 : ∑ i ∈ s, (d i : ℝ)/((z+k+1:ℕ):ℝ) * (y i * ∏ j ∈ s.erase i, x j) ^ a =
      (∑ i ∈ s, (d i : ℝ) * (y i * ∏ j ∈ s.erase i, x j) ^ a) / ((z+k+1:ℕ):ℝ) := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [h7]; field_simp

theorem zz_le_St {a : ℝ} (pwr : DriftPower θ a) : ∀ k d g, Adm s z k d g →
    ZZ s z k d g ^ a ≤ St s z θ (fun k d g => ZZ s z k d g ^ a) k d g :=
  le_St (F := fun k d g => ZZ s z k d g ^ a) pwr.lt (fun _ _ _ _ _ => le_rfl) fun _ _ _ h h1 h2 => drift pwr h h1 h2

/-- a later stop has a larger expectation -/
theorem St_later {θ' a : ℝ} (hθ : θ ≤ θ') (pwr : DriftPower θ' a) : ∀ k d g, Adm s z k d g →
    St s z θ (fun k d g => ZZ s z k d g ^ a) k d g ≤ St s z θ' (fun k d g => ZZ s z k d g ^ a) k d g := by
  intro k
  induction k with
  | zero => intros; exact le_rfl
  | succ k ih =>
    intro d g h
    by_cases hc : θ * ((z+(k+1):ℕ):ℝ) < ((∑ i ∈ s, d i : ℕ):ℝ)
    · have := zz_le_St pwr (k+1) d g h
      rw [St]; simp only [hc, ite_true]; exact this
    · have hc' : ¬ θ' * ((z+(k+1):ℕ):ℝ) < ((∑ i ∈ s, d i : ℕ):ℝ) := by
        push Not at hc ⊢
        exact hc.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _))
      simp only [St, hc, hc', ite_false]
      have h3 := not_stop pwr.lt hc'
      exact av_mono (by omega) (fun i hi h0 => ih _ _ (h.take hi h0)) (ih _ _ (h.stay h3))

end Low
