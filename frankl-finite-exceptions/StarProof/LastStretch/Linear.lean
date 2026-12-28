module

public import StarProof.LastStretch.Disjoint
public import StarProof.LastStretch.Moment

@[expose] public section

open Finset
namespace StarProofLastStretch
variable {V : Finset ℕ} {a u l : ℕ} {f g : Finset ℕ → ℝ} {c : ℕ → ℝ}

theorem sum_through {i : ℕ} (hi : i ∈ V) (a : ℕ) (f : Finset ℕ → ℝ) :
    ∑ A ∈ V.powersetCard (a+1) with i ∈ A, f A = ∑ A ∈ (V.erase i).powersetCard a, f (insert i A) := by
  symm
  refine sum_nbij' (fun A => insert i A) (fun A => A.erase i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hA
    have : i ∉ A := fun h => (mem_erase.mp (h1 h)).1 rfl
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (h1.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem this, h2]⟩, mem_insert_self _ _⟩
  · intro A hA
    obtain ⟨h1, h3⟩ := mem_filter.mp hA
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp h1
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ h1, by rw [card_erase_of_mem h3, h2]; rfl⟩
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hA
    exact erase_insert fun h => (mem_erase.mp (h1 h)).1 rfl
  · intro A hA
    exact insert_erase (mem_filter.mp hA).2

/-- `E[f | i ∈ A]` -/
noncomputable def deg (V : Finset ℕ) (a : ℕ) (f : Finset ℕ → ℝ) (i : ℕ) : ℝ :=
  avg (V.erase i) (a-1) (fun A => f (insert i A))

theorem sum_deg (h : a + 1 ≤ V.card) (f : Finset ℕ → ℝ) :
    ∑ i ∈ V, deg V (a+1) f i = V.card * avg V (a+1) f := by
  have h1 := avg_mem h (fun S _ => f S)
  have h2 : avg V (a+1) (fun S => ∑ x ∈ S, f S) = (a+1) * avg V (a+1) f := by
    rw [← avg_mul_left]
    refine avg_congr fun A _ hA => ?_
    rw [sum_const, hA, nsmul_eq_mul]; push_cast; ring
  rw [h2] at h1
  have hV : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have ha : (0:ℝ) < a + 1 := by positivity
  have h3 : avg V (a+1) f = 1 / V.card * ∑ x ∈ V, avg (V.erase x) a (fun A => f (insert x A)) := by
    refine mul_left_cancel₀ ha.ne' ?_
    rw [h1]; ring
  rw [h3]
  unfold deg
  simp only [Nat.add_sub_cancel]
  field_simp

/-- coefficients of the linear part -/
noncomputable def coef (V : Finset ℕ) (a : ℕ) (f : Finset ℕ → ℝ) (i : ℕ) : ℝ :=
  (V.card - 1) / (V.card - a) * (deg V a f i - avg V a f)

theorem coef_sum (ha : 0 < a) (h : a ≤ V.card) (f : Finset ℕ → ℝ) : ps (coef V a f) V 1 = 0 := by
  obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [ps, pow_one, coef]
  rw [← mul_sum, sum_sub_distrib, sum_deg h, sum_const, nsmul_eq_mul, sub_self, mul_zero]

theorem lin_univ (hs : ps c V 1 = 0) : lin c V = 0 := by
  simpa [ps, lin] using hs

theorem deg_lin (ha : 0 < a) (h : a ≤ V.card) (h2 : 1 < V.card) (hs : ps c V 1 = 0) {i : ℕ} (hi : i ∈ V) :
    deg V a (lin c) i * (V.card - 1) = c i * (V.card - a) := by
  obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  unfold deg
  have hc : a ≤ (V.erase i).card := by rw [card_erase_of_mem hi]; omega
  have hM : (0:ℝ) < V.card - 1 := by
    have : (1:ℝ) < V.card := by exact_mod_cast h2
    linarith
  rw [Nat.add_sub_cancel, avg_congr (g := fun A => c i + lin c A), avg_add, avg_const hc,
    show avg (V.erase i) a (fun A => lin c A) = avg (V.erase i) a (lin c) from rfl, mean1 hc,
    cast_erase hi, ps_erase hi, hs, pi1]
  · push_cast; field_simp; ring
  · intro A hA _
    rw [lin, sum_insert fun h => (mem_erase.mp (hA h)).1 rfl]; rfl

/-- the part of `f` orthogonal to linear functions -/
noncomputable def rest (V : Finset ℕ) (a : ℕ) (f : Finset ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  f A - avg V a f - lin (coef V a f) A

theorem deg_sub (i : ℕ) : deg V a (fun A => f A - g A) i = deg V a f i - deg V a g i := avg_sub

theorem avg_lin (h : a ≤ V.card) (hs : ps c V 1 = 0) : avg V a (lin c) = 0 := by
  rw [mean1 h, hs, mul_zero]

theorem rest_null (ha : 0 < a) (h : a < V.card) (f : Finset ℕ → ℝ) : Null2 V a (rest V a f) := by
  have hs := coef_sum ha h.le f
  have h2 : 1 < V.card := by omega
  constructor
  · refine null1_of_avg h.le ?_
    unfold rest
    rw [avg_sub, avg_sub, avg_const h.le,
      show avg V a (fun A => lin (coef V a f) A) = avg V a (lin (coef V a f)) from rfl,
      avg_lin h.le hs]; ring
  · intro i hi
    have e : deg V a (rest V a f) i = 0 := by
      have h3 := deg_lin ha h.le h2 hs hi
      have hc : a - 1 ≤ (V.erase i).card := by rw [card_erase_of_mem hi]; omega
      have h4 : deg V a (rest V a f) i = deg V a f i - avg V a f - deg V a (lin (coef V a f)) i := by
        unfold rest
        rw [deg_sub, deg_sub]
        congr 2
        exact avg_const hc _
      have hM : (0:ℝ) < V.card - 1 := by
        have : (1:ℝ) < V.card := by exact_mod_cast h2
        linarith
      have hM2 : (0:ℝ) < V.card - a := by
        have : (a:ℝ) < V.card := by exact_mod_cast h
        linarith
      rw [h4]
      refine mul_right_cancel₀ hM.ne' ?_
      rw [sub_mul, h3, coef]
      field_simp; ring
    obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [sum_through hi]
    exact null1_of_avg (by rw [card_erase_of_mem hi]; omega) e

/-- functions orthogonal to linear ones -/
theorem Null2.orth (h : Null2 V a g) (c : ℕ → ℝ) : avg V a (fun A => g A * lin c A) = 0 := by
  unfold avg
  rw [div_eq_zero_iff]; left
  have : ∀ A ∈ V.powersetCard a, g A * lin c A = ∑ i ∈ V, c i * (if i ∈ A then g A else 0) := by
    intro A hA
    rw [lin, mul_sum]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hA).1]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_congr rfl this, sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [← mul_sum, ← sum_filter, h.2 i hi, mul_zero]

/-- the correlation of `f` with a centred linear function is that of its linear part -/
theorem avg_mul_lin (ha : 0 < a) (h : a < V.card) (f : Finset ℕ → ℝ) (hs : ps c V 1 = 0) :
    avg V a (fun A => f A * lin c A) = avg V a (fun A => lin (coef V a f) A * lin c A) := by
  have h1 := (rest_null ha h f).orth c
  have e : ∀ A ⊆ V, A.card = a → rest V a f A * lin c A =
      f A * lin c A - avg V a f * lin c A - lin (coef V a f) A * lin c A := by
    intro A _ _; unfold rest; ring
  rw [avg_congr e, avg_sub, avg_sub, avg_mul_left,
    show avg V a (fun A => lin c A) = avg V a (lin c) from rfl, avg_lin h.le hs] at h1
  linarith

theorem pythagoras (ha : 0 < a) (h : a < V.card) (f : Finset ℕ → ℝ) :
    avg V a (fun A => f A ^ 2) = avg V a f ^ 2 + avg V a (fun A => lin (coef V a f) A ^ 2) +
      avg V a (fun A => rest V a f A ^ 2) := by
  have hs := coef_sum ha h.le f
  have h1 := (rest_null ha h f).orth (coef V a f)
  have h2 := (rest_null ha h f).1.avg_eq_zero
  have h3 := avg_lin h.le hs
  have e : ∀ A ⊆ V, A.card = a → f A ^ 2 = avg V a f ^ 2 + lin (coef V a f) A ^ 2 + rest V a f A ^ 2
      + (2 * (rest V a f A * lin (coef V a f) A) + 2 * avg V a f * rest V a f A +
        2 * avg V a f * lin (coef V a f) A) := by
    intro A _ _; unfold rest; ring
  rw [avg_congr e, avg_add, avg_add, avg_add, avg_add, avg_add, avg_mul_left, avg_mul_left, avg_mul_left,
    avg_const h.le, h1, show avg V a (fun A => rest V a f A) = avg V a (rest V a f) from rfl, h2,
    show avg V a (fun A => lin (coef V a f) A) = avg V a (lin (coef V a f)) from rfl, h3]
  ring

/-- **Lemma 3(b)**: the operator on a `u`-layer of an `l * u`-set -/
theorem disj_expand (hu : 0 < u) (hl : 2 ≤ l) (hV : V.card = l * u) (f : Finset ℕ → ℝ) {B : Finset ℕ}
    (hB : B ⊆ V) (hBc : B.card = u) :
    avg (V \ B) u f = avg V u f - lin (coef V u f) B / (l - 1) + avg (V \ B) u (rest V u f) := by
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hc : (V \ B).card = (l-1) * u := by
    rw [card_sdiff_of_subset hB, hV, hBc, Nat.sub_mul, one_mul]
  have hc2 : u ≤ (V \ B).card := by rw [hc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hlt : u < V.card := by rw [hV]; nlinarith
  have hs := lin_univ (coef_sum hu hlt.le f)
  have h1 : lin (coef V u f) (V \ B) = - lin (coef V u f) B := by
    have := sum_sdiff (f := coef V u f) hB
    unfold lin at *; linarith
  have h2 := mean1 (c := coef V u f) hc2
  have h3 : ps (coef V u f) (V \ B) 1 = - lin (coef V u f) B := by
    rw [← h1]; simp [ps, lin]
  rw [h3, pi1, hc] at h2
  unfold rest
  rw [avg_sub, avg_sub, avg_const hc2, show avg (V \ B) u (fun A => lin (coef V u f) A) =
    avg (V \ B) u (lin (coef V u f)) from rfl, h2]
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  have : (l:ℝ) - 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

/-- the remainder is small -/
theorem rest_small (hu : 0 < u) (hl : 3 ≤ l) (hV : V.card = l * u) (f : Finset ℕ → ℝ) :
    ((l:ℝ) - 1) ^ 4 * avg V u (fun B => avg (V \ B) u (rest V u f) ^ 2) ≤ avg V u (fun A => f A ^ 2) := by
  have hl' : (3:ℝ) ≤ l := by exact_mod_cast hl
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hlt : u < V.card := by rw [hV]; nlinarith
  have h1 := var_disj2 (V := V) (a := u) (b := u) hu (by rw [hV]; nlinarith) (by rw [hV]; nlinarith)
    _ (rest_null hu hlt f)
  have h2 := pythagoras hu hlt f
  have h3 : 0 ≤ avg V u (fun A => lin (coef V u f) A ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  have h4 : 0 ≤ avg V u (fun A => rest V u f A ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  have h5 : 0 ≤ avg V u (fun B => avg (V \ B) u (rest V u f) ^ 2) := avg_nonneg fun _ _ _ => sq_nonneg _
  have h6 : avg V u (fun A => rest V u f A ^ 2) ≤ avg V u (fun A => f A ^ 2) := by
    nlinarith [sq_nonneg (avg V u f)]
  refine le_trans ?_ h6
  rw [hV] at h1
  push_cast at h1
  set X := avg V u (fun B => avg (V \ B) u (rest V u f) ^ 2)
  set Y := avg V u (fun A => rest V u f A ^ 2)
  obtain hu1 | hu1 := hu'.eq_or_lt
  · -- u = 1 : the remainder vanishes
    have hu1' : u = 1 := by exact_mod_cast hu1.symm
    rw [← hu1] at h1
    have e : ((l:ℝ) * 1 - 1) * (l*1-1-1) * ((l*1-1) * (l*1-1-1)) * X ≤ 0 := by linarith
    have p : 0 < ((l:ℝ) * 1 - 1) * (l*1-1-1) * ((l*1-1) * (l*1-1-1)) := by
      have : (0:ℝ) < l * 1 - 1 := by linarith
      have : (0:ℝ) < l * 1 - 1 - 1 := by linarith
      positivity
    have : X ≤ 0 := by
      by_contra hn
      push Not at hn
      nlinarith [mul_pos p hn]
    have : X = 0 := le_antisymm this h5
    rw [this, mul_zero]; exact h4
  · have q1 : 0 ≤ ((l:ℝ)-1) * (u - 1) := by apply mul_nonneg <;> linarith
    have q2 : ((l:ℝ)-1) * (u-1) ≤ l * u - u - 1 := by nlinarith
    have q3 : (0:ℝ) < u * (u-1) := by apply mul_pos <;> linarith
    have q4 : ((l:ℝ)-1)^4 * (u * (u-1))^2 ≤ (l*u-u) * (l*u-u-1) * ((l*u-u) * (l*u-u-1)) := by
      have e1 : ((l:ℝ)-1)^4 * (u * (u-1))^2 = (((l:ℝ)-1) * u)^2 * (((l:ℝ)-1) * (u - 1))^2 := by ring
      have e2 : ((l:ℝ)*u-u) * (l*u-u-1) * ((l*u-u) * (l*u-u-1)) = (((l:ℝ)-1) * u)^2 * (l*u-u-1)^2 := by ring
      rw [e1, e2]; gcongr
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ((u:ℝ) * (u-1))^2)
    calc ((u:ℝ) * (u-1))^2 * (((l:ℝ)-1)^4 * X) = ((l:ℝ)-1)^4 * (u * (u-1))^2 * X := by ring
      _ ≤ (l*u-u) * (l*u-u-1) * ((l*u-u) * (l*u-u-1)) * X := by gcongr
      _ ≤ u * (u - 1) * (u * (u - 1)) * Y := h1
      _ = _ := by ring

end StarProofLastStretch
