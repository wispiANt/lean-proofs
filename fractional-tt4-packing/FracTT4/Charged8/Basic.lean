module

public import FracTT4.Local8.Basic
public import FracTT4.Charged8.Check

@[expose] public section

/-!
# The charged eight-vertex lemma `9 * link + inside ≥ 9`: soundness

Only the objective changes from `FracTT4.Local8.Basic`: `Good`, `good_rel`, `charged_of_good7`,
`weakDual` (cost `9` on links, `1` inside) and `good_of_check`. Relabeling, coverage and the list
lemmas are the Local8 ones (`open FracTT4.L8`).
-/

namespace FracTT4.C8

open Finset
open FracTT4.L8

section Real

open scoped Classical

/-- The charged statement at a marked vertex. -/
def Good (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) (v : Fin 8) : Prop :=
  IsCover T y → (∀ u, inside T y (univ.erase v) ≤ inside T y (univ.erase u)) →
    9 * link T y v + inside T y (univ.erase v) ≥ 9

theorem good_rel {T : Tournament 8} {y : Fin 8 × Fin 8 → ℝ} {σ : Equiv.Perm (Fin 8)} {v : Fin 8}
    (h : Good (rel T σ) (rely y σ) v) : Good T y (σ v) := by
  intro hc hmin
  have := h (cover_rel hc) (fun u => by
    rw [inside_rel, inside_rel, erase_map σ, erase_map σ]; exact hmin (σ u))
  rwa [link_rel, inside_rel, erase_map σ] at this

theorem charged_of_good7 (h : ∀ T y, Good T y 7) :
    ∀ (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) (v : Fin 8), IsCover T y →
      (∀ u, inside T y (univ.erase v) ≤ inside T y (univ.erase u)) →
      9 * link T y v + inside T y (univ.erase v) ≥ 9 := by
  intro T y v
  have := good_rel (σ := Equiv.swap v 7) (h (rel T (Equiv.swap v 7)) (rely y (Equiv.swap v 7)))
  rw [Equiv.swap_apply_right] at this
  exact this

/-- **Weak duality** for the charged LP at the mark `7` (cost `9` on links, `1` inside). -/
theorem weakDual (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) (hc : IsCover T y)
    (hmin : ∀ u, inside T y (univ.erase 7) ≤ inside T y (univ.erase u))
    {ι : Type} (I : Finset ι) (Q : ι → Finset (Fin 8)) (w : ι → ℝ) (ν : Fin 8 → ℝ)
    (hQ : ∀ k ∈ I, Q k ∈ tt4 T) (hw : ∀ k ∈ I, 0 ≤ w k) (hν : ∀ u, 0 ≤ ν u)
    (hcoef : ∀ i j : Fin 8, i < j →
      (∑ k ∈ I, if i ∈ Q k ∧ j ∈ Q k then w k else 0) +
        (∑ u ∈ univ.erase (7 : Fin 8), ν u * (swapCoef u i j : ℝ)) ≤ if j = 7 then 9 else 1)
    (hval : 9 ≤ ∑ k ∈ I, w k) : 9 ≤ 9 * link T y 7 + inside T y (univ.erase 7) := by
  set E := (univ : Finset (Fin 8)).erase 7 with hE
  let X : Fin 8 × Fin 8 → ℝ := fun e => ∑ k ∈ I, if e.1 ∈ Q k ∧ e.2 ∈ Q k then w k else 0
  let Y : Fin 8 × Fin 8 → ℝ := fun e => ∑ u ∈ E, ν u * (swapCoef u e.1 e.2 : ℝ)
  -- the dual row inequality, arc by arc
  have hEarc : ∀ e : Fin 8 × Fin 8, T.adj e.1 e.2 →
      X e + Y e ≤ if e.1 = 7 ∨ e.2 = 7 then 9 else 1 := by
    rintro ⟨a, b⟩ hab
    have hne : a ≠ b := fun h => T.irrefl a (h ▸ hab)
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hcoef a b h
      have ha7 := ne7_of_lt h
      simp only [X, Y]
      simpa [ha7] using h1
    · have h1 := hcoef b a h
      have hb7 := ne7_of_lt h
      have hX : X (a, b) = ∑ k ∈ I, if b ∈ Q k ∧ a ∈ Q k then w k else 0 := by
        apply Finset.sum_congr rfl; intro k _
        by_cases ha : a ∈ Q k <;> by_cases hb : b ∈ Q k <;> simp [ha, hb]
      have hY : Y (a, b) = ∑ u ∈ E, ν u * (swapCoef u b a : ℝ) := by
        apply Finset.sum_congr rfl; intro u _; rw [swapCoef_comm]
      rw [hX, hY]
      simpa [hb7] using h1
  have hlink : ∑ e, (if T.adj e.1 e.2 then (X e + Y e) * y e else 0) ≤
      9 * link T y 7 + inside T y E := by
    rw [link_eq, inside_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    by_cases hadj : T.adj e.1 e.2
    · have h := hEarc e hadj
      have hy := hc.1 e
      rw [if_pos hadj]
      rcases em (e.1 = 7 ∨ e.2 = 7) with h7 | h7
      · have hin : ¬ (e.1 ∈ E ∧ e.2 ∈ E ∧ T.adj e.1 e.2) := by
          rintro ⟨h1, h2, -⟩
          rw [hE, Finset.mem_erase] at h1 h2
          rcases h7 with h7 | h7
          · exact h1.1 h7
          · exact h2.1 h7
        rw [if_pos ⟨hadj, h7⟩, if_neg hin]; rw [if_pos h7] at h; nlinarith
      · have hin : e.1 ∈ E ∧ e.2 ∈ E ∧ T.adj e.1 e.2 := by
          rw [hE, Finset.mem_erase, Finset.mem_erase]
          exact ⟨⟨fun h' => h7 (Or.inl h'), Finset.mem_univ _⟩,
            ⟨fun h' => h7 (Or.inr h'), Finset.mem_univ _⟩, hadj⟩
        rw [if_neg (fun h' => h7 h'.2), if_pos hin]; rw [if_neg h7] at h; nlinarith
    · simp [hadj]
  have hsplit : ∑ e, (if T.adj e.1 e.2 then (X e + Y e) * y e else 0) =
      (∑ e, if T.adj e.1 e.2 then X e * y e else 0) +
        ∑ e, (if T.adj e.1 e.2 then Y e * y e else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  have hXk : ∀ k ∈ I, w k * inside T y (Q k) =
      ∑ e, (if T.adj e.1 e.2 then (if e.1 ∈ Q k ∧ e.2 ∈ Q k then w k else 0) * y e else 0) := by
    intro k _
    rw [inside_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h1 : e.1 ∈ Q k <;> by_cases h2 : e.2 ∈ Q k <;> by_cases h3 : T.adj e.1 e.2 <;>
      simp [h1, h2, h3]
  have hX : ∑ e, (if T.adj e.1 e.2 then X e * y e else 0) = ∑ k ∈ I, w k * inside T y (Q k) := by
    rw [Finset.sum_congr rfl hXk, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h3 : T.adj e.1 e.2
    · simp [h3, X, Finset.sum_mul]
    · simp [h3]
  have hYu : ∀ u ∈ E, ν u * (inside T y (univ.erase u) - inside T y (univ.erase 7)) =
      ∑ e, (if T.adj e.1 e.2 then ν u * (swapCoef u e.1 e.2 : ℝ) * y e else 0) := by
    intro u _
    rw [inside_eq, inside_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h3 : T.adj e.1 e.2
    · simp only [h3, and_true, if_true, Finset.mem_erase, Finset.mem_univ, swapCoef]
      split_ifs <;> simp <;> ring
    · simp [h3]
  have hY : ∑ e, (if T.adj e.1 e.2 then Y e * y e else 0) =
      ∑ u ∈ E, ν u * (inside T y (univ.erase u) - inside T y (univ.erase 7)) := by
    rw [Finset.sum_congr rfl hYu, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h3 : T.adj e.1 e.2
    · simp [h3, Y, Finset.sum_mul]
    · simp [h3]
  have hXlb : ∑ k ∈ I, w k ≤ ∑ k ∈ I, w k * inside T y (Q k) := by
    apply Finset.sum_le_sum
    intro k hk
    exact le_mul_of_one_le_right (hw k hk) (hc.2 _ (hQ k hk))
  have hYlb : 0 ≤ ∑ u ∈ E, ν u * (inside T y (univ.erase u) - inside T y (univ.erase 7)) := by
    apply Finset.sum_nonneg
    intro u _
    exact mul_nonneg (hν u) (sub_nonneg.2 (hmin u))
  linarith [hlink, hsplit, hX, hY, hXlb, hYlb, hval]

/-! ## Soundness of the certificate check -/

theorem good_of_check (T : Tournament 8) (G : ℕ → ℕ → Bool)
    (hG : ∀ i j : Fin 8, T.adj i j ↔ G i j = true) (c : Cert) (hc : check G c = true)
    (y : Fin 8 × Fin 8 → ℝ) : Good T y 7 := by
  intro hcov hmin
  simp only [check, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
  obtain ⟨⟨⟨hd, hv⟩, hq⟩, hp⟩ := hc
  rw [lall_iff] at hq hp
  have hdR : (0 : ℝ) < c.den := by exact_mod_cast hd
  have hqk : ∀ k ∈ Finset.range c.cv.length, quadOK G (c.cv.getD k Cov.zero) = true :=
    fun k hk => hq _ (getD_mem _ (Finset.mem_range.1 hk))
  set ν : Fin 8 → ℝ := fun u => (lget c.s u.val : ℝ) / c.den with hν
  refine weakDual T y hcov hmin (Finset.range c.cv.length) (fun k => quadSet (c.cv.getD k Cov.zero))
    (fun k => ((c.cv.getD k Cov.zero).w : ℝ) / c.den) ν
    (fun k hk => quadSet_mem T G hG (hqk k hk)) (fun k _ => by positivity) (fun u => by positivity)
    ?_ ?_
  · intro i j hij
    have hi7 := ne7_of_lt hij
    have hpair : pairOK c i j = true := hp _ (mem_pairs i j hij)
    -- the TT4 part is `load / den`
    have hload : (∑ k ∈ Finset.range c.cv.length,
        if i ∈ quadSet (c.cv.getD k Cov.zero) ∧ j ∈ quadSet (c.cv.getD k Cov.zero)
        then ((c.cv.getD k Cov.zero).w : ℝ) / c.den else 0) = (L8.load c.cv i j : ℝ) / c.den := by
      rw [L8.load, lsum_eq, list_sum_getD Cov.zero, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [mem_quadSet_iff (hqk k hk)]
      exact ite_cast_div _ _ _ _
    rw [hload]
    by_cases hj7 : j = 7
    · subst hj7
      have hb : (((7 : Fin 8) : ℕ) == 7) = true := rfl
      rw [pairOK, hb, cond_true, Nat.ble_eq] at hpair
      have hS : ∑ u ∈ (univ : Finset (Fin 8)).erase 7, ν u = (stot c.s : ℝ) / c.den := by
        rw [sum_erase7 (fun n => (lget c.s n : ℝ) / c.den)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, stot]
        push_cast; ring
      rw [swap_mark ν hi7, hS, if_pos rfl]
      have hN : (L8.load c.cv i ((7 : Fin 8) : ℕ) : ℝ) + stot c.s ≤ 9 * c.den + lget c.s i := by
        exact_mod_cast hpair
      have e : (L8.load c.cv i ((7 : Fin 8) : ℕ) : ℝ) / c.den + ((stot c.s : ℝ) / c.den - ν i) =
          ((L8.load c.cv i ((7 : Fin 8) : ℕ) : ℝ) + stot c.s - lget c.s i) / c.den := by
        rw [hν]; ring
      rw [e, div_le_iff₀ hdR]
      linarith
    · have hb : ((j : ℕ) == 7) = false := by
        have : (j : ℕ) ≠ 7 := fun h => hj7 (Fin.ext h)
        simpa using this
      rw [pairOK, hb, cond_false, Nat.ble_eq] at hpair
      rw [swap_inside ν (ne_of_lt hij) hi7 hj7, if_neg hj7]
      have hN : (L8.load c.cv i j : ℝ) ≤ c.den + lget c.s i + lget c.s j := by exact_mod_cast hpair
      have e : (L8.load c.cv i j : ℝ) / c.den + -(ν i + ν j) =
          ((L8.load c.cv i j : ℝ) - lget c.s i - lget c.s j) / c.den := by
        rw [hν]; ring
      rw [e, div_le_iff₀ hdR]
      linarith
  · rw [← Finset.sum_div, ← Nat.cast_sum, ← list_sum_getD Cov.zero Cov.w, ← lsum_eq,
      le_div_iff₀ hdR]
    have : (9 : ℝ) * c.den ≤ (lsum Cov.w c.cv : ℕ) := by exact_mod_cast hv
    linarith

end Real

theorem rowOK_sound {R : ℕ} {cs : List Cert} (h : rowOK R cs = true) :
    ∀ m < 128, ∃ c, check (extArc 7 R m) c = true := by
  have h' : (allIdx (fun m c => check (extArc 7 R m) c) cs 0 &&
      Nat.beq (lsum (fun _ => 1) cs) 128) = true := h
  rw [Bool.and_eq_true] at h'
  have hlen := Nat.eq_of_beq_eq_true h'.2
  rw [lsum_one] at hlen
  intro m hm
  exact allIdx_sound h'.1 m (Nat.zero_le _) (by omega)

theorem groupsOK_sound {gs : List (Nat × List Cert)} (h : groupsOK gs = true) :
    ∀ R ∈ gs.map Prod.fst, ∀ m < 128, ∃ c, check (extArc 7 R m) c = true := by
  intro R hR
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR
  exact rowOK_sound ((lall_iff.1 h) g hg)

end FracTT4.C8
