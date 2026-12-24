module

public import OddHulls.C.Four

/-! `n = 4`, odd `7 ≤ k ≤ 37`: from the check `f4` to `Four k X`, one lemma for each part of the checker. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)
open Check

/-- What `four` checks, without the forced values. The constants are existential, since the tests alone make them bounds. -/
structure FourOk (r : ℕ × ℕ × ℕ × ℕ × ℕ) (H : List ℕ) (Au Bu Al Bl C Ξ δ : ℕ) : Prop where
  wave : waveCheck (2 * r.1) (r.1 + 1) H = true
  basic : 5 ≤ r.1 ∧ r.1 % 2 = 1 ∧ ContactOk r.1 H Au Bu Al Bl
  low : r.1 = 7 ∨ 77700000 ≤ r.2.1 ∧ LowOk r.1 H Au Al Bl C Ξ δ ∧
    words (mkL r.1 H Al C Ξ δ) [(2, 0, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)] = true
  leaves : ∀ a < r.1, ∀ b < r.1, 6 * Bu + gain r.1 H Au Bl a + gain r.1 H Au Bl b + gain r.1 H Au Bl ((2 * r.1 - a - b) % r.1) ≤ r.2.1

theorem leaves_ok {k B X : ℕ} {g : ℕ → ℕ}
    (h : (forceList force ((List.range k).map g) fun G =>
      upto k fun a => upto k fun b => Nat.ble (B + G.getD a 0 + G.getD b 0 + G.getD ((2 * k - a - b) % k) 0) X) = true) :
    ∀ a < k, ∀ b < k, B + g a + g b + g ((2 * k - a - b) % k) ≤ X := fun a ha b hb => by
  rw [forceList_eq fun x f => force_eq x f] at h
  have e : ∀ i < k, ((List.range k).map g).getD i 0 = g i := fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  have := Nat.le_of_ble_eq_true (upto_true (upto_true h a ha) b hb)
  rwa [e a ha, e b hb, e _ (Nat.mod_lt _ (by omega))] at this

theorem low_ok {k X : ℕ} {p : Prop} [Decidable p] {w : Bool} (h : (Nat.beq k 7 || Nat.ble 77700000 X && decide p && w) = true) :
    k = 7 ∨ 77700000 ≤ X ∧ p ∧ w = true := by
  rcases (Bool.or_eq_true _ _ ▸ h : _ ∨ _) with h | h
  · exact .inl (Nat.eq_of_beq_eq_true h)
  · rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact .inr ⟨Nat.le_of_ble_eq_true h.1.1, of_decide_eq_true h.1.2, h.2⟩

theorem four_ok {r : ℕ × ℕ × ℕ × ℕ × ℕ} (h : four r = true) : ∃ H Au Bu Al Bl C Ξ δ, FourOk r H Au Bu Al Bl C Ξ δ := by
  unfold four at h
  dsimp only at h
  rw [forceList_eq fun x f => force_eq x f] at h
  iterate 7 rw [force_eq] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, h1, of_decide_eq_true h2, low_ok h3, leaves_ok h4⟩

variable {r : ℕ × ℕ × ℕ × ℕ × ℕ} {H : List ℕ} {Au Bu Al Bl C Ξ δ : ℕ}

/-- Three leaves on one cell. -/
theorem FourOk.claw (h : FourOk r H Au Bu Al Bl C Ξ δ) : ∃ (G : ℕ → ℝ) (V : ℝ), (∀ a, 0 ≤ G a) ∧
    (∀ a < r.1, sin (2 * a * ang r.1) + same r.1 a ≤ 2 * contactOne r.1 + G a) ∧
    (∀ a < r.1, ∀ b < r.1, G a + G b + G ((2 * r.1 - a - b) % r.1) ≤ V) ∧ 6 * contactOne r.1 + V ≤ (r.2.1 : ℝ) / D := by
  obtain ⟨hk, ho, hC⟩ := h.basic
  have hH := half_ok hk h.wave
  have b4 := (contact_bounds hk hH hC).2.2.2
  refine ⟨fun a => (gain r.1 H Au Bl a : ℕ) / (D : ℕ), (r.2.1 - 6 * Bu) / D, fun a => by positivity,
    fun a ha => gain_ok hk (Nat.odd_iff.2 ho) hH hC ha, fun a ha b hb => ?_, ?_⟩
  · have : ((6 * Bu + gain r.1 H Au Bl a + gain r.1 H Au Bl b + gain r.1 H Au Bl ((2 * r.1 - a - b) % r.1) : ℕ) : ℝ) ≤ r.2.1 := by
      exact_mod_cast h.leaves a ha b hb
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ D_pos.le
    push_cast at this ⊢; linarith
  · rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ D_pos]; linarith

/-- The word of `k ≥ 9`. -/
theorem FourOk.word (hP : Target.path_value) (h : FourOk r H Au Bu Al Bl C Ξ δ) (h7 : r.1 ≠ 7) :
    777 / 100 ≤ (r.2.1 : ℝ) / D ∧ ∃ Y, Reaches r.1 3 Y ∧ cell2 r.1 + (r.2.1 : ℝ) / D < Y := by
  obtain ⟨hk, ho, hC⟩ := h.basic
  have ho := Nat.odd_iff.2 ho
  obtain ⟨h1, h2, h3⟩ := h.low.resolve_left h7
  have ok := mkL_ok hk ho (half_ok hk h.wave) hC h2
  have h4 := List.all_eq_true.1 h3 _ (List.mem_singleton_self _)
  rw [forceList_eq fun x f => force_eq x f] at h4
  obtain ⟨Y, hY, hX⟩ := lowWord_ok hP ok ho (by omega) h4
  refine ⟨?_, Y, hY, ?_⟩
  · have : ((77700000 : ℕ) : ℝ) ≤ r.2.1 := by exact_mod_cast h1
    rw [le_div_iff₀ D_pos]; push_cast at this ⊢; linarith
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ D_pos]; exact hX

/-! ### `k = 7` -/

/-- `a x + c ≤ X` for all entries `x` of `l`, with `x` at the scale `D²`. -/
def rowCheck (l : List ℕ) (a c X : ℕ) : Bool := Nat.ble c X && l.all fun x => Nat.ble (a * x + c * D) (X * D)
theorem rowCheck_ok {l : List ℕ} {a c X : ℕ} (h : rowCheck l a c X = true) (i : ℕ) : (a * (l.getD i 0 : ℕ) + c * (D : ℕ) : ℝ) ≤ X * (D : ℕ) := by
  rw [rowCheck, Bool.and_eq_true] at h
  have : a * l.getD i 0 + c * D ≤ X * D := by
    rw [List.getD_eq_getElem?_getD]
    rcases lt_or_ge i l.length with hi | hi
    · rw [List.getElem?_eq_getElem hi]; exact Nat.le_of_ble_eq_true (List.all_eq_true.1 h.2 _ (List.getElem_mem hi))
    · rw [List.getElem?_eq_none hi, Option.getD_none, Nat.mul_zero, Nat.zero_add]; exact Nat.mul_le_mul_right D (Nat.le_of_ble_eq_true h.1)
  exact_mod_cast this

/-- Two-sided paths at `k = 7` cost at most `X`. -/
def pathSeven (X : ℕ) : Bool := rowCheck (rows c7 1 1) 2 (2 * 10953233) X && rowCheck (rows c7 2 1) 1 (3 * 10953233) X
theorem p7 : pathSeven 79000000 = true := by decide +kernel
theorem s7' : sevenOk 4 79000000 = true := by decide +kernel
/-- Wrong inputs are rejected: a bound below the paths, and one above the best word. -/
example : pathSeven 78800000 = false := by decide +kernel
example : sevenOk 4 79100000 = false := by decide +kernel

theorem ok7 : c7.Ok (2 * rad 7) (contactOne 7) ∧ contactOne 7 * D ≤ (10953233 : ℕ) := by
  have hC : ContactOk 7 H7 11099175 10953233 11099152 10953195 := by decide +kernel
  have hc : mk 7 H7 11099175 10953233 10953195 = c7 := by decide +kernel
  exact ⟨hc ▸ contact_mk (by norm_num) (by decide) h7 hC, (contact_bounds (by norm_num) h7 hC).2.2.2⟩

theorem path_seven {X : ℕ} (h : pathSeven X = true) : ∃ E₁ E₂ : ℝ, (∀ d, RowLe 7 (2 * rad 7) (contactOne 7) 1 1 d E₁) ∧
    (∀ d, RowLe 7 (2 * rad 7) (contactOne 7) 2 1 d E₂) ∧ max (2 * E₁ + 2 * contactOne 7) (E₂ + 3 * contactOne 7) ≤ (X : ℝ) / D := by
  obtain ⟨ok, hB⟩ := ok7
  rw [pathSeven, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hD := D_pos
  refine ⟨(X / D - 2 * contactOne 7) / 2, X / D - 3 * contactOne 7, fun d => ?_, fun d => ?_, max_le (by linarith) (by linarith)⟩
  · have h3 := rows_int ok 1 1 d
    rw [Nat.cast_one] at h3
    have h4 := rowCheck_ok h1 (idx c7.k d)
    refine fun y => (h3 y).trans ?_
    rw [div_le_iff₀ (by positivity), show ∀ x c : ℝ, (x / (D : ℕ) - 2 * c) / 2 * (D : ℕ) ^ 2 = (x * (D : ℕ) - 2 * (c * (D : ℕ)) * (D : ℕ)) / 2 from
      fun x c => by field_simp]
    have := mul_le_mul_of_nonneg_right hB hD.le
    push_cast at this h4 ⊢; linarith
  · have h3 := rows_int ok 2 1 d
    rw [Nat.cast_one, show ((2 : ℕ) : ℝ) = 2 from Nat.cast_ofNat] at h3
    have h4 := rowCheck_ok h2 (idx c7.k d)
    refine fun y => (h3 y).trans ?_
    rw [div_le_iff₀ (by positivity), show ∀ x c : ℝ, (x / (D : ℕ) - 3 * c) * (D : ℕ) ^ 2 = x * (D : ℕ) - 3 * (c * (D : ℕ)) * (D : ℕ) from
      fun x c => by field_simp]
    have := mul_le_mul_of_nonneg_right hB hD.le
    push_cast at this h4 ⊢; linarith

/-! ### All `k ≤ 37` -/

theorem four_small (hP : Target.path_value) (hw : Target.words_seven) {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (h37 : k ≤ 37) : ∃ X, Four k X := by
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ r4, r.1 = k := by
    have h : (List.range 38).all (fun k => Nat.ble k 6 || Nat.beq (k % 2) 0 || r4.any fun r => r.1 == k) = true := by decide +kernel
    have := List.all_eq_true.1 h k (List.mem_range.2 (by omega))
    rw [Bool.or_eq_true, Bool.or_eq_true] at this
    rcases this with (h | h) | h
    · have := Nat.le_of_ble_eq_true h; omega
    · have := Nat.eq_of_beq_eq_true h; have := Nat.odd_iff.1 ho; omega
    · obtain ⟨r, hr, e⟩ := List.any_eq_true.1 h; exact ⟨r, hr, eq_of_beq e⟩
  obtain ⟨H, Au, Bu, Al, Bl, C, Ξ, δ, h⟩ := four_ok (List.all_eq_true.1 f4 r hr)
  suffices t : _ ∧ _ from ⟨(r.2.1 : ℝ) / D, h.claw, t.1, t.2⟩
  by_cases h7 : r.1 = 7
  · have hX : r.2.1 = 79000000 := by
      have : (r4.all fun r => decide (r.1 = 7 → r.2.1 = 79000000)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.1 this r hr) h7
    rw [h7, hX]
    refine ⟨path_seven p7, _, hw 3 (by omega), ?_⟩
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ D_pos]; exact sevenOk_lt s7'
  · obtain ⟨h1, h2⟩ := h.word hP h7
    obtain ⟨E₁, E₂, R₁, R₂, hE⟩ := path_nine (k := r.1) (by have := Nat.odd_iff.1 ho; omega)
    exact ⟨⟨E₁, E₂, R₁, R₂, hE.trans h1⟩, h2⟩

end OddHulls.C
