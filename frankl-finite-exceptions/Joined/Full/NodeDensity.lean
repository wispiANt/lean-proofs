module

public import Joined.Full.CellDensity
public import Joined.Full.NodeBudget

@[expose] public section

/-! 25.3(b): the likelihood bound at every node, for any number of marks at the density `ρ`. -/

open Finset Window WindowMerge LastTools WindowTree
open scoped BigOperators

namespace WindowFull

theorem shape_rows_pos (v : MergeShape) : 0 < v.rows := by
  induction v with
  | leaf n => exact Nat.succ_pos n
  | split l r hl hr => exact Nat.add_pos_left hl r.rows

theorem marked_slots_card {N slots : ℕ} (label : Fin slots ↪ Fin N) {marks : ℕ}
    (h : marks ≤ slots) : (designatedMarkedSlots label marks).card = marks := by
  unfold designatedMarkedSlots
  rw [card_map]
  have he : univ.map (Fin.castLEEmb h) = (univ : Finset (Fin slots)).filter (fun j => j.val < marks) := by
    ext x
    simp only [mem_map, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
  rw [← he, card_map, card_univ, Fintype.card_fin]

/-- A block of `b` recipients in a top group of at least `r/3` rows receives at most
`3 b (marks + r) / r` marks. -/
theorem received_marks_le {r rows marks : ℕ} (hr : 0 < r) (hrows : r ≤ 3 * rows)
    (start b : ℕ) :
    ((receivedSlots 0 marks rows (Ico start (start + b))).card : ℝ) ≤
      3 * b * ((marks : ℝ) + r) / r := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have h := receivedMarkedSlots_card marks rows (Ico start (start + b))
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h
  have h₁ : ((receivedSlots 0 marks rows (Ico start (start + b))).card : ℝ) ≤
      b * ((marks / rows : ℕ) + 1) := by exact_mod_cast h
  have hrows' : (r : ℝ) ≤ 3 * rows := by exact_mod_cast hrows
  have hrow₀ : (0 : ℝ) < rows := by linarith
  have h₂ : ((marks / rows : ℕ) : ℝ) ≤ 3 * marks / r :=
    Nat.cast_div_le.trans (by
      rw [div_le_div_iff₀ hrow₀ hr₀]
      nlinarith [(Nat.cast_nonneg marks : (0 : ℝ) ≤ marks)])
  refine h₁.trans ?_
  calc
    _ ≤ (b : ℝ) * (3 * marks / r + 3) := by gcongr; linarith
    _ = _ := by field_simp

theorem node_density {m N slots marks r K g L : ℕ} (M : Row m) (label : Fin slots ↪ Fin N)
    (hmark : marks ≤ slots) {t s : MergeShape} (hrts : t.rows + s.rows = r)
    (ht : 5 * t.rows ≤ 3 * r) (hs : 5 * s.rows ≤ 3 * r) (hK : 0 < K) (hg : 0 < g)
    (hLI : 20 * L ≤ K) (hLO : 20 * L ≤ g) (hI : 19 * (r * K) ≤ 20 * m)
    (hO : 19 * (r * g) ≤ 20 * N) (hO' : N ≤ r * g) {w : Fin m → ℝ} {u : Fin N → ℝ}
    {D ρ₁ ρ₂ τ : ℝ} (hD : 0 < D) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₁' : 24 * ρ₁ ≤ 1)
    (hρ₂' : 24 * ρ₂ ≤ 1) (hd₁ : (M.card : ℝ) ≤ ρ₁ * m) (hd₂ : (marks : ℝ) + r ≤ ρ₂ * N)
    (hw : ∀ x, 1 / D ≤ w x) (hu : ∀ x, 1 / D ≤ u x)
    (how : ∀ x y, ρ₁ * |w x - w y| ≤ D) (hou : ∀ x y, ρ₂ * |u x - u y| ≤ D)
    (hsw : ρ₁^2 * ∑ x, (w x - 1)^2 ≤ r * τ^2) (hsu : ρ₂^2 * ∑ x, (u x - 1)^2 ≤ r * τ^2) :
    NodeDensity M label marks w u t s r K g L (tiltConstant D * τ^2) (tiltConstant D * τ^2) := by
  intro j v hfit hb
  have hv := shape_rows_pos v
  have hr : 0 < r := by have := shape_rows_pos t; omega
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  constructor
  · intro Q
    obtain ⟨h₁, h₂, _, h₄⟩ := nonroot_tilt_pool_room r v.rows K L m (v.rows * (K - L)) hr hK hb hLI
      hI le_rfl (Nat.mul_le_mul_left _ (by omega))
    have h := cell_density (A := (univ : Row m)) (w := w) (k := v.rows * (K - L)) (j := M.card)
      (i := 0) (r := r) (b := v.rows) (τ := τ) hD hρ₁ hρ₁' hr (fun x _ => hw x)
      (fun x _ y _ => how x y) hsw (by push_cast; positivity)
      (by rw [card_univ, Fintype.card_fin]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      (Nat.mul_pos hv (by omega)) (by simpa using h₁) (by simpa using h₂) (by simpa using h₄)
    exact h
  · intro T i Q
    obtain ⟨h₁, h₂, _, h₄⟩ := nonroot_tilt_pool_room r v.rows g L N (v.rows * (g + L)) hr hg hb hLO
      hO (Nat.mul_le_mul_left _ (by omega)) le_rfl
    have hT : T.card = marks := marked_slots_card label hmark
    have hiR : (i : ℝ) ≤ 3 * v.rows * ((marks : ℝ) + r) / r := by
      rcases hfit with h | ⟨h, h'⟩
      · have hj : j < t.rows := by omega
        have := cyclic_marked_repeat_count label (shape_rows_pos t) hmark j v.rows
        have he : i = (receivedSlots 0 marks t.rows (Ico j (j + v.rows))).card := by
          rw [← this]
          simp only [i, T, designatedMarkedSlots, designatedForestNode, hj, ite_true]
        rw [he]
        exact received_marks_le hr (by omega) j v.rows
      · have hj : ¬ j < t.rows := by omega
        have := cyclic_marked_repeat_count label (shape_rows_pos s) hmark (j - t.rows) v.rows
        have he : i = (receivedSlots 0 marks s.rows
            (Ico (j - t.rows) (j - t.rows + v.rows))).card := by
          rw [← this]
          simp only [i, T, designatedMarkedSlots, designatedForestNode, hj, ite_false]
        rw [he]
        exact received_marks_le hr (by omega) (j - t.rows) v.rows
    have hO'' : (N : ℝ) ≤ r * g := by exact_mod_cast hO'
    have hi : (i : ℝ) ≤ 4 * ρ₂ * (v.rows * (g + L) : ℕ) := by
      refine hiR.trans ?_
      rw [div_le_iff₀ hr₀]
      have e₁ : (marks : ℝ) + r ≤ ρ₂ * (r * g) := hd₂.trans (by gcongr)
      have e₂ := mul_le_mul_of_nonneg_left e₁ (show 0 ≤ 3 * (v.rows : ℝ) by positivity)
      push_cast
      have e₃ : 0 ≤ (v.rows : ℝ) * ρ₂ * r * g := by positivity
      have e₄ : 0 ≤ (v.rows : ℝ) * ρ₂ * r * L := by positivity
      nlinarith
    have h := cell_density (A := (univ : Row N)) (w := u) (k := v.rows * (g + L))
      (j := T.card - i) (i := i) (r := r) (b := v.rows) (τ := τ) hD hρ₂ hρ₂' hr
      (fun x _ => hu x) (fun x _ y _ => hou x y) hsu hi
      (by
        rw [card_univ, Fintype.card_fin]
        have : ((T.card - i : ℕ) : ℝ) ≤ marks := by
          rw [hT]; exact_mod_cast Nat.sub_le marks i
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
      (Nat.mul_pos hv (by omega)) (by simpa using h₁) (by simpa using h₂) (by simpa using h₄)
    exact h

end WindowFull
