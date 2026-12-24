module

public import OddHulls.D.Cells

/-! Soundness of the search `visit`: every connected set of cells that extends the start is covered. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open MeasureTheory Real Set
open Search
open scoped Pointwise

/-! ### Codes of lists -/

def IsCode (x : ℕ) : Prop := ∃ c, Small 31 c ∧ code c = x

theorem lift_codes (L : List ℕ) (hL : ∀ x ∈ L, IsCode x) : ∃ H : List Cell, (∀ c ∈ H, Small 31 c) ∧ H.map code = L := by
  induction L with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons x L ih =>
    obtain ⟨c, h1, h2⟩ := hL x (by simp)
    obtain ⟨H, h3, h4⟩ := ih fun y hy => hL y (by simp [hy])
    exact ⟨c :: H, by simpa [h1] using h3, by simp [h2, h4]⟩

theorem mem_codes {K : List Cell} (hK : ∀ c ∈ K, Small 31 c) {c : Cell} (hc : Small 31 c) :
    Search.mem (code c) (K.map code) = true ↔ c ∈ K := by
  rw [mem_iff, List.mem_map]
  exact ⟨fun ⟨d, h1, h2⟩ => code_inj (hK d h1) hc h2 ▸ h1, fun h => ⟨c, h, rfl⟩⟩

theorem mem_build (p q : ℕ) (H : List ℕ) : ∀ a v, ∀ x ∈ build p q H a v, x = p ∨ x = a ∨ x ∈ H := by
  induction H with
  | nil =>
    intro a v x hx
    change x ∈ cond (sees p a q) (cond v [] [a, p]) [a] at hx
    cases h : sees p a q <;> cases v <;> simp [h] at hx <;> tauto
  | cons b H ih =>
    intro a v x hx
    change x ∈ cond (sees p a b) (cond v (build p q H b true) (a :: p :: build p q H b true)) (a :: build p q H b false) at hx
    have h1 := ih b true x; have h2 := ih b false x
    rw [List.mem_cons]
    cases h : sees p a b <;> cases v <;> simp only [h, Bool.cond_true, Bool.cond_false, List.mem_cons] at hx <;> tauto

theorem mem_insert (p : ℕ) (H : List ℕ) : ∀ x ∈ Search.insert p H, x = p ∨ x ∈ H := by
  cases H with
  | nil => simp [Search.insert]
  | cons q H =>
    intro x hx
    change x ∈ cond (Search.out p q H q) (build p q H q (sees p (last H q) q)) (q :: H) at hx
    cases h : Search.out p q H q <;> rw [h] at hx
    · exact .inr hx
    · have := mem_build p q H _ _ x hx
      rw [List.mem_cons]; tauto

theorem insert_codes {a : Cell} (ha : Small 31 a) {H : List Cell} (hH : ∀ c ∈ H, Small 31 c) :
    ∃ H' : List Cell, (∀ c ∈ H', Small 31 c) ∧ H'.map code = Search.insert (code a) (H.map code) := by
  refine lift_codes _ fun x hx => ?_
  rcases mem_insert _ _ x hx with rfl | h
  · exact ⟨a, ha, rfl⟩
  · obtain ⟨c, h1, h2⟩ := List.mem_map.1 h
    exact ⟨c, hH c h1, h2⟩

/-! ### The hull of all chosen cells -/

def corn (K : List Cell) : List Cell := K.flatMap fun c => [co5 c 0, co5 c 1, co5 c 2, co5 c 3, co5 c 4]

theorem corn_small {K : List Cell} (hK : ∀ c ∈ K, Small 30 c) : ∀ c ∈ corn K, Small 31 c := by
  intro c hc
  obtain ⟨d, h1, h2⟩ := List.mem_flatMap.1 hc
  have := fun i => co_small (hK d h1) i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl | rfl | rfl | rfl <;> exact this _

theorem allCorners_cons (k : ℕ) (K : List ℕ) : allCorners (k :: K) = corners k fun a b c d e =>
    force a fun a => force b fun b => force c fun c => force d fun d => force e fun e =>
      a :: b :: c :: d :: e :: allCorners K := rfl

theorem allCorners_code {K : List Cell} (hK : ∀ c ∈ K, Small 30 c) : allCorners (K.map code) = (corn K).map code := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    rw [List.map_cons, allCorners_cons, corners_code (hK c (by simp))]
    simp only [force_eq]
    rw [ih fun c hc => hK c (by simp [hc])]
    simp [corn]

theorem insertAll_codes {S : List Cell} (hS : ∀ c ∈ S, Small 31 c) (k : List ℕ → Bool) : ∀ H : List Cell,
    (∀ c ∈ H, Small 31 c) → insertAll (S.map code) (H.map code) k = true →
    ∃ H' : List Cell, (∀ c ∈ H', Small 31 c) ∧ k (H'.map code) = true := by
  induction S with
  | nil => exact fun H hH h => ⟨H, hH, h⟩
  | cons p S ih =>
    intro H hH h
    change app (Search.insert (code p) (H.map code)) [] (fun H => insertAll (S.map code) H k) = true at h
    rw [app_eq, List.append_nil] at h
    obtain ⟨H', h1, h2⟩ := insert_codes (hS p (by simp)) hH
    rw [← h2] at h
    exact ih (fun c hc => hS c (by simp [hc])) H' h1 h

theorem full_sound {T : ℕ × ℕ} (hT : T.2 ≤ 1000) {K : List Cell} (hK : ∀ c ∈ K, Small 30 c) (h : ℤ)
    (S : full (L T.1 T.2) (K.map code) = true) : 2 * volume.real (shape h {c | c ∈ K}) ≤ val T := by
  match K, S with
  | [], S => exact absurd S (by simp [full])
  | c :: K, S =>
    set K' := c :: K
    change app (allCorners (K'.map code)) [] (fun S => app (allCorners ([c].map code)) [] fun H => insertAll S H _) = true at S
    rw [allCorners_code hK, allCorners_code (by simpa using hK c (by simp [K']))] at S
    simp only [app_eq, List.append_nil] at S
    have cs := corn_small hK
    obtain ⟨H, h1, h2⟩ := insertAll_codes cs _ _ (corn_small (by simpa using hK c (by simp [K']))) S
    match H, h2 with
    | [], h2 => exact absurd h2 (by simp)
    | [_], h2 => exact absurd h2 (by simp)
    | q :: a :: H, h2 =>
      simp only [List.map_cons, Bool.cond_false_right, Bool.and_eq_true] at h2
      obtain ⟨h2, h3⟩ := h2
      obtain ⟨u, v, f1, f2, f3⟩ := hull_sound (h := h) cs (fun c hc => h1 c (by simp [hc])) (h1 q (by simp)) (h1 a (by simp)) h2
      have f4 := Nat.le_of_ble_eq_true h3
      have f5 : (102334155 * u + 165580141 * v : ℤ) ≤ 102334155 * T.1 + 165580141 * T.2 := by
        rw [← f1, ← L_int]; exact_mod_cast f4
      have sub : shape h {c | c ∈ K'} ⊆ convexHull ℝ (pts h (corn K')) := by
        refine (shape_corners h _).trans (convexHull_mono (image_mono ?_))
        rintro _ ⟨d, hd, i, rfl⟩
        exact List.mem_flatMap.2 ⟨d, hd, by fin_cases i <;> simp⟩
      have fin : (pts h (corn K')).Finite := (List.finite_toSet _).image _
      have m := measureReal_mono (μ := volume) sub (fin.isCompact_convexHull ℝ).measure_lt_top.ne
      have pos := code_nonneg (u := T.1 - u) (v := T.2 - v) (by rw [abs_le] at f2 ⊢; omega) (by linarith)
      push_cast at pos
      have := mul_nonneg pos s1_pos.le
      unfold val
      nlinarith

end OddHulls.D
