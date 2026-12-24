module

public import OddHulls.C.Low
public import OddHulls.C.Unit

/-! From the checks to `loses_seven` for one `k` and a range of `n`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)

/-- `loses_seven` for one pair `k`, `n = m + 1`. -/
def Loses (k m : ℕ) : Prop := ∀ (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ),
  Animal k P σ → ¬ OneSided k P σ → ∃ X, hull2 k P σ < X ∧ Reaches k m X

/-- The targets of part A used for `n ≥ 5`. -/
structure Given : Prop where
  tree : Target.tree
  walk : Target.walk
  contact : Target.contact
  missing : Target.missing

namespace Check

theorem loses_item (h : Given) {c : Cst} (ok : c.Ok (2 * rad c.k) (contactOne c.k)) {M cap : ℕ} {ls : List ℕ} {q e X : ℕ}
    (hM : cap < M) (he : e ≠ 0 → q + 1 ≤ M) (hi : ItemOk c (tab c M) cap ls q e X)
    (hL : ∃ Y, Reaches c.k (q + 1) Y ∧ (X : ℝ) < (Y - cell2 c.k) * D) : Loses c.k (q + 1) := fun P σ hA h1 => by
  obtain ⟨Y, hY, hX⟩ := hL
  refine ⟨Y, ?_, hY⟩
  have key : (hull2 c.k P σ - cell2 c.k) * D ≤ X := by
    rcases unit_star h.tree h.walk h.contact h.missing ok.hk ok.ho hA h1 with ⟨l, one, S⟩ | T
    · rw [show (((q + 1 : ℕ) : ℝ) - 1) = q by push_cast; ring] at S
      exact item_star ok hM he hi S
    · rw [show ((q + 1 : ℕ) : ℝ) = q + 1 by push_cast; ring] at T
      exact item_triangle ok he hi T
  have := lt_of_mul_lt_mul_right (key.trans_lt hX) D_pos.le
  linarith

/-- Constants for `lowWord` from the table. -/
def mkL (k : ℕ) (H : List ℕ) (R C X δ : ℕ) : Lst := ⟨k, R, C, X, δ, (List.range (2 * k)).map (sO k H)⟩

/-- Bounds of the constants of `pathValue`. -/
def LowOk (k : ℕ) (H : List ℕ) (Au Al Bl C X δ : ℕ) : Prop :=
  Au ^ 2 * (H.getD 2 0 + 2) ^ 2 * (H.getD 4 0 + 2) ≤ 2 * 10 ^ 18 * D * δ ∧
    if k % 4 = 1 then C ≤ Bl ∧ X + 2 * δ ≤ 10 * H.getD 4 0
    else (C + δ) * D ≤ Al * dn k H (k - 1) ∧ 10 ^ 12 * X + 2 * (H.getD 2 0 + 2) * (H.getD 4 0 + 2) * Au ≤ 10 ^ 13 * H.getD 4 0
instance {k : ℕ} {H : List ℕ} {Au Al Bl C X δ : ℕ} : Decidable (LowOk k H Au Al Bl C X δ) := by
  unfold LowOk; infer_instance

theorem sO_ok {k : ℕ} {H : List ℕ} (hk : 5 ≤ k) (hH : Half k H) {r : ℕ} (hr : r < 2 * k) :
    ((sO k H r : ℕ) : ℝ) - D ≤ sin (r * ang k) * D := by
  have h3 := mul_ang hk
  have e : ∀ r ≤ k, sin (r * ang k) = sin ((min (2 * r) (2 * k - 2 * r) : ℕ) * (ang k / 2)) := fun r hr => by
    rcases le_total (2 * r) (2 * k - 2 * r) with h | h
    · rw [min_eq_left h]; congr 1; push_cast; ring
    · rw [min_eq_right h, ← sin_pi_sub, ← h3]; congr 1; push_cast [Nat.cast_sub (by omega : 2 * r ≤ 2 * k)]; ring
  unfold sO
  split_ifs with h
  · rw [e r h, Nat.cast_add, add_sub_cancel_left]
    exact dn_ok hH hk (by omega)
  · have h1 := up_ok hH hk (show min (2 * (r - k)) (2 * k - 2 * (r - k)) ≤ k by omega)
    rw [← e (r - k) (by omega)] at h1
    rw [show 4 * k - 2 * r = 2 * k - 2 * (r - k) by omega, Nat.cast_sub (show up k H _ ≤ D from Nat.sub_le _ _)]
    have h2 : sin (r * ang k) = - sin ((r - k : ℕ) * ang k) := by
      rw [← sin_add_pi]; congr 1; rw [← h3]; push_cast [Nat.cast_sub (by omega : k ≤ r)]; ring
    rw [h2]; linarith

theorem mkL_ok {k : ℕ} {H : List ℕ} (hk : 5 ≤ k) (ho : Odd k) (hH : Half k H) {Au Bu Al Bl C X δ : ℕ}
    (h : ContactOk k H Au Bu Al Bl) (h' : LowOk k H Au Al Bl C X δ) : (mkL k H Al C X δ).Ok := by
  obtain ⟨A1, A2, B2, -⟩ := contact_bounds hk hH h
  have hB := contactOne_eq hk
  obtain ⟨d1, d2⟩ := h'
  have hs := si_pos hk; have hc := co_pos hk; have hD := D_pos
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have s2' : 1000000 * si k ≤ H.getD 2 0 + 2 := by rw [si_eq]; exact (hH 2 (by omega)).2
  have s4 : (H.getD 4 0 : ℝ) ≤ 1000000 * sin (ang k) := by rw [sin_ang_eq]; exact (hH 4 (by omega)).1
  have s4' : 1000000 * sin (ang k) ≤ H.getD 4 0 + 2 := by rw [sin_ang_eq]; exact (hH 4 (by omega)).2
  have c1' : dn k H (k - 1) ≤ co k * D := by rw [co_eq hk]; exact dn_ok hH hk (by omega)
  have w1 := (contact_weights hk).1
  have hδ : rad k ^ 2 * sin (ang k) * (1 - cos (ang k)) = contactOne k - 2 * rad k * co k := by unfold contactOne; ring
  have hδ0 : 0 ≤ contactOne k - 2 * rad k * co k := by linarith [(contact_weights hk).2.2.1]
  have hδ' : (contactOne k - 2 * rad k * co k) * D ≤ δ := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * 10 ^ 18 * D)
    refine le_trans ?_ (show (Au : ℝ) ^ 2 * ((H.getD 2 0 : ℕ) + 2) ^ 2 * ((H.getD 4 0 : ℕ) + 2) ≤ 2 * 10 ^ 18 * D * δ by exact_mod_cast d1)
    calc _ = (2 * rad k * D) ^ 2 * (1000000 * si k) ^ 2 * (1000000 * sin (ang k)) := by rw [hB]; ring
      _ ≤ _ := by gcongr
  refine ⟨hk, A2, ?_, ?_, ?_, fun r hr => ?_⟩
  · rw [show (mkL k H Al C X δ).k = k from rfl, show (mkL k H Al C X δ).C = C from rfl, hδ]
    split_ifs at d2 ⊢ with h4
    · have : (C : ℝ) ≤ Bl := by exact_mod_cast d2.1
      rw [show 2 * rad k * co k + (contactOne k - 2 * rad k * co k) = contactOne k by ring]; linarith
    · have h1 : ((C : ℝ) + δ) * D ≤ Al * dn k H (k - 1) := by exact_mod_cast d2.1
      have h2 : ((C : ℝ) + δ) * D ≤ 2 * rad k * co k * D * D := h1.trans (by
        calc _ ≤ (2 * rad k * D) * (co k * D) := mul_le_mul A2 c1' (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring)
      have h3 := le_of_mul_le_mul_right h2 hD
      rw [sub_mul]; linarith
  · rw [show (mkL k H Al C X δ).k = k from rfl, show (mkL k H Al C X δ).X = X from rfl, hδ]
    split_ifs at d2 ⊢ with h4
    · have h1 : (X : ℝ) + 2 * δ ≤ 10 * H.getD 4 0 := by exact_mod_cast d2.2
      have h2 : sin (ang k) * D = 10 * (1000000 * sin (ang k)) := by push_cast; ring
      rw [sub_mul, h2]; linarith
    · have h1 : (10 : ℝ) ^ 12 * X + 2 * ((H.getD 2 0 : ℕ) + 2) * ((H.getD 4 0 : ℕ) + 2) * Au ≤ 10 ^ 13 * H.getD 4 0 := by exact_mod_cast d2.2
      have h2 : (2 : ℝ) * (1000000 * si k) * (1000000 * sin (ang k)) * (2 * rad k * D) ≤ 2 * ((H.getD 2 0 : ℕ) + 2) * ((H.getD 4 0 : ℕ) + 2) * Au := by
        gcongr
      have h3 : 2 * si k / cos (ang k) = 2 * si k * (2 * rad k) := by unfold rad; have := (cos_ang_pos hk).ne'; field_simp
      rw [h3, add_mul]
      have h5 : 0 ≤ 2 * (contactOne k - 2 * rad k * co k) * D := by positivity
      refine le_trans ?_ (le_add_of_nonneg_right h5)
      push_cast at h2 ⊢
      linarith
  · change rad k ^ 2 * sin (ang k) * (1 - cos (ang k)) * D ≤ δ
    rw [hδ]; exact hδ'
  · have hr' : r < 2 * k := hr
    have : (mkL k H Al C X δ).s.getD r 0 = sO k H r := by
      simp [mkL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr']
    rw [this]; exact sO_ok hk hH hr'

/-- One pair `(k, q + 2)`: exact values if `e > 0`, bound `X`, the digits of a word and its base. -/
abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def words (c : Lst) (rs : List Row) : Bool := rs.all fun r =>
  forceList force (letters r.1 r.2.2.2.1 2 []) fun h => lowWord c (r.1 + 1) h r.2.2.2.2.1 r.2.2.2.2.2 r.2.2.1

/-- All `n` of the list `rs` for one `k`. -/
theorem loses_rows (g : Given) (hP : Target.path_value) {k : ℕ} {H : List ℕ} (hk : 5 ≤ k) (ho : Odd k)
    (hH : waveCheck (2 * k) (k + 1) H = true) {Au Bu Al Bl C X δ : ℕ} (h : ContactOk k H Au Bu Al Bl) (h' : LowOk k H Au Al Bl C X δ)
    {c : Cst} {cl : Lst} (hc : mk k H Au Bu Bl = c) (hcl : mkL k H Al C X δ = cl) {M cap : ℕ} {ls : List ℕ} (hM : cap < M) {rs : List Row}
    (he : rs.all (fun r => r.2.1 = 0 ∨ r.1 + 1 ≤ M) = true)
    (h1 : items c M cap ls (rs.map fun r => (r.1, r.2.1, r.2.2.1)) = true) (h2 : words cl rs = true) :
    ∀ r ∈ rs, Loses k (r.1 + 1) := fun r hr => by
  have hH' := half_ok hk hH
  have ok : c.Ok (2 * rad k) (contactOne k) := hc ▸ contact_mk hk ho hH' h
  have okl : cl.Ok := hcl ▸ mkL_ok hk ho hH' h h'
  have ek : c.k = k := hc ▸ rfl
  have ekl : cl.k = k := hcl ▸ rfl
  have hf : ∀ (x : ℕ) (f : ℕ → Bool), force x f = f x := fun x f => force_eq x f
  rw [items, forceList_eq (forceList_eq (forceList_eq hf)), List.all_eq_true] at h1
  have t1 := h1 _ (List.mem_map_of_mem hr)
  have t2 := List.all_eq_true.1 h2 r hr
  rw [forceList_eq hf] at t2
  have t3 := List.all_eq_true.1 he r hr
  simp only [decide_eq_true_eq] at t3
  have := lowWord_ok hP okl (ekl ▸ ho) (by omega) t2
  rw [ekl] at this
  have := loses_item (c := c) g (by rw [ek]; exact ok) hM (fun h0 => t3.resolve_left h0) (item_ok t1) (by rw [ek]; exact this)
  rwa [ek] at this

end Check
end OddHulls.C
