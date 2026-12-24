module

public import OddHulls.Interface
public import OddHulls.B.Path
public import Chains.Sanity

/-! Target `path_value`. `path_polygon` also says that the polygon uses the same word. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real List
open Chains (det turn chain area2 ang rad pos Corner Label)

variable {k m : ℕ} {h : ℕ → ℤ} {a b : ℤ}

theorem det_centre (k : ℕ) (h : ℕ → ℤ) (y : ℝ) (n : ℕ) :
    det (Chains.centre k h n) (Chains.unit y) = ∑ i ∈ Finset.range n, sin (y - h i * ang k) := by
  induction n with
  | zero => simp [Chains.centre, det]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Chains.centre_succ, ← det_units]
    simp only [det, Prod.fst_add, Prod.snd_add]; ring

theorem one_eq {ε : ℤ} (h1 : ε = 1 ∧ k % 4 = 1 ∨ ε = -1 ∧ k % 4 = 3) : one k ε =
    if k % 4 = 1 then 2 * rad k * co k + rad k ^ 2 * sin (ang k) * (1 - cos (ang k))
    else 2 * rad k * co k - rad k ^ 2 * sin (ang k) * (1 - cos (ang k)) := by
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> simp [h1, one, co, sin_two_mul] <;> ring

theorem extra_eq (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (h2 : A - E = ε)
    (h3 : ε = 1 ∧ k % 4 = 1 ∨ ε = -1 ∧ k % 4 = 3) : extra k E ε =
    if k % 4 = 1 then sin (ang k) - 2 * (rad k ^ 2 * sin (ang k) * (1 - cos (ang k)))
    else sin (ang k) * (1 - 2 * si k / cos (ang k)) + 2 * (rad k ^ 2 * sin (ang k) * (1 - cos (ang k))) := by
  obtain ⟨h0, h5, hs, _, hc, e1, e2, hr, hr1⟩ := Chains.ang_facts hk
  have hct : cos (ang k) ≠ 0 := by rintro h; rw [h] at hr1; simp at hr1
  obtain ⟨a1, a2, a3, a4⟩ := half_trig hk h1 h2 (by omega)
  have e : ((E : ℝ) + 1) * ang k = E * ang k + ang k := by ring
  rw [extra, one_eq h3, e, sin_add, a2, a4]
  rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
  · simp only [h3, ite_true, co]; push_cast
    linear_combination (2 * rad k * sin (ang k / 2)) * e2 + (2 * rad k * cos (ang k / 2)) * e1
  · simp only [h3, co, si]; norm_num
    have : rad k = 1 / (2 * cos (ang k)) := by field_simp; linarith
    have e3 : 2 * rad k * (cos (ang k / 2) * cos (ang k) - sin (ang k / 2) * sin (ang k) - cos (ang k / 2)) =
        -(sin (ang k) * (2 * sin (ang k / 2) / cos (ang k))) := by
      rw [this]; field_simp; rw [e1, e2]; ring
    linear_combination e3

theorem cell2_eq (hk : 5 ≤ k) : cell2 k = rad k ^ 2 * sin (2 * ang k) * k := by
  have hr1 := (Chains.ang_facts hk).2.2.2.2.2.2.2.2
  have hct : cos (ang k) ≠ 0 := by rintro h; rw [h] at hr1; simp at hr1
  rw [cell2, tan_eq_sin_div_cos, sin_two_mul]
  field_simp
  linear_combination (-(2 * rad k * cos (ang k)) - 1) * sin (ang k) * hr1

theorem rest_zero {E ε : ℤ} : rest k m h E ε 0 = ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j,
    sin ((h j - h i) * ang k) + m * one k ε +
    ((Finset.range (m - 1)).filter fun i => h (i + 1) = h i - 1).card * extra k E ε := by
  rw [rest, Finset.sum_add_distrib, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico]
  have h1 : ∀ j, det (Chains.centre k h j) (Chains.centre k h (j + 1)) = ∑ i ∈ Finset.range j, sin ((h j - h i) * ang k) := by
    intro j
    rw [Chains.centre_succ]
    have : det (Chains.centre k h j) (Chains.centre k h j + Chains.unit (h j * ang k)) = det (Chains.centre k h j) (Chains.unit (h j * ang k)) := by
      simp only [det, Prod.fst_add, Prod.snd_add]; ring
    rw [this, det_centre]
    exact Finset.sum_congr rfl fun i _ => by ring_nf
  simp only [h1, desc, Finset.sum_boole, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem pathValue_eq (hk : 5 ≤ k) {A E ε : ℤ} (h1 : A + E = k) (h2 : A - E = ε)
    (h3 : ε = 1 ∧ k % 4 = 1 ∨ ε = -1 ∧ k % 4 = 3) (a b : ℤ) : pathValue k m h a b = rest k m h E ε 0 +
      rad k * det (Chains.centre k h m) (Chains.unit (a * ang k)) +
      rad k * det (Chains.centre k h m) (Chains.unit (b * ang k)) +
      rad k ^ 2 * sin (2 * ang k) * ((b - a + 2 * k) / 2) + rad k ^ 2 * sin ((a - b) * ang k) := by
  rw [rest_zero, one_eq h3, extra_eq hk h1 h2 h3, det_centre, det_centre, pathValue, cell2_eq hk]
  simp only [sub_mul, Finset.sum_add_distrib]
  ring

/-- A sorted word with a legal base has a path polygon of at least the value `V`, for the same word. -/
theorem path_polygon (hk : 5 ≤ k) (ho : Odd k) (hm : 1 ≤ m) (hw : ∀ i < m, (h i - i) % 2 = 0)
    (hs : ∀ i j, i < j → j < m → h i ≤ h j + 1) (ha : (a - h 0) % 2 = 1) (hb : (b - h (m - 1)) % 2 = 0)
    (hab : |a - b| ≤ 2) (hl : ∀ i < m, a ≤ h i + k + 1 ∧ h i - 1 ≤ b) :
    ∃ L, Chains.Polygon k m h L ∧ pathValue k m h a b ≤ Chains.value k h L := by
  obtain ⟨A, E, ε, h1, hA, hE, hE2, hA3, h2, h3⟩ := halves hk ho
  obtain ⟨h0, h5, hsi, _, hc, e1, e2, hr, hr1⟩ := Chains.ang_facts hk
  have w0 := hw 0 hm
  have wm := hw (m - 1) (by omega)
  have hb1 : (b - m) % 2 = 1 := by push_cast [Nat.cast_sub hm] at wm; omega
  have a1 := abs_le.mp hab
  have l0 := (hl 0 hm).1
  have hk2 : (k : ℤ) % 2 = 1 := by omega
  have hlt : a - 2 * k < leave m h b A E 0 := by
    simp only [leave, ite_eq_left (show 0 < m by omega)]
    split_ifs with c
    · have := (hl 1 c.1).1; simp only [zero_add] at c; omega
    · omega
  obtain ⟨D, ⟨l, t1, t2, t3, t4, t5⟩, hD⟩ := path_from hk h1 hA hE hE2 h2 (by omega) hw hs hb1 (fun i hi => (hl i hi).2)
    m 0 (by omega) (a - 2 * k) (by omega) hlt.le (by omega)
  obtain rfl : D = _ := by
    rcases hD with h | h
    · exact h.2
    · omega
  have : Inhabited Label := ⟨(0, 0)⟩
  -- signed area
  have area : area2 (((0, a - 2 * k) :: l).map (pos k h)) = pathValue k m h a b := by
    obtain ⟨N, z, hz⟩ : ∃ N z, ((0, a - 2 * k) : Label) :: l = N ++ [z] := by
      rcases eq_nil_or_concat (((0, a - 2 * k) : Label) :: l) with h | ⟨l, d, h⟩
      · simp at h
      · exact ⟨l, d, by simpa using h⟩
    have hz1 : z = (m, b) := by rw [hz, getLast?_concat] at t2; exact Option.some.inj t2
    have q1 : area2 (((0, a - 2 * k) :: l).map (pos k h)) = chain (((0, a - 2 * k) :: l).map (pos k h)) +
        det (pos k h (m, b)) (pos k h (0, a - 2 * k)) := by
      have : area2 (((0, a - 2 * k) :: l).map (pos k h)) =
          chain (((0, a - 2 * k) :: l).map (pos k h) ++ [pos k h (0, a - 2 * k)]) := rfl
      rw [this, hz, hz1, map_append, append_assoc]
      have := Chains.chain_append (N.map (pos k h)) (pos k h (m, b)) [pos k h (0, a - 2 * k)]
      simpa [chain] using this
    have q2 : Chains.unit (((a - 2 * k : ℤ) : ℝ) * ang k) = Chains.unit (a * ang k) := by
      have : ((a - 2 * k : ℤ) : ℝ) * ang k = a * ang k - 2 * π := by push_cast; rw [← Chains.k_ang hk]; ring
      simp only [Chains.unit, this, cos_sub_two_pi, sin_sub_two_pi]
    have q3 : Chains.centre k h 0 = 0 := by simp [Chains.centre]
    have q4 : det (pos k h (m, b)) (pos k h (0, a - 2 * k)) = rad k * det (Chains.centre k h m) (Chains.unit (a * ang k)) +
        rad k ^ 2 * sin ((a - b) * ang k) := by
      simp only [pos, q2, q3, sub_mul, ← det_units]
      simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
        Prod.snd_zero]
      ring
    rw [q1, t5, q4, q3, pathValue_eq hk h1 h2 h3]
    simp only [det, Prod.fst_zero, Prod.snd_zero]
    push_cast
    ring
  rcases Arc.convex _ rfl t1 (by
      have : ((b - 1 + k / 2 : ℝ)) ≤ ((a - 2 * k : ℤ) + 1 + k / 2) + 2 * k := by
        have : (b : ℝ) ≤ a + 2 := by exact_mod_cast (by omega : b ≤ a + 2)
        push_cast; linarith
      calc ((b - 1 + k / 2 : ℝ)) * ang k ≤ (((a - 2 * k : ℤ) + 1 + k / 2) + 2 * k) * ang k := by gcongr
        _ = _ := by rw [← Chains.k_ang hk]; ring) with hle | ⟨K, hK, hK3, hK4, hK5⟩
  · -- a triangle inside one cell
    have T := Chains.triangle_mem k m hk
    have e : ∀ j : ℤ, pos k h (0, j) = pos k (fun i => i) (0, j) := fun j => by simp [pos, Chains.centre]
    refine ⟨[(0, 1), (0, 3), (0, 5)], ⟨hw, T.corner, T.mono, T.three, fun x y z hs => ?_⟩, ?_⟩
    · have := T.convex x y z hs
      have := hs.eq_of_length rfl
      simp only [cons.injEq, and_true] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      simp only [e]; assumption
    · rw [← area]
      refine hle.trans ?_
      have : Chains.value k h [(0, 1), (0, 3), (0, 5)] = Chains.value k (fun i => i) [(0, 1), (0, 3), (0, 5)] := by
        simp only [Chains.value, map_cons, map_nil, e]
      rw [this]
      refine Chains.area2_nonneg fun x y z hs => ?_
      obtain ⟨l, hl, he⟩ := sublist_map_iff.mp hs
      obtain ⟨x', y', z', rfl⟩ := length_eq_three.mp (by simpa using congrArg List.length he.symm)
      simp only [map_cons, map_nil, cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact (T.convex _ _ _ hl).le
  · refine ⟨K, ⟨hw, fun c hc => (t3 c (hK.subset hc)).2, t4.sublist hK, hK3, hK5⟩, ?_⟩
    rw [← area]; exact hK4

theorem path_value : Target.path_value := by
  intro k m h a b hk ho hm hw hs ha hb hab hl
  obtain ⟨L, hL, hv⟩ := path_polygon hk ho hm hw hs ha hb hab hl
  exact ⟨h, L, hL, hv⟩

end OddHulls.B
