module

public import OddHulls.B.Separate

/-! A sorted word of width at most `k + 1` with jumps at most `(k-1)/2` has no overlapping cells.
 -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Set
open Chains (ang rad ang_facts)
open EvenHulls (det dot)

variable {k m : ℕ} {h : ℕ → ℤ}

/-- `(1 + s) cos t ≥ 1`. -/
theorem one_add_sin (hk : 5 ≤ k) : 1 ≤ (1 + sin (ang k / 2)) * cos (ang k) := by
  obtain ⟨_, _, hs, hs1, _, e1, _⟩ := ang_facts hk
  rw [e1]
  have : 0 < 1 - 2 * sin (ang k / 2) - 2 * sin (ang k / 2) ^ 2 := by nlinarith
  nlinarith

/-- Case 2: `cot (π/4 - t/4) ≥ sec t`. -/
theorem quarter (hk : 5 ≤ k) : sin (π / 4 - ang k / 4) ≤ cos (π / 4 - ang k / 4) * cos (ang k) := by
  obtain ⟨h0, h5, hs, hs1, hc, e1, _⟩ := ang_facts hk
  have hpi := pi_pos
  have hz : 0 < sin (π / 4 - ang k / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : (1 + sin (ang k / 2)) * sin (π / 4 - ang k / 4) = cos (ang k / 2) * cos (π / 4 - ang k / 4) := by
    have : cos (π / 4 - ang k / 4) = sin (ang k / 2 + (π / 4 - ang k / 4)) := by
      rw [← cos_pi_div_two_sub]; congr 1; ring
    have h2 : sin (π / 4 - ang k / 4) = cos (ang k / 2 + (π / 4 - ang k / 4)) := by
      rw [← sin_pi_div_two_sub]; congr 1; ring
    rw [sin_add] at this
    rw [cos_add] at h2
    have := sin_sq_add_cos_sq (ang k / 2)
    generalize sin (π / 4 - ang k / 4) = S at *
    generalize cos (π / 4 - ang k / 4) = C at *
    linear_combination h2
  have h1 := one_add_sin hk
  refine le_of_mul_le_mul_left ?_ hc
  have := mul_le_mul_of_nonneg_right h1 hz.le
  have := mul_le_mul_of_nonneg_right (cos_le_one (ang k / 2)) hz.le
  nlinarith

/-- Case 3. -/
theorem quarter' (hk : 5 ≤ k) : sin (π / 4 - 3 * ang k / 4) ≤ cos (ang k) * sin (3 * π / 4 - ang k / 4) := by
  obtain ⟨h0, h5, _⟩ := ang_facts hk
  have hpi := pi_pos
  rw [show 3 * π / 4 - ang k / 4 = π - (π / 4 + ang k / 4) by ring, sin_pi_sub,
    show π / 4 - 3 * ang k / 4 = (π / 4 + ang k / 4) - ang k by ring, sin_sub]
  have := mul_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (x := π / 4 + ang k / 4) (by linarith) (by linarith))
    (sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith))
  linarith

/-- The letters `i, …, n` between two cells, with a least one `h u` and a greatest one `h v`. -/
structure Piece (k : ℕ) (h : ℕ → ℤ) (i n u v : ℕ) : Prop where
  lt : i < n
  hu : i ≤ u ∧ u ≤ n
  hv : i ≤ v ∧ v ≤ n
  low : ∀ l, i ≤ l → l ≤ n → h u ≤ h l
  high : ∀ l, i ≤ l → l ≤ n → h l ≤ h v
  width : h v ≤ h u + k + 1
  step : ∀ l, i ≤ l → l < n → (h (l + 1) - h l) % 2 = 1 ∧ -1 ≤ h (l + 1) - h l ∧ 2 * (h (l + 1) - h l) + 1 ≤ k
  sorted : ∀ a b, i ≤ a → a < b → b ≤ n → h a ≤ h b + 1

/-- Distance of the two centres in the direction halfway between least and greatest letter. -/
def across (k : ℕ) (h : ℕ → ℤ) (i n u v : ℕ) : ℝ :=
  ∑ l ∈ Finset.Ico i (n + 1), cos ((h l - ((h u : ℝ) + h v) / 2) * ang k)

variable {i n u v : ℕ}

theorem Piece.real (P : Piece k h i n u v) (l : ℕ) (h1 : i ≤ l) (h2 : l ≤ n) : (h u : ℝ) ≤ h l ∧ (h l : ℝ) ≤ h v :=
  ⟨by exact_mod_cast P.low l h1 h2, by exact_mod_cast P.high l h1 h2⟩

theorem Piece.widthR (P : Piece k h i n u v) : (h v : ℝ) ≤ h u + k + 1 := by exact_mod_cast P.width

/-- Letters at least `e` away from the extreme ones. -/
theorem Piece.ends (P : Piece k h i n u v) (hk : 5 ≤ k) (l : ℕ) (h1 : i ≤ l) (h2 : l ≤ n) (e : ℝ) (he : 0 ≤ e)
    (a1 : (h u : ℝ) + e ≤ h l) (a2 : (h l : ℝ) + e ≤ h v) :
    cos ((((h v : ℝ) - h u) / 2 - e) * ang k) ≤ cos ((h l - ((h u : ℝ) + h v) / 2) * ang k) := by
  have h0 := (ang_facts hk).1
  have hWR := P.widthR
  have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← cos_abs ((h l - ((h u : ℝ) + h v) / 2) * ang k), abs_mul, abs_of_pos h0]
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [← Chains.k_ang hk]; gcongr; linarith
  · gcongr
    rw [abs_le]; constructor <;> linarith

theorem Piece.small (P : Piece k h i n u v) (hk : 5 ≤ k) (c1 : 2 * (h v - h u) + 1 ≤ k) :
    2 * rad k ≤ across k h i n u v := by
  have h0 := (ang_facts hk).1
  have hkt := Chains.k_ang hk
  have hpi := pi_pos
  have c1R : 2 * ((h v : ℝ) - h u) + 1 ≤ k := by exact_mod_cast c1
  have t1 : ∀ l ∈ Finset.Ico i (n + 1), √2 / 2 ≤ cos ((h l - ((h u : ℝ) + h v) / 2) * ang k) := fun l hl => by
    obtain ⟨l1, l2⟩ := Finset.mem_Ico.mp hl
    obtain ⟨a1, a2⟩ := P.real l l1 (by omega)
    refine le_trans ?_ (P.ends hk l l1 (by omega) 0 le_rfl (by linarith) (by linarith))
    rw [← cos_pi_div_four]
    refine cos_le_cos_of_nonneg_of_le_pi ?_ (by linarith) ?_
    · have := P.real v P.hv.1 P.hv.2
      exact mul_nonneg (by linarith) h0.le
    · rw [← hkt]; nlinarith
  have t2 := Finset.card_nsmul_le_sum _ _ _ t1
  rw [Nat.card_Ico, nsmul_eq_mul] at t2
  have t3 : (2 : ℝ) ≤ ((n + 1 - i : ℕ) : ℝ) := by exact_mod_cast (by have := P.lt; omega : 2 ≤ n + 1 - i)
  have t4 : (1.4 : ℝ) < √2 := by rw [lt_sqrt] <;> norm_num
  have := (Chains.rad_lt hk).2.1
  rw [across]
  nlinarith

/-- The projection bound for jumps of at most `(k - c)/2`. -/
theorem Piece.proj (P : Piece k h i n u v) (hk : 5 ≤ k) (c : ℤ) (h1 : 1 ≤ c) (h2 : c < k)
    (hJ : ∀ l, i ≤ l → l < n → 2 * |h (l + 1) - h l| + c ≤ k) : let z := ((k : ℝ) - c) * ang k / 4
    2 * cos z * sin (((h v : ℝ) - h u) * ang k / 2) ≤ sin z * (2 * across k h i n u v -
      cos ((h i - ((h u : ℝ) + h v) / 2) * ang k) - cos ((h n - ((h u : ℝ) + h v) / 2) * ang k)) := by
  have h0 := (ang_facts hk).1
  have hkt := Chains.k_ang hk
  have hWR := P.widthR
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast h1
  have c2 : (0 : ℝ) < (k : ℝ) - c := by have : (c : ℝ) < k := by exact_mod_cast h2
                                        linarith
  refine projected h0 (by positivity) (by rw [← hkt]; nlinarith) (fun l => (h l : ℝ)) rfl
    (by rw [← hkt]; gcongr; linarith) P.real (fun l h1 h2 => ⟨?_, ?_⟩) ⟨P.hu.1, P.hu.2, rfl⟩ ⟨P.hv.1, P.hv.2, rfl⟩
  · have : 2 * |(h (l + 1) : ℝ) - h l| + c ≤ k := by exact_mod_cast hJ l h1 h2
    nlinarith
  · have : h (l + 1) - h l ≠ 0 := by have := (P.step l h1 h2).1; omega
    exact_mod_cast Int.one_le_abs this

theorem Piece.steps (P : Piece k h i n u v) (hk : 5 ≤ k) (l : ℕ) (h1 : i ≤ l) (h2 : l < n) :
    2 * |h (l + 1) - h l| + 1 ≤ k ∧ (k % 4 = 1 → 2 * |h (l + 1) - h l| + 3 ≤ k) := by
  have := P.step l h1 h2
  rcases abs_cases (h (l + 1) - h l) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega

theorem Piece.zero (P : Piece k h i n u v) (hk : 5 ≤ k) (l : ℕ) (h1 : i ≤ l) (h2 : l ≤ n) :
    cos (((h v : ℝ) - h u) * ang k / 2) ≤ cos ((h l - ((h u : ℝ) + h v) / 2) * ang k) := by
  have := P.ends hk l h1 h2 0 le_rfl (by linarith [(P.real l h1 h2).1]) (by linarith [(P.real l h1 h2).2])
  rwa [sub_zero, show ((h v : ℝ) - h u) / 2 * ang k = ((h v : ℝ) - h u) * ang k / 2 by ring] at this

/-- Conclusion from a lower bound for `sin (y + z)`. -/
theorem Piece.finish (P : Piece k h i n u v) (hk : 5 ≤ k) (c : ℤ) (h1 : 1 ≤ c) (h2 : c < k)
    (hJ : ∀ l, i ≤ l → l < n → 2 * |h (l + 1) - h l| + c ≤ k)
    (hb : sin (((k : ℝ) - c) * ang k / 4) ≤ cos (ang k) * sin (((h v : ℝ) - h u) * ang k / 2 + ((k : ℝ) - c) * ang k / 4)) :
    2 * rad k ≤ across k h i n u v := by
  obtain ⟨h0, h5, hs, hs1, _, e1, _, hr, hr1⟩ := ang_facts hk
  have hct : 0 < cos (ang k) := by rw [e1]; nlinarith
  have hkt := Chains.k_ang hk
  have p1 := P.proj hk c h1 h2 hJ
  have fi := P.zero hk i le_rfl P.lt.le
  have fn := P.zero hk n P.lt.le le_rfl
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast h1
  have c2 : (0 : ℝ) < (k : ℝ) - c := by have : (c : ℝ) < k := by exact_mod_cast h2
                                        linarith
  have hz : 0 < ((k : ℝ) - c) * ang k / 4 := by positivity
  have hz' : ((k : ℝ) - c) * ang k / 4 < π := by rw [← hkt]; nlinarith
  have hsz := sin_pos_of_pos_of_lt_pi hz hz'
  dsimp only at p1
  generalize ((k : ℝ) - c) * ang k / 4 = z at *
  rw [sin_add] at hb
  have p2 := mul_le_mul_of_nonneg_left (add_le_add fi fn) hsz.le
  have p3 : sin (((h v : ℝ) - h u) * ang k / 2) * cos z + cos (((h v : ℝ) - h u) * ang k / 2) * sin z ≤
      sin z * across k h i n u v := by linarith
  refine le_of_mul_le_mul_left ?_ (mul_pos hsz hct)
  have := mul_le_mul_of_nonneg_left p3 hct.le
  calc sin z * cos (ang k) * (2 * rad k) = sin z := by linear_combination sin z * hr1
    _ ≤ _ := by linarith

theorem Piece.middle (P : Piece k h i n u v) (hk : 5 ≤ k) (c1 : k < 2 * (h v - h u) + 1) (c2 : h v - h u ≤ k) :
    2 * rad k ≤ across k h i n u v := by
  obtain ⟨h0, h5, hs, hs1, _, e1, _⟩ := ang_facts hk
  have hct : 0 < cos (ang k) := by rw [e1]; nlinarith
  have hkt := Chains.k_ang hk
  have c2R : (h v : ℝ) - h u ≤ k := by exact_mod_cast c2
  have c1R : (k : ℝ) ≤ 2 * ((h v : ℝ) - h u) := by exact_mod_cast (by omega : (k : ℤ) ≤ 2 * (h v - h u))
  refine P.finish hk 1 le_rfl (by omega) (fun l h1 h2 => (P.steps hk l h1 h2).1) ?_
  rw [show ((k : ℝ) - (1 : ℤ)) * ang k / 4 = π / 4 - ang k / 4 by rw [← hkt]; push_cast; ring]
  refine (quarter hk).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hct.le
  have b1 : π / 4 ≤ ((h v : ℝ) - h u) * ang k / 2 := by rw [← hkt]; nlinarith
  have b2 : ((h v : ℝ) - h u) * ang k / 2 ≤ π / 2 := by rw [← hkt]; nlinarith
  generalize ((h v : ℝ) - h u) * ang k / 2 = y at *
  rw [show y + (π / 4 - ang k / 4) = (y + (π / 4 - ang k / 4) - π / 2) + π / 2 by ring, sin_add_pi_div_two, ← cos_abs (y + _ - _)]
  refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem Piece.full_one (P : Piece k h i n u v) (hk : 5 ≤ k) (c2 : h v - h u = k + 1) (c3 : k % 4 = 1) :
    2 * rad k ≤ across k h i n u v := by
  have hkt := Chains.k_ang hk
  have c2R : (h v : ℝ) - h u = k + 1 := by exact_mod_cast c2
  refine P.finish hk 3 (by norm_num) (by omega) (fun l h1 h2 => (P.steps hk l h1 h2).2 c3) ?_
  have e1 : ((k : ℝ) - (3 : ℤ)) * ang k / 4 = π / 4 - 3 * ang k / 4 := by rw [← hkt]; push_cast; ring
  have e2 : ((h v : ℝ) - h u) * ang k / 2 = π / 2 + ang k / 2 := by rw [c2R, ← hkt]; ring
  rw [e1, e2, show π / 2 + ang k / 2 + (π / 4 - 3 * ang k / 4) = 3 * π / 4 - ang k / 4 by ring]
  exact quarter' hk

/-- Full width and `k ≡ 3` mod 4. The distance can be exactly 1. -/
theorem Piece.full_three (P : Piece k h i n u v) (hk : 5 ≤ k) (c2 : h v - h u = k + 1) :
    2 * rad k ≤ across k h i n u v ∨ 1 ≤ across k h i n u v ∧ h i = h u ∧ h n = h v := by
  obtain ⟨h0, h5, hs, hs1, _, e1, _, hr, hr1⟩ := ang_facts hk
  have hct : 0 < cos (ang k) := by rw [e1]; nlinarith
  have hkt := Chains.k_ang hk
  have hpi := pi_pos
  have c2R : (h v : ℝ) - h u = k + 1 := by exact_mod_cast c2
  have p1 := P.proj hk 1 le_rfl (by omega) fun l h1 h2 => (P.steps hk l h1 h2).1
  have fi := P.zero hk i le_rfl P.lt.le
  have fn := P.zero hk n P.lt.le le_rfl
  have hy2 : ((h v : ℝ) - h u) * ang k / 2 = π / 2 + ang k / 2 := by rw [c2R, ← hkt]; ring
  have hs2 : cos ((((h v : ℝ) - h u) / 2 - 1) * ang k) = sin (ang k / 2) := by
    rw [c2R, ← cos_pi_div_two_sub, ← hkt]; congr 1; ring
  have hcy : cos (π / 2 + ang k / 2) = -sin (ang k / 2) := by rw [add_comm, cos_add_pi_div_two]
  dsimp only at p1
  rw [show ((k : ℝ) - (1 : ℤ)) * ang k / 4 = π / 4 - ang k / 4 by rw [← hkt]; push_cast; ring, hy2] at p1
  rw [hy2, hcy] at fi fn
  have hsz : 0 < sin (π / 4 - ang k / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p2 : cos (π / 4 - ang k / 4) * sin (π / 2 + ang k / 2) = sin (π / 4 - ang k / 4) * (1 + sin (ang k / 2)) := by
    have : sin (π / 2 + ang k / 2 + (π / 4 - ang k / 4)) = sin (π / 4 - ang k / 4) := by
      rw [← sin_pi_sub]; congr 1; ring
    rw [sin_add, hcy] at this; linarith
  rw [mul_assoc, p2, mul_left_comm] at p1
  have p3 := le_of_mul_le_mul_left p1 hsz
  have big : 1 + sin (ang k / 2) ≤ across k h i n u v → 2 * rad k ≤ across k h i n u v := fun hF => by
    refine le_trans ?_ hF
    refine le_of_mul_le_mul_right ?_ hct
    have := one_add_sin hk; linarith
  have ni : h i ≠ h v := fun e => by
    rcases P.hu.1.eq_or_lt with q | q
    · rw [← q] at c2; omega
    · have := P.sorted i u le_rfl q P.hu.2; omega
  have nn : h n ≠ h u := fun e => by
    rcases P.hv.2.eq_or_lt with q | q
    · rw [q] at c2; omega
    · have := P.sorted v n P.hv.1 q le_rfl; omega
  have inner : ∀ l, i ≤ l → l ≤ n → h l ≠ h u → h l ≠ h v →
      sin (ang k / 2) ≤ cos ((h l - ((h u : ℝ) + h v) / 2) * ang k) := fun l h1 h2 h3 h4 => by
    have a1 : (h u : ℝ) + 1 ≤ h l := by exact_mod_cast (by have := P.low l h1 h2; omega : h u + 1 ≤ h l)
    have a2 : (h l : ℝ) + 1 ≤ h v := by exact_mod_cast (by have := P.high l h1 h2; omega : h l + 1 ≤ h v)
    rw [← hs2]; exact P.ends hk l h1 h2 1 zero_le_one a1 a2
  by_cases hi : h i = h u
  · by_cases hnv : h n = h v
    · exact Or.inr ⟨by linarith, hi, hnv⟩
    · exact Or.inl (big (by have := inner n P.lt.le le_rfl nn hnv; linarith))
  · exact Or.inl (big (by have := inner i le_rfl P.lt.le hi ni; linarith))

theorem clear_of (hk : 5 ≤ k) (ho : Odd k) (hw : ∀ i < m, (h i - i) % 2 = 0) (hs : ∀ i j, i < j → j < m → h i ≤ h j + 1)
    (hj : ∀ i, i + 1 < m → 2 * (h (i + 1) - h i) + 1 ≤ k) (hd : ∀ i j, i < m → j < m → h i ≤ h j + k + 1) :
    Clear k m h := by
  have hkt := Chains.k_ang hk
  obtain ⟨p, hp⟩ := ho
  intro i j hij hjm
  rw [wordCell_eq_tile (by omega), wordCell_eq_tile (by omega)]
  rcases (show j = i + 1 ∨ i + 2 ≤ j by omega) with rfl | hj2
  · -- neighbours
    have w := hw i (by omega)
    refine apart (x := h i * ang k) (support_side hk w) (C' := 1 / 2) ?_ ?_
    · have : (h i : ℝ) * ang k + π = (h i + k : ℤ) * ang k := by push_cast; rw [← hkt]; ring
      rw [this]; exact support_side hk (by push_cast; omega)
    · rw [centre_dot h _ (Nat.le_succ i)]; simp; norm_num
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨u, hu, hu'⟩ := Finset.exists_min_image (Finset.Icc i n) h ⟨i, by simp; omega⟩
  obtain ⟨v, hv, hv'⟩ := Finset.exists_max_image (Finset.Icc i n) h ⟨i, by simp; omega⟩
  rw [Finset.mem_Icc] at hu hv
  have P : Piece k h i n u v := ⟨by omega, hu, hv, fun l h1 h2 => hu' l (Finset.mem_Icc.mpr ⟨h1, h2⟩),
    fun l h1 h2 => hv' l (Finset.mem_Icc.mpr ⟨h1, h2⟩), hd v u (by omega) (by omega), fun l h1 h2 => by
      have := hw l (by omega); have := hw (l + 1) (by omega); have := hs l (l + 1) (by omega) (by omega)
      have := hj l (by omega); push_cast at *; omega, fun a b _ h2 _ => hs a b h2 (by omega)⟩
  have hdist : dot (unit (((h u : ℝ) + h v) / 2 * ang k)) (centre k h (n + 1) - centre k h i) = across k h i n u v := by
    rw [centre_dot h _ (by omega)]
    exact Finset.sum_congr rfl fun l _ => by rw [← sub_mul]
  have far : 2 * rad k ≤ across k h i n u v → Disjoint (interior (tile k (centre k h i) i))
      (interior (tile k (centre k h (n + 1)) ((n + 1 : ℕ) : ℤ))) := fun hf =>
    apart (support_rad hk _ _) (support_rad hk _ _) (by rw [hdist]; linarith)
  by_cases c1 : 2 * (h v - h u) + 1 ≤ k
  · exact far (P.small hk c1)
  have hW := P.width
  rcases (show h v - h u ≤ k ∨ h v - h u = k + 1 by omega) with c2 | c2
  · exact far (P.middle hk (by omega) c2)
  rcases (show k % 4 = 1 ∨ k % 4 = 3 by omega) with c3 | c3
  · exact far (P.full_one hk c2 c3)
  rcases P.full_three hk c2 with h1 | ⟨hF, hi, hn⟩
  · exact far h1
  -- both ends extreme: the direction is a side normal of both cells
  obtain ⟨z, hz⟩ : ∃ z : ℤ, h u + h v = 2 * z := ⟨(h u + h v) / 2, by omega⟩
  have hMz : ((h u : ℝ) + h v) / 2 = z := by
    have : (h u : ℝ) + h v = 2 * z := by exact_mod_cast hz
    rw [this]; ring
  have w1 := hw i (by omega)
  have w2 := hw n (by omega)
  rw [hMz] at hdist
  refine apart (x := z * ang k) (C := 1 / 2) (C' := 1 / 2) (support_side hk (by omega)) ?_ (by rw [hdist]; linarith)
  have : z * ang k + π = (z + k : ℤ) * ang k := by rw [← hkt]; push_cast; ring
  rw [this]; exact support_side hk (by push_cast; omega)

end OddHulls.B
