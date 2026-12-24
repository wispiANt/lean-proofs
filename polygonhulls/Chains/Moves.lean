module

public import Chains.Insert
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Proofs of `Target.protrusion` and `Target.ends`, and the letter inequality used for the levers. -/

@[expose] public section

noncomputable section
namespace Chains
open List Real

/-! ### Angles -/

/-- All numerical facts about `t = π/k`, `k ≥ 5`, in terms of `s = sin (t/2)` and `c = cos (t/2)`. -/
theorem ang_facts {k : ℕ} (hk : 5 ≤ k) : 0 < ang k ∧ ang k ≤ π/5 ∧
    0 < sin (ang k / 2) ∧ sin (ang k / 2) < 1/3 ∧ 0 < cos (ang k / 2) ∧
    cos (ang k) = 1 - 2 * sin (ang k / 2)^2 ∧ sin (ang k) = 2 * sin (ang k / 2) * cos (ang k / 2) ∧
    0 < rad k ∧ 2 * rad k * cos (ang k) = 1 := by
  have h5 : (5:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 < ang k := by unfold ang; positivity
  have h1 : ang k ≤ π/5 := by unfold ang; gcongr
  have hpi := pi_lt_d2
  have hp := pi_gt_three
  have hs : sin (ang k / 2) < 1/3 := (sin_lt (by linarith)).trans (by linarith)
  have hs0 : 0 < sin (ang k / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : cos (ang k) = 1 - 2 * sin (ang k / 2)^2 := by
    rw [show cos (ang k) = cos (2 * (ang k / 2)) by ring_nf, cos_two_mul, cos_sq']; ring
  have hcp : 0 < cos (ang k) := by rw [hc]; nlinarith
  refine ⟨h0, h1, hs0, hs, cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, hc, ?_, ?_, ?_⟩
  · rw [show sin (ang k) = sin (2 * (ang k / 2)) by ring_nf, sin_two_mul]
  · unfold rad; positivity
  · unfold rad; field_simp

theorem rad_lt {k : ℕ} (hk : 5 ≤ k) : 7/9 < cos (ang k) ∧ rad k < 9/14 ∧
    rad k * sin (ang k / 2) < 1/2 ∧ rad k < 1/2 + sin (ang k / 2) := by
  obtain ⟨_, _, hs0, hs1, _, hc, _, hr, hr1⟩ := ang_facts hk
  have h7 : 7/9 < cos (ang k) := by rw [hc]; nlinarith
  have h9 : rad k < 9/14 := by nlinarith
  have hs : rad k * sin (ang k / 2) < 1/2 := by nlinarith
  rw [hc] at hr1
  exact ⟨h7, h9, hs, by nlinarith [mul_pos hs0 (sub_pos.mpr hs)]⟩

theorem k_ang {k : ℕ} (hk : 5 ≤ k) : k * ang k = π := by
  have : (k:ℝ) ≠ 0 := by positivity
  unfold ang; field_simp

/-- Every direction is within `t` of a multiple of `t` with prescribed parity. -/
theorem near_letter {t : ℝ} (ht : 0 < t) (p : ℤ) (φ : ℝ) : ∃ x : ℤ, (x - p) % 2 = 0 ∧ |x * t - φ| ≤ t := by
  refine ⟨p + 2 * round ((φ / t - p) / 2), by omega, ?_⟩
  have h := abs_le.mp (abs_sub_round ((φ / t - p) / 2))
  have e : ((p + 2 * round ((φ / t - p) / 2) : ℤ) : ℝ) * t - φ =
      -2 * t * ((φ / t - p) / 2 - round ((φ / t - p) / 2)) := by
    push_cast; field_simp; ring
  rw [e, abs_le]
  constructor <;> nlinarith

theorem cos_near {k : ℕ} (hk : 5 ≤ k) {x : ℝ} (h : |x| ≤ ang k) : cos (ang k) ≤ cos x := by
  obtain ⟨h0, h1, _⟩ := ang_facts hk
  rw [← cos_abs x]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [pi_pos]) h

theorem polar {F : Point} (h : F ≠ 0) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ φ : ℝ, -π < φ ∧ φ ≤ π ∧ F = ρ • unit φ := by
  have hz : (⟨F.1, F.2⟩ : ℂ) ≠ 0 := by
    intro h0
    exact h (Prod.ext (congrArg Complex.re h0) (congrArg Complex.im h0))
  refine ⟨_, norm_pos_iff.mpr hz, Complex.arg ⟨F.1, F.2⟩, Complex.neg_pi_lt_arg _,
    Complex.arg_le_pi _, ?_⟩
  ext
  · simp [unit]
  · simp [unit]

/-! ### Changing letters -/

theorem centre_succ (k : ℕ) (h : ℕ → ℤ) (v : ℕ) :
    centre k h (v+1) = centre k h v + unit (h v * ang k) := Finset.sum_range_succ _ _

theorem centre_update (k : ℕ) (h : ℕ → ℤ) (i : ℕ) (x : ℤ) (v : ℕ) :
    centre k (Function.update h i x) v = centre k h v +
      (if i < v then (1:ℝ) else 0) • (unit (x * ang k) - unit (h i * ang k)) := by
  induction v with
  | zero => simp [centre]
  | succ v ih =>
    rw [centre_succ, centre_succ, ih]
    rcases lt_trichotomy i v with h' | rfl | h'
    · simp [h', Nat.lt_succ_of_lt h', Function.update_of_ne h'.ne']; abel
    · simp
    · simp [h'.not_gt, show ¬ i < v+1 by omega, Function.update_of_ne h'.ne]

theorem word_update {m : ℕ} {h : ℕ → ℤ} (hw : Word m h) (i : ℕ) {x : ℤ} (hx : (x - i) % 2 = 0) :
    Word m (Function.update h i x) := by
  intro j hj
  by_cases e : j = i
  · subst e; simpa using hx
  · simpa [Function.update_of_ne e] using hw j hj

section Best
variable {k m : ℕ} {h : ℕ → ℤ} {L : List Label}

/-- A maximizer stays one if the word changes and the polygon is only translated. -/
theorem Best.translate (B : Best k m h L) {h' : ℕ → ℤ} (hw : Word m h') (w : Point)
    (hp : ∀ a ∈ L, pos k h' a = pos k h a + w) : Best k m h' L := by
  refine ⟨⟨hw, B.mem.corner, B.mem.mono, B.mem.three, ?_⟩, ?_⟩
  · intro a b c hs
    have := hs.subset
    rw [hp a (this (by simp)), hp b (this (by simp)), hp c (this (by simp))]
    simpa [turn] using B.mem.convex a b c hs
  · intro h'' L'' hP
    have : value k h' L = value k h L := by
      unfold value
      rw [← area2_translate w (L.map (pos k h)), map_map]
      exact congrArg _ (map_congr_left hp)
    rw [this]; exact B.max _ _ hP

/-- A vertex of a cell that fits between `L1` and `L2` is not beyond the edge at that place. -/
theorem Best.no_beyond (B : Best k m h L) {L1 L2 R : List Label} (hL : L = L1 ++ L2) {z : Label}
    (hz : z.1 ≤ m ∧ Corner z) (h1 : ∀ a ∈ L1, a.1 ≤ z.1) (h2 : ∀ a ∈ L2, z.1 ≤ a.1) {u v : Label}
    (hN : L2 ++ L1 = v :: R ++ [u]) : 0 ≤ turn (pos k h u) (pos k h v) (pos k h z) := by
  subst hL
  refine no_protrusion (pos k h) L1 L2 R u v z hN B.mem.convex fun K hK h3 hc => ?_
  refine B.max h K ⟨B.mem.word, fun c hc => ?_, Pairwise.sublist hK ?_, h3, hc⟩
  · have := hK.subset hc
    simp only [mem_append, mem_cons] at this
    rcases this with h | rfl | h
    · exact B.mem.corner c (by simp [h])
    · exact hz
    · exact B.mem.corner c (by simp [h])
  · obtain ⟨m1, m2, m3⟩ := pairwise_append.mp B.mem.mono
    refine pairwise_append.mpr ⟨m1, pairwise_cons.mpr ⟨h2, m2⟩, ?_⟩
    intro a ha b hb
    rcases mem_cons.mp hb with rfl | hb
    · exact h1 a ha
    · exact m3 a ha b hb

theorem Best.base_split (B : Best k m h L) {p q : Label} (hb : Base L p q) :
    ∃ R, R ≠ [] ∧ L = p :: R ++ [q] := by
  have h3 := B.mem.three
  obtain ⟨h1, h2⟩ := hb
  match L, h1 with
  | a :: L, h1 =>
    obtain rfl : a = p := by simpa using h1
    rcases eq_nil_or_concat L with rfl | ⟨R, b, rfl⟩
    · simp at h3
    · refine ⟨R, ?_, ?_⟩
      · rintro rfl; simp at h3
      · simp only [concat_eq_append] at h2 ⊢
        rw [← cons_append, getLast?_concat] at h2
        simp [Option.some.inj h2]

theorem Best.head_le (B : Best k m h L) {p q : Label} (hb : Base L p q) :
    ∀ a ∈ L, p.1 ≤ a.1 ∧ a.1 ≤ q.1 := by
  obtain ⟨R, _, rfl⟩ := B.base_split hb
  have hm := B.mem.mono
  intro a ha
  simp only [cons_append, pairwise_cons, pairwise_append, mem_append, mem_cons, not_mem_nil,
    or_false] at hm ha
  constructor
  · rcases ha with rfl | h
    · exact le_rfl
    · exact hm.1 a h
  · rcases ha with rfl | h | rfl
    · exact hm.1 _ (by simp)
    · exact hm.2.2.2 a h _ rfl
    · exact le_rfl

/-- Adapted from our even proof, EvenHulls/CutsFan.lean. -/
theorem support {s : Set Point} {a b x : Point} (h : ∀ z ∈ s, 0 ≤ turn a b z)
    (hx : x ∈ convexHull ℝ s) : 0 ≤ turn a b x := by
  refine convexHull_min (t := {z | 0 ≤ turn a b z}) (fun z hz => h z hz) ?_ hx
  intro u hu v hv p q hp hq he
  have : turn a b (p • u + q • v) = p * turn a b u + q * turn a b v := by
    obtain rfl : q = 1 - p := by linarith
    simp only [turn, det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  change 0 ≤ turn a b _
  rw [this]
  exact add_nonneg (mul_nonneg hp hu) (mul_nonneg hq hv)

theorem Best.edge (B : Best k m h L) {u v z : Label} (he : Edge L u v) (hz : Corner z)
    (h1 : u.1 ≤ z.1) (h2 : z.1 ≤ v.1) : 0 ≤ turn (pos k h u) (pos k h v) (pos k h z) := by
  obtain ⟨A, C, rfl⟩ := he
  have hv := (B.mem.corner v (by simp)).1
  have hm := B.mem.mono
  simp only [append_assoc, cons_append, nil_append, pairwise_append, pairwise_cons, mem_cons] at hm
  refine B.no_beyond (L1 := A ++ [u]) (L2 := v :: C) (R := C ++ A) (by simp) ⟨h2.trans hv, hz⟩ ?_ ?_ (by simp)
  · intro a ha
    rcases mem_append.mp ha with ha | ha
    · exact (hm.2.2 a ha u (by simp)).trans h1
    · rw [mem_singleton.mp ha]; exact h1
  · intro a ha
    rcases mem_cons.mp ha with rfl | ha
    · exact h2
    · exact h2.trans (hm.2.1.2.1 a ha)

theorem Best.base (B : Best k m h L) {p q z : Label} (hb : Base L p q) (hz : z.1 ≤ m ∧ Corner z)
    (h1 : z.1 ≤ p.1 ∨ q.1 ≤ z.1) : 0 ≤ turn (pos k h q) (pos k h p) (pos k h z) := by
  obtain ⟨R, _, hR⟩ := B.base_split hb
  have hh := B.head_le hb
  rcases h1 with h1 | h1
  · exact B.no_beyond (L1 := []) (L2 := L) (R := R) (by simp) hz (by simp)
      (fun a ha => h1.trans (hh a ha).1) (by simpa using hR)
  · exact B.no_beyond (L1 := L) (L2 := []) (R := R) (by simp) hz
      (fun a ha => (hh a ha).2.trans h1) (by simp) (by simpa using hR)

/-- Proof of `Target.protrusion`. -/
theorem protrusion : Target.protrusion := by
  intro k m h L _ B
  refine ⟨fun u v he w h1 h2 x hx => support ?_ hx, fun p q hb w hw x hx => support ?_ hx⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact B.edge he hj h1 h2
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨R, _, rfl⟩ := B.base_split hb
    have hq := (B.mem.corner q (by simp)).1
    rcases hw with rfl | rfl
    · exact B.base hb ⟨Nat.zero_le _, hj⟩ (Or.inl (Nat.zero_le _))
    · exact B.base hb ⟨le_rfl, hj⟩ (Or.inr hq)

/-- The base as a vector: its outer normal is `unit φ`. -/
theorem Best.base_polar (B : Best k m h L) {p q : Label} (hb : Base L p q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ φ : ℝ, ∀ z, turn (pos k h q) (pos k h p) z =
      -ρ * (cos φ * (z - pos k h p).1 + sin φ * (z - pos k h p).2) := by
  obtain ⟨R, hR, hL⟩ := B.base_split hb
  obtain ⟨r, R', rfl⟩ := exists_cons_of_ne_nil hR
  have hc := B.mem.convex p r q (by rw [hL]; simp)
  have hd : (((pos k h p - pos k h q).2, -(pos k h p - pos k h q).1) : Point) ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_sub, Prod.snd_sub] at h1 h2
    simp only [turn, det, Prod.fst_sub, Prod.snd_sub] at hc
    rw [show (pos k h q).1 - (pos k h p).1 = 0 by linarith,
      show (pos k h q).2 - (pos k h p).2 = 0 by linarith] at hc
    simp at hc
  obtain ⟨ρ, hρ, φ, _, _, hF⟩ := polar hd
  refine ⟨ρ, hρ, φ, fun z => ?_⟩
  have h1 := congrArg Prod.fst hF
  have h2 := congrArg Prod.snd hF
  simp only [unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub] at h1 h2
  simp only [turn, det, Prod.fst_sub, Prod.snd_sub]
  linear_combination ((pos k h p).1 - z.1) * h1 + ((pos k h p).2 - z.2) * h2

/-- Proof of `Target.ends`. -/
theorem ends : Target.ends := by
  intro k m h L hk ho B p q hb
  obtain ⟨h0, _, hs0, hs1, _, hc, _, hr, hr1⟩ := ang_facts hk
  have num : rad k < (1 + rad k) * cos (ang k) := by
    have := rad_lt hk
    nlinarith
  have hh := B.head_le hb
  obtain ⟨R, _, hR⟩ := B.base_split hb
  have hqm := (B.mem.corner q (by rw [hR]; simp)).1
  constructor
  · by_contra hp
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have hpm := (B.mem.corner p (by rw [hR]; simp)).1
    obtain ⟨ρ, hρ, φ, hφ⟩ := B.base_polar hb
    obtain ⟨x, hx, hxφ⟩ := near_letter h0 i (φ + π)
    have hx' := cos_near hk hxφ
    set w := unit (x * ang k) - unit (h i * ang k) with hw
    have hpos : ∀ a ∈ L, pos k (Function.update h i x) a = pos k h a + w := by
      intro a ha
      have : i < a.1 := by have := (hh a ha).1; omega
      simp only [pos, centre_update, this, ite_true, one_smul, hw]; abel
    have B' := B.translate (word_update B.mem.word i hx) w hpos
    have hz := B'.base (z := (i, x + k)) hb ⟨by simp only; omega, by
      obtain ⟨n, rfl⟩ := ho; simp only [Corner]; push_cast; omega⟩ (Or.inl (by simp only; omega))
    have hzp : pos k (Function.update h i x) (i, x + k) = pos k h p + w -
        ((1 + rad k) • unit (x * ang k) + rad k • unit (p.2 * ang k)) := by
      have e : ((x + k : ℤ) : ℝ) * ang k = x * ang k + π := by push_cast; rw [add_mul, k_ang hk]
      simp only [pos, hi, centre_update, centre_succ, e, hw]
      ext <;> simp [unit, cos_add_pi, sin_add_pi] <;> ring
    rw [hpos p (by rw [hR]; simp), hpos q (by rw [hR]; simp), hzp] at hz
    have e2 := hφ (pos k h p - ((1 + rad k) • unit (x * ang k) + rad k • unit (p.2 * ang k)))
    have e3 : turn (pos k h q + w) (pos k h p + w) (pos k h p + w -
        ((1 + rad k) • unit (x * ang k) + rad k • unit (p.2 * ang k))) = turn (pos k h q) (pos k h p)
        (pos k h p - ((1 + rad k) • unit (x * ang k) + rad k • unit (p.2 * ang k))) := by
      simp [turn, det]; ring
    rw [e3, e2] at hz
    simp only [unit, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hz
    have c1 : cos (x * ang k - (φ + π)) = -(cos φ * cos (x * ang k) + sin φ * sin (x * ang k)) := by
      rw [← sub_sub, cos_sub_pi, cos_sub]; ring
    have c2 := cos_le_one (p.2 * ang k - φ)
    rw [cos_sub] at c2
    rw [c1] at hx'
    nlinarith [mul_pos hρ (show 0 < (1 + rad k) * cos (ang k) - rad k by linarith),
      mul_nonneg hρ.le (mul_nonneg (by linarith : 0 ≤ 1 + rad k) (sub_nonneg.mpr hx')),
      mul_nonneg hρ.le (mul_nonneg hr.le (sub_nonneg.mpr c2))]
  · by_contra hq
    have hq' : q.1 < m := by omega
    obtain ⟨ρ, hρ, φ, hφ⟩ := B.base_polar hb
    obtain ⟨x, hx, hxφ⟩ := near_letter h0 q.1 φ
    have hx' := cos_near hk hxφ
    have hpos : ∀ a ∈ L, pos k (Function.update h q.1 x) a = pos k h a + 0 := by
      intro a ha
      simp [pos, centre_update, (hh a ha).2.not_gt]
    have B' := B.translate (word_update B.mem.word q.1 hx) 0 hpos
    have hz := B'.base (z := (q.1 + 1, x)) hb ⟨by simp only; omega, by
      simp only [Corner]; push_cast; omega⟩ (Or.inr (by simp only; omega))
    have hzp : pos k (Function.update h q.1 x) (q.1 + 1, x) =
        pos k h q + ((1 + rad k) • unit (x * ang k) - rad k • unit (q.2 * ang k)) := by
      simp only [pos, centre_update, centre_succ]
      ext <;> simp [unit] <;> ring
    have e4 : turn (pos k h q) (pos k h p) (pos k h q + ((1 + rad k) • unit (x * ang k) -
        rad k • unit (q.2 * ang k))) = turn (pos k h q) (pos k h p) (pos k h p + ((1 + rad k) •
        unit (x * ang k) - rad k • unit (q.2 * ang k))) := by
      simp [turn, det]; ring
    rw [hpos p (by rw [hR]; simp), hpos q (by rw [hR]; simp), hzp, add_zero, add_zero, e4, hφ] at hz
    simp only [unit, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hz
    have c2 := cos_le_one (q.2 * ang k - φ)
    rw [cos_sub] at c2 hx'
    nlinarith [mul_pos hρ (show 0 < (1 + rad k) * cos (ang k) - rad k by linarith),
      mul_nonneg hρ.le (mul_nonneg (by linarith : 0 ≤ 1 + rad k) (sub_nonneg.mpr hx')),
      mul_nonneg hρ.le (mul_nonneg hr.le (sub_nonneg.mpr c2))]

/-- Replacing one letter by another of the same parity does not increase the first-order area. -/
theorem Best.letter (B : Best k m h L) {i : ℕ} {X Y : List Label} (hL : L = X ++ Y)
    (hX : X ≠ []) (hY : Y ≠ []) (h1 : ∀ a ∈ X, a.1 ≤ i) (h2 : ∀ a ∈ Y, i < a.1)
    {x : ℤ} (hx : (x - i) % 2 = 0) :
    det (unit (x * ang k) - unit (h i * ang k)) (pos k h (X.head hX) + pos k h (Y.getLast hY) -
      pos k h (X.getLast hX) - pos k h (Y.head hY)) ≤ 0 := by
  subst hL
  set w := unit (x * ang k) - unit (h i * ang k) with hw
  have hpos : ∀ a, pos k (Function.update h i x) a =
      pos k h a + (if i < a.1 then (1:ℝ) else 0) • w := by
    intro a; simp only [pos, centre_update]; abel
  have key := deform (p := pos k h) (f := fun a => if i < a.1 then (1:ℝ) else 0) (w := w)
    (area2_nonneg (L := (X ++ Y).map (pos k h)) fun a b c hs => by
      obtain ⟨l, hl, he⟩ := sublist_map_iff.mp hs
      obtain ⟨a', b', c', rfl⟩ := length_eq_three.mp (by simpa using congrArg length he.symm)
      simp only [map_cons, map_nil, cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact (B.mem.convex _ _ _ hl).le)
    (X ++ Y) (fun a b c hs => ⟨(B.mem.convex a b c hs).le, fun h0 =>
      absurd h0 (B.mem.convex a b c hs).ne'⟩)
    (fun K hK h3 hc => by
      simp only [← hpos] at hc ⊢
      exact B.max _ K ⟨word_update B.mem.word i hx, fun c hc => B.mem.corner c (hK.subset hc),
        B.mem.mono.sublist hK, h3, hc⟩)
  have e1 : (X ++ Y).map (fun a => pos k h a + (if i < a.1 then (1:ℝ) else 0) • w) =
      X.map (pos k h) ++ (Y.map (pos k h)).map (· + w) := by
    rw [map_append, map_map]
    congr 1
    · exact map_congr_left fun a ha => by simp [(h1 a ha).not_gt]
    · exact map_congr_left fun a ha => by simp [h2 a ha]
  rw [e1, area2_shift w (by simpa using hX) (by simpa using hY), ← map_append] at key
  simp only [head_map, getLast_map] at key
  linarith

end Best
end Chains
