module

public import OddHulls.A.Degrees

/-! Nodes and masses from one local plan per cell. A plan depends only on the set of tree directions at the cell. Plans
for one and two directions, for the centre, and the segment lemma of path in integer form. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real Set
open Chains (ang rad ang_facts)
open EvenHulls (det dot)
open scoped Classical

/-- Node shift `Y` and masses `M` of a cell with tree directions `O`. -/
structure Plan (k : ℕ) (O : Finset (ZMod (2 * k))) (Y : Point) (M : ZMod (2 * k) → ℝ) : Prop where
  grid : Y = 0 ∨ ∃ b : ℤ, Y = (si k / 2) • unit (b * ang k)
  half : ∀ d : ℤ, (d : ZMod (2 * k)) ∈ O → InPoly k (1 / 2) (M d) ((1 / 2 : ℝ) • unit (d * ang k) - Y) ∧ leafMass k ≤ M d
  leaf : ∀ d : ℤ, O = {(d : ZMod (2 * k))} → Y = (si k / 2) • unit (d * ang k) ∧ M d = leafMass k
  two : O.card = 2 → ∀ x ∈ O, M x = co k / 2

/-- Loss of a leaf against two halves of mass `c/2`. -/
def loss (k : ℕ) : ℝ := si k * (1 - si k) / (2 * co k)

section
variable {k m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} {u v : Fin m → Fin (m + 1)} {h : Fin m → ℤ}

theorem out_mem (T : Tree u v h k P σ) {i : Fin (m + 1)} {e : Fin m} (he : u e = i ∨ v e = i) :
    (dir u h k i e : ZMod (2 * k)) ∈ out u v h k i := by
  rw [out_eq T]; exact Finset.mem_image_of_mem _ (by simpa [inc] using he)

theorem out_parity (hk : 5 ≤ k) (ho : Odd k) (T : Tree u v h k P σ) {i : Fin (m + 1)} :
    ∀ x ∈ out u v h k i, ∃ d : ℤ, (d - σ i) % 2 = 0 ∧ (d : ZMod (2 * k)) = x := by
  intro x hx
  rw [out_eq T] at hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj⟩ := mem_inc.mp he
  exact ⟨_, (dir_step hk ho T hj).1, rfl⟩

/-- Local plans give nodes, and the total mass is a sum over cells. -/
theorem nodes_of_plans (hk : 5 ≤ k) (ho : Odd k) (A : Animal k P σ) (T : Tree u v h k P σ) (Y : Fin (m + 1) → Point)
    (M : Fin (m + 1) → ZMod (2 * k) → ℝ) (H : ∀ i, Plan k (out u v h k i) (Y i) (M i)) :
    Nodes P u v h (fun i => P i + Y i) (fun e i => M i (dir u h k i e)) k ∧
    ∑ e, mass u v (fun e i => M i (dir u h k i e)) e = ∑ i, ∑ x ∈ out u v h k i, M i x := by
  refine ⟨⟨fun i => ?_, fun e i he => ?_, fun i d hd => ?_, fun i hi e he => (H i).two hi _ (out_mem T he)⟩, ?_⟩
  · rcases (H i).grid with h | ⟨b, h⟩
    · exact .inl (by rw [h, add_zero])
    · exact .inr ⟨b, by rw [h]⟩
  · have hj : ∃ j, Joins u v e i j := mem_inc.mp (by simpa [inc] using he)
    obtain ⟨j, hj⟩ := hj
    have hS := (dir_step hk ho T hj).2.2
    have : halfEdge P u v (fun i => P i + Y i) e i = (1 / 2 : ℝ) • unit (dir u h k i e * ang k) - Y i := by
      have : P (u e) + P (v e) = P i + P j := by
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact add_comm _ _
      rw [halfEdge, this, hS]
      ext <;> simp <;> ring
    rw [this]; exact (H i).half _ (out_mem T he)
  · obtain ⟨h1, h2⟩ := (H i).leaf d hd
    refine ⟨by rw [h1], fun e he => ?_⟩
    have := out_mem T he
    rw [hd, Finset.mem_singleton] at this
    change M i _ = _
    rw [this, h2]
  · have e1 : ∀ e, mass u v (fun e i => M i (dir u h k i e)) e =
        ∑ i, if u e = i ∨ v e = i then M i (dir u h k i e) else 0 := by
      intro e
      rw [← Finset.sum_filter, show (Finset.univ.filter fun l => u e = l ∨ v e = l) = {u e, v e} by ext; simp [eq_comm],
        Finset.sum_pair (Step.ne (T.step e))]
      rfl
    rw [Finset.sum_congr rfl fun e _ => e1 e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [out_eq T, Finset.sum_image (dir_inj hk ho A T i), inc, Finset.sum_filter]

/-- Leaves are never adjacent if there are at least three cells. -/
theorem leaf_apart (H : Linked u v) (hm : 2 ≤ m) (e : Fin m) : 2 ≤ (inc u v (u e)).card ∨ 2 ≤ (inc u v (v e)).card := by
  by_contra! h
  have only : ∀ l, (u e = l ∨ v e = l) → (inc u v l).card < 2 → ∀ f ∈ inc u v l, f = e := fun l hl hc f hf =>
    Finset.card_le_one.mp (by omega) f hf e (by simpa [inc] using hl)
  have all : ∀ x, x = u e ∨ x = v e := by
    intro x
    by_contra! hx
    obtain ⟨f, hf, h1⟩ := sep_inc H hx.1
    obtain ⟨g, hg, h2⟩ := sep_inc H hx.2
    obtain rfl := only _ (.inl rfl) h.1 f hf
    obtain rfl := only _ (.inr rfl) h.2 g hg
    have h3 := Joins.sep H (e := g) (.inl ⟨rfl, rfl⟩)
    unfold Sep at *; tauto
  have : (Finset.univ : Finset (Fin (m + 1))).card ≤ ({u e, v e} : Finset _).card :=
    Finset.card_le_card fun x _ => by simpa using all x
  have := Finset.card_le_two (a := u e) (b := v e)
  simp at *; omega

theorem card_sum (hk : 5 ≤ k) (ho : Odd k) (A : Animal k P σ) (T : Tree u v h k P σ) :
    ∑ i, ((out u v h k i).card : ℝ) = 2 * m := by
  exact_mod_cast (degrees k m P σ u v h hk ho A T).2.2

end

/-! ### Constants -/

theorem sc_facts {k : ℕ} (hk : 5 ≤ k) : 0 < si k ∧ si k < 1 / 3 ∧ 0 < co k ∧ si k ^ 2 + co k ^ 2 = 1 ∧
    cos (ang k) = 1 - 2 * si k ^ 2 ∧ leafMass k = co k / 2 - loss k ∧ 0 < loss k ∧ leafMass k ≤ co k / 2 ∧
    co k / 2 ≤ 1 / (2 * co k) := by
  obtain ⟨_, _, h1, h2, h3, h4, _⟩ := ang_facts hk
  have h5 : si k ^ 2 + co k ^ 2 = 1 := sin_sq_add_cos_sq _
  change 0 < si k at h1; change si k < 1 / 3 at h2; change 0 < co k at h3
  have e : leafMass k = co k / 2 - loss k := by unfold leafMass loss; field_simp; linear_combination -h5
  have l : 0 < loss k := by unfold loss; have : 0 < 1 - si k := by linarith
                            positivity
  refine ⟨h1, h2, h3, h5, h4, e, l, by rw [e]; linarith, ?_⟩
  rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith

/-- Containment of a half edge in a multiple of `Π`, in the frame of the shift direction `b`. -/
theorem inpoly_shift {k : ℕ} (b q : ℤ) {w : ℝ}
    (hw : ∀ n : ℤ, cos (((q - n : ℤ) : ℝ) * ang k) - si k * cos (n * ang k) ≤ 2 * co k * w) :
    InPoly k (1 / 2) w ((1 / 2 : ℝ) • unit (((b + q : ℤ) : ℝ) * ang k) - (si k / 2) • unit (b * ang k)) := by
  intro j
  have h := hw (j + 1 - b)
  rw [← cos_neg (((j + 1 - b : ℤ) : ℝ) * ang k)] at h
  have e : ∀ x y z : ℝ, dot ((1 / 2 : ℝ) • unit x - (si k / 2) • unit y) (unit z) =
      1 / 2 * cos (x - z) - si k / 2 * cos (y - z) := fun x y z => by
    simp only [dot, unit, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_sub]; ring
  rw [e, show ((b + q : ℤ) : ℝ) * ang k - ((j : ℝ) + 1 / 2 + 1 / 2) * ang k = ((q - (j + 1 - b) : ℤ) : ℝ) * ang k by
    push_cast; ring, show (b : ℝ) * ang k - ((j : ℝ) + 1 / 2 + 1 / 2) * ang k = -(((j + 1 - b : ℤ) : ℝ) * ang k) by
    push_cast; ring]
  linarith

theorem inpoly_center {k : ℕ} (hk : 5 ≤ k) (d : ℤ) : InPoly k (1 / 2) (1 / (2 * co k)) ((1 / 2 : ℝ) • unit (d * ang k) - 0) := by
  intro j
  have hc := (sc_facts hk).2.2.1
  rw [sub_zero, show co k * (1 / (2 * co k)) = 1 / 2 by field_simp]
  have e : ∀ x z : ℝ, dot ((1 / 2 : ℝ) • unit x) (unit z) = 1 / 2 * cos (x - z) := fun x z => by
    simp only [dot, unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_sub]; ring
  rw [e]; linarith [cos_le_one (d * ang k - ((j : ℝ) + 1 / 2 + 1 / 2) * ang k)]

/-! ### The mass of a half edge -/

/-- Shift the node by `s/2` towards `b`. The half edge in direction `b + q` has mass exactly its projection on its own
normal. -/
theorem half_shift {k : ℕ} (hk : 5 ≤ k) (b q : ℤ) : InPoly k (1 / 2) ((1 - si k * cos (q * ang k)) / (2 * co k))
    ((1 / 2 : ℝ) • unit (((b + q : ℤ) : ℝ) * ang k) - (si k / 2) • unit (b * ang k)) := by
  obtain ⟨s0, s1, c0, hsc, hct, -⟩ := sc_facts hk
  refine inpoly_shift b q fun n => ?_
  rw [mul_div_cancel₀ _ (by positivity)]
  set S := sin (((n - q : ℤ) : ℝ) * ang k / 2) with hS
  have e1 : cos (((q - n : ℤ) : ℝ) * ang k) = 1 - 2 * S ^ 2 := by
    rw [show ((q - n : ℤ) : ℝ) * ang k = -(2 * (((n - q : ℤ) : ℝ) * ang k / 2)) by push_cast; ring, cos_neg, cos_two_mul,
      cos_sq']; ring
  have e2 : cos (q * ang k) - cos (n * ang k) ≤ 2 * |S| := by
    rw [cos_sub_cos, show (q * ang k - n * ang k) / 2 = -(((n - q : ℤ) : ℝ) * ang k / 2) by push_cast; ring, sin_neg]
    have := abs_mul (sin ((q * ang k + n * ang k) / 2)) S
    nlinarith [le_abs_self (sin ((q * ang k + n * ang k) / 2) * S), abs_sin_le_one ((q * ang k + n * ang k) / 2), abs_nonneg S]
  have e3 : S = 0 ∨ si k ≤ |S| := by
    rcases cos_multiple hk (n - q) with ⟨h, -⟩ | h <;>
      rw [← cos_neg, show -(((n - q : ℤ) : ℝ) * ang k) = ((q - n : ℤ) : ℝ) * ang k by push_cast; ring, e1] at h
    · exact .inl (by nlinarith)
    · exact .inr (abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith) (abs_nonneg _)).2
  rw [e1]
  rcases e3 with h | h
  · rw [h, abs_zero] at e2; rw [h]; nlinarith
  · nlinarith [sq_abs S, abs_nonneg S]

/-- A small multiple of `t` has a cosine at least `s`. -/
theorem cos_small {k : ℕ} (hk : 5 ≤ k) {q : ℤ} (h1 : 0 ≤ q) (h2 : 2 * q + 1 ≤ k) : si k ≤ cos (q * ang k) := by
  have h0 := (ang_facts hk).1
  have hka := Chains.k_ang hk
  have r1 : (0 : ℝ) ≤ q := by exact_mod_cast h1
  have r2 : 2 * (q : ℝ) + 1 ≤ k := by exact_mod_cast h2
  have t2 := mul_le_mul_of_nonneg_right r2 h0.le
  rw [show si k = cos (π / 2 - ang k / 2) by rw [cos_pi_div_two_sub]; rfl]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by linarith)

theorem InPoly.mono' {k : ℕ} (hk : 5 ≤ k) {x w w' : ℝ} {z : Point} (h : InPoly k x w z) (hw : w ≤ w') : InPoly k x w' z :=
  fun j => (h j).trans (mul_le_mul_of_nonneg_left hw (sc_facts hk).2.2.1.le)

/-- Two different directions of one parity lie symmetrically about an integer direction `b`. -/
theorem two_dirs {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) {d d' : ℤ} (hp : (d' - d) % 2 = 0)
    (hne : (d : ZMod (2 * k)) ≠ d') : ∃ b q : ℤ, 1 ≤ q ∧ 2 * q + 1 ≤ k ∧
      ((d ≡ b + q [ZMOD 2 * k] ∧ d' ≡ b - q [ZMOD 2 * k]) ∨ (d ≡ b - q [ZMOD 2 * k] ∧ d' ≡ b + q [ZMOD 2 * k])) := by
  obtain ⟨l, hl⟩ := ho
  have hz : (0 : ℤ) < 2 * k := by omega
  have m0 := Int.emod_nonneg (d' - d) hz.ne'
  have m1 := Int.emod_lt_of_pos (d' - d) hz
  have m2 := Int.emod_add_mul_ediv (d' - d) (2 * k)
  set w := (d' - d) / (2 * (k : ℤ))
  set D := (d' - d) % (2 * (k : ℤ))
  have e : 2 * (k : ℤ) * w = 2 * (k * w) := by ring
  have hD : D ≠ 0 := fun h => hne (by
    have := (ZMod.intCast_eq_intCast_iff d d' (2 * k)).mpr
    exact this (by push_cast; exact (Int.modEq_iff_dvd.mpr ⟨w, by omega⟩)))
  by_cases h : D + 1 ≤ k
  · refine ⟨d + D / 2, D / 2, by omega, by omega, .inr ⟨by rw [add_sub_cancel_right], ?_⟩⟩
    exact Int.modEq_iff_dvd.mpr ⟨-w, by rw [show 2 * (k : ℤ) * -w = -(2 * (k * w)) by ring]; omega⟩
  · refine ⟨d' + (k - D / 2), k - D / 2, by omega, by omega, .inl ⟨?_, by rw [add_sub_cancel_right]⟩⟩
    exact Int.modEq_iff_dvd.mpr ⟨w + 1, by rw [show 2 * (k : ℤ) * (w + 1) = 2 * (k * w) + 2 * k by ring]; omega⟩

/-! ### Plans -/

variable {k : ℕ}

theorem cast_eq {a b : ℤ} : (a : ZMod (2 * k)) = b ↔ a ≡ b [ZMOD 2 * k] := by
  have := ZMod.intCast_eq_intCast_iff a b (2 * k)
  push_cast at this; exact this

/-- Mass of the half edge in direction `x` when the node moves towards `b`. -/
def wt (k : ℕ) (b : ℤ) (x : ZMod (2 * k)) : ℝ := (1 - si k * cos (((x.val : ℤ) - b : ℤ) * ang k)) / (2 * co k)

theorem wt_cast (hk : 5 ≤ k) (b q : ℤ) : wt k b ((b + q : ℤ) : ZMod (2 * k)) = (1 - si k * cos (q * ang k)) / (2 * co k) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have h : ((((b + q : ℤ) : ZMod (2 * k)).val : ℤ) - b) ≡ q [ZMOD 2 * k] := by
    have := cast_eq (k := k).mp (show ((((b + q : ℤ) : ZMod (2 * k)).val : ℤ) : ZMod (2 * k)) = ((b + q : ℤ) : ZMod (2 * k)) by simp)
    simpa using this.sub_right b
  unfold wt
  rw [show cos (((((b + q : ℤ) : ZMod (2 * k)).val : ℤ) - b : ℤ) * ang k) = cos (q * ang k) from
    congrArg Prod.fst (unit_period hk h)]

theorem wt_half (hk : 5 ≤ k) (b d : ℤ) :
    InPoly k (1 / 2) (wt k b d) ((1 / 2 : ℝ) • unit (d * ang k) - (si k / 2) • unit (b * ang k)) ∧ leafMass k ≤ wt k b d := by
  obtain ⟨s0, -, c0, -⟩ := sc_facts hk
  have h := wt_cast hk b (d - b)
  have h' := half_shift hk b (d - b)
  rw [add_sub_cancel] at h h'
  rw [h]
  refine ⟨h', div_le_div_of_nonneg_right ?_ (by positivity)⟩
  nlinarith [cos_le_one (((d - b : ℤ) : ℝ) * ang k)]

theorem plan_shift (hk : 5 ≤ k) (b : ℤ) {O : Finset (ZMod (2 * k))} (hO : 3 ≤ O.card) :
    Plan k O ((si k / 2) • unit (b * ang k)) (wt k b) :=
  ⟨.inr ⟨b, rfl⟩, fun d _ => wt_half hk b d, fun d h => by rw [h, Finset.card_singleton] at hO; omega, fun h => by omega⟩

theorem plan_one (hk : 5 ≤ k) (d : ℤ) :
    Plan k {(d : ZMod (2 * k))} ((si k / 2) • unit (d * ang k)) (fun _ => leafMass k) := by
  have e : wt k d (d : ZMod (2 * k)) = leafMass k := by
    have := wt_cast hk d 0
    rw [add_zero] at this
    rw [this]; simp [leafMass]
  refine ⟨.inr ⟨d, rfl⟩, fun d' h => ⟨?_, le_rfl⟩, fun d' h => ⟨?_, rfl⟩, fun h => by simp at h⟩
  · have := (wt_half hk d d').1
    rwa [Finset.mem_singleton.mp h, e] at this
  · rw [Finset.singleton_inj, cast_eq] at h; rw [unit_period hk h]

theorem plan_two (hk : 5 ≤ k) (ho : Odd k) {O : Finset (ZMod (2 * k))} (hO : O.card = 2) {z : ℤ}
    (par : ∀ x ∈ O, ∃ d : ℤ, (d - z) % 2 = 0 ∧ (d : ZMod (2 * k)) = x) :
    ∃ Y, Plan k O Y (fun _ => co k / 2) := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hO
  obtain ⟨d, h1, rfl⟩ := par x (by simp)
  obtain ⟨d', h2, rfl⟩ := par y (by simp)
  obtain ⟨b, q, q1, q2, hb⟩ := two_dirs hk ho (by omega) hxy
  obtain ⟨s0, -, c0, hsc, -, -, -, hl, -⟩ := sc_facts hk
  have hw : (1 - si k * cos (q * ang k)) / (2 * co k) ≤ co k / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [cos_small hk (by omega) q2]
  have p1 := InPoly.mono' hk (half_shift hk b q) hw
  have p2 := InPoly.mono' hk (w' := co k / 2) (half_shift hk b (-q)) (by rw [Int.cast_neg, neg_mul, cos_neg]; exact hw)
  refine ⟨(si k / 2) • unit (b * ang k), .inr ⟨b, rfl⟩, fun a ha => ⟨?_, hl⟩, fun a ha => ?_, fun _ _ _ => rfl⟩
  · have : a ≡ b + q [ZMOD 2 * k] ∨ a ≡ b + -q [ZMOD 2 * k] := by
      simp only [Finset.mem_insert, Finset.mem_singleton, cast_eq] at ha
      rcases hb with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases ha with ha | ha
      exacts [.inl (ha.trans g1), .inr (ha.trans g2), .inr (ha.trans g1), .inl (ha.trans g2)]
    rcases this with h | h
    · rw [unit_period hk h]; exact p1
    · rw [unit_period hk h]; exact p2
  · have := congrArg Finset.card ha
    rw [hO, Finset.card_singleton] at this; omega

theorem plan_center (hk : 5 ≤ k) {O : Finset (ZMod (2 * k))} (hO : 3 ≤ O.card) :
    Plan k O 0 (fun _ => 1 / (2 * co k)) := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2⟩ := sc_facts hk
  refine ⟨.inl rfl, fun d _ => ⟨inpoly_center hk d, h1.trans h2⟩, fun d h => ?_, fun h => by omega⟩
  rw [h, Finset.card_singleton] at hO; omega

/-! ### The total -/

theorem out_pos (hk : 5 ≤ k) (ho : Odd k) {m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} {u v : Fin m → Fin (m + 1)}
    {h : Fin m → ℤ} (A : Animal k P σ) (T : Tree u v h k P σ) (hm : 2 ≤ m) (i : Fin (m + 1)) :
    0 < (out u v h k i).card := by
  rw [card_out hk ho A T]; exact inc_pos T.linked (by omega) i

/-- Every tree has two leaves more than it has surplus directions. -/
theorem total (hk : 5 ≤ k) (ho : Odd k) {m : ℕ} {P : Fin (m + 1) → Point} {σ : Fin (m + 1) → ℤ} {u v : Fin m → Fin (m + 1)}
    {h : Fin m → ℤ} (A : Animal k P σ) (T : Tree u v h k P σ) (S g : Fin (m + 1) → ℝ)
    (H : ∀ i, S i ≤ (out u v h k i).card * (co k / 2) + ((out u v h k i).card - 2) * loss k + g i) :
    ∑ i, S i ≤ co k * m - 2 * loss k + ∑ i, g i := by
  refine (Finset.sum_le_sum fun i _ => H i).trans (le_of_eq ?_)
  have := card_sum hk ho A T
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, this, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem nodes_seven : Target.nodes_seven := by
  intro k m P σ u v h hk7 ho hm A T
  have hk : 5 ≤ k := by omega
  obtain ⟨s0, -, c0, hsc, -, -, l0, hl, hl'⟩ := sc_facts hk
  have hs : si k < 1 / 4 := by
    have h0 := (ang_facts hk).1
    have : (7 : ℝ) ≤ k := by exact_mod_cast hk7
    have := Chains.k_ang hk
    exact (sin_lt (by positivity : 0 < ang k / 2)).trans (by nlinarith [pi_lt_d2])
  have pl : ∀ i, ∃ Y M, Plan k (out u v h k i) Y M ∧ (2 ≤ (out u v h k i).card → ∀ x, co k / 2 ≤ M x) ∧
      ∑ x ∈ out u v h k i, M x ≤ (out u v h k i).card * (co k / 2) + ((out u v h k i).card - 2) * loss k + 0 := by
    intro i
    have hp := out_pos hk ho A T hm i
    have par := out_parity hk ho T (i := i)
    generalize out u v h k i = O at hp par ⊢
    rcases Nat.lt_trichotomy O.card 2 with hc | hc | hc
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show O.card = 1 by omega)
      obtain ⟨d, -, rfl⟩ := par x (by simp)
      refine ⟨_, _, plan_one hk d, fun h => by omega, ?_⟩
      simp only [Finset.sum_singleton, Finset.card_singleton]
      rw [(sc_facts hk).2.2.2.2.2.1]; push_cast; linarith
    · obtain ⟨Y, hY⟩ := plan_two hk ho hc par
      refine ⟨Y, _, hY, fun _ _ => le_rfl, ?_⟩
      rw [Finset.sum_const, hc, nsmul_eq_mul]; push_cast; linarith
    · refine ⟨_, _, plan_center hk hc, fun _ _ => hl', ?_⟩
      rw [Finset.sum_const, nsmul_eq_mul]
      have hd : (3 : ℝ) ≤ O.card := by exact_mod_cast hc
      generalize (O.card : ℝ) = D at hd ⊢
      have : 0 ≤ (D - 2) * (1 - si k) - D * si k := by nlinarith
      have e : D * (co k / 2) + (D - 2) * loss k + 0 - D * (1 / (2 * co k)) =
          si k * ((D - 2) * (1 - si k) - D * si k) / (2 * co k) := by
        unfold loss; field_simp; linear_combination D * hsc
      have : 0 ≤ si k * ((D - 2) * (1 - si k) - D * si k) / (2 * co k) := by positivity
      linarith
  choose Y M hP hM hS using pl
  obtain ⟨N, hN⟩ := nodes_of_plans hk ho A T Y M hP
  refine ⟨_, _, N, fun e => ?_, ?_⟩
  · have h1 := (N.half e (u e) (.inl rfl)).2
    have h2 := (N.half e (v e) (.inr rfl)).2
    unfold mass
    rcases leaf_apart T.linked hm e with h3 | h3 <;> rw [← card_out hk ho A T] at h3
    · linarith [hM _ h3 (dir u h k (u e) e)]
    · linarith [hM _ h3 (dir u h k (v e) e)]
  · rw [hN]
    have := total hk ho A T _ _ hS
    rw [Finset.sum_const_zero] at this
    have e : 2 * loss k = si k * (1 - si k) / co k := by unfold loss; field_simp
    linarith

end OddHulls.A
