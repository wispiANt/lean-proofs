module

public import Chains.Levers
public import Mathlib.Data.List.GetD

/-! An open polygon whose edge directions increase, each by less than `π` and by at most `2π`
in total, contains a strictly convex polygon with at least the same signed area. Arbitrary points of the plane. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real List
open Chains (Point det turn unit chain area2 nth)

section Points
variable {P : ℕ → Point} {θ ρ : ℕ → ℝ} {n : ℕ}

/-- Closed polygon with edge directions `θ 0 < … < θ n < θ 0 + 2π`: every corner is left of every edge. -/
theorem left_of_edge (hρ : ∀ i ≤ n, 0 < ρ i) (he : ∀ i < n, P (i + 1) - P i = ρ i • unit (θ i))
    (hc : P 0 - P n = ρ n • unit (θ n)) (hm : ∀ i < n, θ i < θ (i + 1) ∧ θ (i + 1) < θ i + π)
    (h1 : θ n < θ 0 + 2 * π) {i j : ℕ} (hi : i < n) (hj : j ≤ n) (hij : j ≠ i)
    (hij' : j ≠ i + 1) : 0 < det (unit (θ i)) (P j - P i) := by
  have hpi := pi_pos
  have mono : ∀ a b, a ≤ b → b ≤ n → θ a ≤ θ b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ b _ ih => intro hb; exact (ih (by omega)).trans (hm b (by omega)).1.le
  set H : ℕ → ℝ := fun j => det (unit (θ i)) (P j) with hH
  have step : ∀ l < n, H (l + 1) = H l + ρ l * sin (θ l - θ i) := by
    intro l hl
    have e1 := congrArg Prod.fst (he l hl)
    have e2 := congrArg Prod.snd (he l hl)
    simp only [unit, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    simp only [hH, det, unit, sin_sub]
    linear_combination cos (θ i) * e2 - sin (θ i) * e1
  have last : H 0 = H n + ρ n * sin (θ n - θ i) := by
    have e1 := congrArg Prod.fst hc
    have e2 := congrArg Prod.snd hc
    simp only [unit, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    simp only [hH, det, unit, sin_sub]
    linear_combination cos (θ i) * e2 - sin (θ i) * e1
  have up : ∀ a b, a ≤ b → b ≤ n → (∀ l, a ≤ l → l < b → 0 ≤ sin (θ l - θ i)) → H a ≤ H b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _ _; exact le_rfl
    | succ b hb ih =>
      intro hbn h
      rw [step b (by omega)]
      have := ih (by omega) fun l h3 h4 => h l h3 (by omega)
      have := mul_nonneg (hρ b (by omega)).le (h b hb (by omega))
      linarith
  have down : ∀ a b, a ≤ b → b ≤ n → (∀ l, a ≤ l → l < b → sin (θ l - θ i) ≤ 0) → H b ≤ H a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _ _; exact le_rfl
    | succ b hb ih =>
      intro hbn h
      rw [step b (by omega)]
      have := ih (by omega) fun l h3 h4 => h l h3 (by omega)
      have := mul_nonneg (hρ b (by omega)).le (neg_nonneg.mpr (h b hb (by omega)))
      linarith
  have goal : H i < H j → 0 < det (unit (θ i)) (P j - P i) := by
    intro h
    have : det (unit (θ i)) (P j - P i) = H j - H i := by
      simp only [hH, det, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  apply goal
  have hii : H (i + 1) = H i := by rw [step i hi]; simp
  have hin := hm i hi
  have hneg : ∀ x : ℝ, -(2 * π) ≤ x → x ≤ -π → 0 ≤ sin x := fun x h3 h4 => by
    rw [← sin_add_two_pi]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · -- `j < i`
    by_cases hA : θ i - π ≤ θ j
    · have h3 : H (i - 1 + 1) = H (i - 1) + ρ (i - 1) * sin (θ (i - 1) - θ i) := step (i - 1) (by omega)
      have h4 := hm (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h3 h4
      have h5 : sin (θ (i - 1) - θ i) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      have h6 := mul_pos (hρ (i - 1) (by omega)) (neg_pos.mpr h5)
      have h7 := down j (i - 1) (by omega) (by omega) fun l h7 h8 =>
        sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [mono l i (by omega) (by omega)])
          (by linarith [mono j l h7 (by omega)])
      linarith
    · push Not at hA
      have h3 := up 0 j (by omega) hj fun l _ h4 => by
        have := mono 0 l (by omega) (by omega)
        have := mono i n hi.le le_rfl
        exact hneg _ (by linarith) (by linarith [mono l j h4.le hj])
      have h4 : 0 < sin (θ n - θ i) := sin_pos_of_pos_of_lt_pi (by linarith [mono (i + 1) n hi le_rfl])
        (by linarith [mono 0 j (by omega) hj])
      have h5 := mul_pos (hρ n le_rfl) h4
      have h6 := up i n hi.le le_rfl fun l h6 h7 => sin_nonneg_of_nonneg_of_le_pi
        (by linarith [mono i l h6 h7.le]) (by linarith [mono l n h7.le le_rfl, mono 0 j (by omega) hj])
      linarith
  · -- `i + 1 < j`
    have h3 := step (i + 1) (by omega)
    have h4 := hm (i + 1 - 1) (by omega)
    rw [Nat.add_sub_cancel] at h4
    by_cases hA : θ (j - 1) ≤ θ i + π
    · have h5 : 0 < sin (θ (i + 1) - θ i) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have h6 := mul_pos (hρ (i + 1) (by omega)) h5
      have h7 := up (i + 1 + 1) j (by omega) hj fun l h7 h8 => sin_nonneg_of_nonneg_of_le_pi
        (by linarith [mono i l (by omega) (by omega)]) (by linarith [mono l (j - 1) (by omega) (by omega)])
      linarith
    · push Not at hA
      have hs : ∀ x : ℝ, π ≤ x → x ≤ 2 * π → sin x ≤ 0 := fun x h7 h8 => by
        rw [← sin_sub_two_pi]; exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      have h5 := down j n hj le_rfl fun l h5 h6 => hs _ (by linarith [mono (j - 1) l (by omega) h6.le])
        (by linarith [mono l n h6.le le_rfl, mono 0 i (by omega) hi.le])
      have h6 := mono (j - 1) n (by omega) le_rfl
      have h7 : sin (θ n - θ i) < 0 := by
        rw [← sin_sub_two_pi]
        exact sin_neg_of_neg_of_neg_pi_lt (by linarith [mono 0 i (by omega) hi.le]) (by linarith)
      have h8 := mul_pos (hρ n le_rfl) (neg_pos.mpr h7)
      have h9 := down 0 i (by omega) hi.le fun l _ h9 => sin_nonpos_of_nonpos_of_neg_pi_le
        (by linarith [mono l i h9.le hi.le]) (by linarith [mono 0 l (by omega) (by omega)])
      linarith

theorem convex_of_edges (hρ : ∀ i ≤ n, 0 < ρ i) (he : ∀ i < n, P (i + 1) - P i = ρ i • unit (θ i))
    (hc : P 0 - P n = ρ n • unit (θ n)) (hm : ∀ i < n, θ i < θ (i + 1) ∧ θ (i + 1) < θ i + π)
    (h1 : θ n < θ 0 + 2 * π) {i j l : ℕ} (hij : i < j) (hjl : j < l) (hl : l ≤ n) :
    0 < turn (P i) (P j) (P l) := by
  have S : ∀ i j, i < n → j ≤ n → j ≠ i → j ≠ i + 1 → 0 < det (unit (θ i)) (P j - P i) :=
    fun i j a b c d => left_of_edge hρ he hc hm h1 a b c d
  have edge : ∀ j, i < j → j < n → 0 < turn (P i) (P j) (P (j + 1)) := by
    intro j h3 h4
    have h5 := mul_pos (hρ j h4.le) (S j i h4 (by omega) (by omega) (by omega))
    have e1 := congrArg Prod.fst (he j h4)
    have e2 := congrArg Prod.snd (he j h4)
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    have : turn (P i) (P j) (P (j + 1)) = ρ j * det (unit (θ j)) (P i - P j) := by
      simp only [turn, det, Prod.fst_sub, Prod.snd_sub]
      linear_combination ((P i).2 - (P j).2) * e1 - ((P i).1 - (P j).1) * e2
    linarith
  induction l, hjl using Nat.le_induction with
  | base => exact edge j hij (by omega)
  | succ l hl' ih =>
    have h3 := ih (by omega)
    have h4 := edge l (by omega) (by omega)
    have h5 := S i l (by omega) (by omega) (by omega) (by omega)
    have h6 := S i (l + 1) (by omega) (by omega) (by omega) (by omega)
    have h7 : 0 ≤ det (unit (θ i)) (P j - P i) := by
      rcases eq_or_ne j (i + 1) with rfl | h
      · rw [he i (by omega)]; simp [det]; ring_nf; exact le_rfl
      · exact (S i j (by omega) (by omega) (by omega) h).le
    have hp := Chains.plucker (unit (θ i)) (P j - P i) (P l - P i) (P (l + 1) - P i)
    simp only [turn] at h3 h4 ⊢
    nlinarith [mul_pos h3 h6, mul_nonneg h7 h4.le]

end Points

variable {α : Type*} {p : α → Point}

/-- Edge directions of the open polygon `L`, strictly increasing from `x` to `y` in steps less than `π`. -/
inductive Arc (p : α → Point) : List α → ℝ → ℝ → Prop
  | two {a b : α} {x ρ : ℝ} : 0 < ρ → p b - p a = ρ • unit x → Arc p [a, b] x x
  | cons {a b : α} {l : List α} {x x' y ρ : ℝ} : 0 < ρ → p b - p a = ρ • unit x → x < x' → x' < x + π →
      Arc p (b :: l) x' y → Arc p (a :: b :: l) x y

/-- One more edge in front. If it has the direction of the next one, both are joined. -/
theorem Arc.step {a b : α} {l : List α} {x x' y ρ : ℝ} (hρ : 0 < ρ) (e : p b - p a = ρ • unit x) (h1 : x ≤ x')
    (h2 : x' < x + π) (h : Arc p (b :: l) x' y) : ∃ l', l' <+ b :: l ∧ l'.getLast? = (b :: l).getLast? ∧
      Arc p (a :: l') x y ∧ chain ((a :: l').map p) = chain ((a :: b :: l).map p) := by
  rcases h1.eq_or_lt with rfl | hlt
  · have join : ∀ {c : α} {ρ' : ℝ}, p c - p b = ρ' • unit x → p c - p a = (ρ + ρ') • unit x ∧
        det (p a) (p c) = det (p a) (p b) + det (p b) (p c) := by
      intro c ρ' e'
      have e3 : p c - p a = (ρ + ρ') • unit x := by rw [add_smul, ← e, ← e']; abel
      refine ⟨e3, ?_⟩
      have q1 := congrArg Prod.fst e
      have q2 := congrArg Prod.snd e
      have q3 := congrArg Prod.fst e'
      have q4 := congrArg Prod.snd e'
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at q1 q2 q3 q4
      simp only [det]
      linear_combination ((p c).1 - (p b).1) * q2 - ((p c).2 - (p b).2) * q1 - ρ * (unit x).1 * q4 +
        ρ * (unit x).2 * q3
    cases h with
    | two hρ' e' =>
      rename_i c ρ'
      obtain ⟨e3, e4⟩ := join e'
      exact ⟨[c], by simp, by simp, .two (add_pos hρ hρ') e3, by simp [chain, e4]⟩
    | cons hρ' e' h3 h4 h5 =>
      rename_i c l ρ' x'
      obtain ⟨e3, e4⟩ := join e'
      refine ⟨c :: l, by simp, by simp, .cons (add_pos hρ hρ') e3 h3 h4 h5, ?_⟩
      simp only [map_cons, chain, e4]; ring
  · exact ⟨b :: l, Sublist.refl _, rfl, .cons hρ e hlt h2 h, rfl⟩

theorem Arc.length {L : List α} {x y : ℝ} (h : Arc p L x y) : 2 ≤ L.length := by cases h <;> simp

theorem Arc.le {L : List α} {x y : ℝ} (h : Arc p L x y) : x ≤ y := by
  induction h with
  | two => exact le_rfl
  | cons _ _ h1 _ _ ih => exact h1.le.trans ih

theorem Arc.tail {a : α} {L : List α} {x y : ℝ} (h : Arc p (a :: L) x y) (hL : 2 ≤ L.length) :
    ∃ x', x ≤ x' ∧ Arc p L x' y := by
  cases h with
  | two => simp at hL
  | cons _ _ h1 _ h => exact ⟨_, h1.le, h⟩

theorem Arc.front {b : α} {L : List α} {x y : ℝ} (h : Arc p (L ++ [b]) x y) (hL : 2 ≤ L.length) :
    ∃ y', y' ≤ y ∧ Arc p L x y' := by
  induction L generalizing x with
  | nil => simp at hL
  | cons a L ih =>
    match L, hL with
    | [c], _ =>
      cases h with
      | cons hρ e h1 _ h => exact ⟨x, h1.le.trans h.le, .two hρ e⟩
    | c :: d :: L, _ =>
      cases h with
      | cons hρ e h1 h2 h =>
        obtain ⟨y', h3, h4⟩ := ih h (by simp)
        exact ⟨y', h3, .cons hρ e h1 h2 h4⟩

theorem Arc.index [Inhabited α] {L : List α} {x y : ℝ} (h : Arc p L x y) : ∃ θ ρ : ℕ → ℝ, θ 0 = x ∧ θ (L.length - 2) = y ∧
    (∀ i, i + 1 < L.length → 0 < ρ i ∧ p (L.getD (i + 1) default) - p (L.getD i default) = ρ i • unit (θ i)) ∧
    ∀ i, i + 2 < L.length → θ i < θ (i + 1) ∧ θ (i + 1) < θ i + π := by
  induction h with
  | @two a b x ρ hρ e =>
    refine ⟨fun _ => x, fun _ => ρ, rfl, rfl, fun i hi => ?_, fun i hi => by simp at hi⟩
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨hρ, by simpa using e⟩
  | @cons a b l x x' y ρ hρ e h1 h2 h ih =>
    obtain ⟨θ, ρ', q1, q2, q3, q4⟩ := ih
    have hl := h.length
    refine ⟨fun i => i.casesOn x θ, fun i => i.casesOn ρ ρ', rfl, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [← q2]
      simp only [length_cons] at hl ⊢
      rw [show l.length + 1 + 1 - 2 = (l.length + 1 - 2) + 1 by omega]
    · cases i with
      | zero => exact ⟨hρ, by simpa using e⟩
      | succ i => simpa using q3 i (by simpa using hi)
    · cases i with
      | zero => exact ⟨by simpa [q1] using h1, by simpa [q1] using h2⟩
      | succ i => exact q4 i (by simpa using hi)

/-- Either the signed area is at most zero, or some corners in order form a strictly convex polygon of at least that area. -/
theorem Arc.convex [Inhabited α] (n : ℕ) : ∀ {L : List α} {x y : ℝ}, L.length = n → Arc p L x y → y ≤ x + 2 * π →
    area2 (L.map p) ≤ 0 ∨ ∃ K, K <+ L ∧ 3 ≤ K.length ∧ area2 (L.map p) ≤ area2 (K.map p) ∧
      ∀ a b c, [a, b, c] <+ K → 0 < turn (p a) (p b) (p c) := by
  induction n with
  | zero => intro L x y hn h; have := h.length; omega
  | succ n ih =>
    intro L x y hn h hy
    rcases Nat.lt_or_ge L.length 3 with h3 | h3
    · exact Or.inl (Chains.area2_short (by simp; omega)).le
    match L, h3 with
    | a :: b :: M, h3 =>
    obtain ⟨N, z, hz⟩ : ∃ N z, b :: M = N ++ [z] := by
      rcases eq_nil_or_concat (b :: M) with h | ⟨l, d, h⟩
      · simp at h
      · exact ⟨l, d, by simpa using h⟩
    have hN : 1 ≤ N.length := by have := congrArg List.length hz; simp at this h3; omega
    have red : ∀ K x' y', K <+ a :: b :: M → K.length = n → Arc p K x' y' → y' ≤ x' + 2 * π →
        area2 ((a :: b :: M).map p) ≤ area2 (K.map p) → area2 ((a :: b :: M).map p) ≤ 0 ∨
        ∃ K, K <+ a :: b :: M ∧ 3 ≤ K.length ∧ area2 ((a :: b :: M).map p) ≤ area2 (K.map p) ∧
          ∀ a b c, [a, b, c] <+ K → 0 < turn (p a) (p b) (p c) := by
      intro K x' y' h4 h5 h6 h7 h8
      rcases ih h5 h6 h7 with h | ⟨K', q1, q2, q3, q4⟩
      · exact Or.inl (h8.trans h)
      · exact Or.inr ⟨K', q1.trans h4, q2, h8.trans q3, q4⟩
    by_cases t1 : turn (p z) (p a) (p b) ≤ 0
    · obtain ⟨x', h4, h5⟩ := h.tail (by simp at h3 ⊢; omega)
      refine red _ x' y (by simp) (by simpa using hn) h5 (by linarith) ?_
      have e : area2 ((a :: b :: M).map p) = area2 ((b :: M).map p) + turn (p z) (p a) (p b) := by
        obtain ⟨M', hM⟩ : ∃ M', M = M' ++ [z] := by
          rcases eq_nil_or_concat M with rfl | ⟨l, d, rfl⟩
          · simp at h3
          · refine ⟨l, ?_⟩
            have := congrArg List.getLast? hz
            simp only [concat_eq_append, ← cons_append, getLast?_concat, Option.some.injEq] at this
            simp [this]
        have h6 := Chains.area2_drop (p z) (p a) (p b) (M'.map p)
        have h7 := Chains.area2_append [p z] (p a :: p b :: M'.map p)
        have h8 := Chains.area2_append [p z] (p b :: M'.map p)
        simp only [cons_append, nil_append] at h7 h8
        simp only [hM, map_cons, map_append, map_nil]
        rw [← h7, ← h8, h6]
      linarith
    push Not at t1
    by_cases t2 : turn (p (N.getLast (by rintro rfl; simp at hN))) (p z) (p a) ≤ 0
    · have hL : a :: b :: M = (a :: N) ++ [z] := by rw [hz]; rfl
      rw [hL] at h
      obtain ⟨y', h4, h5⟩ := h.front (by simp; omega)
      refine red _ x y' (by rw [hL]; exact sublist_append_left _ _) ?_ h5 (by linarith) ?_
      · have := congrArg List.length hL; simp at this hn ⊢; omega
      have e : area2 ((a :: b :: M).map p) = area2 ((a :: N).map p) +
          turn (p (N.getLast (by rintro rfl; simp at hN))) (p z) (p a) := by
        rcases eq_nil_or_concat N with rfl | ⟨N', w, rfl⟩
        · simp at hN
        have h6 := Chains.area2_drop (p w) (p z) (p a) (N'.map p)
        have h7 := Chains.area2_append (p a :: N'.map p) [p w, p z]
        have h8 := Chains.area2_append (p a :: N'.map p) [p w]
        simp only [cons_append, nil_append] at h7 h8
        simp only [hL, map_cons, map_append, map_nil, concat_eq_append, append_assoc, cons_append, nil_append,
          getLast_append_singleton]
        rw [h7, h8, h6]
      linarith
    push Not at t2
    -- all neighbouring triples turn left
    right
    refine ⟨_, Sublist.refl _, h3, le_rfl, ?_⟩
    obtain ⟨θ, ρ, q1, q2, q3, q4⟩ := h.index
    set K := a :: b :: M with hK
    set P : ℕ → Point := fun i => p (K.getD i default) with hP
    set l := K.length - 1 with hl
    have hl2 : 2 ≤ l := by omega
    have P0 : P 0 = p a := by simp [hP, hK]
    have P1 : P 1 = p b := by simp [hP, hK]
    have hKN : K = (a :: N) ++ [z] := by rw [hK, hz]; rfl
    have hlN : l = N.length + 1 := by rw [hl, hKN]; simp
    have Pl : P l = p z := by
      simp only [hP, hlN, hKN]
      rw [getD_append_right _ _ _ _ (by simp)]; simp
    have Pl' : P (l - 1) = p (N.getLast (by rintro rfl; simp at hN)) := by
      simp only [hP, hlN, hKN]
      rw [getD_append _ _ _ _ (by simp), Nat.add_sub_cancel, getD_eq_getElem _ _ (by simp),
        getElem_cons, dite_eq_right (by omega), getLast_eq_getElem]
    rw [← P0, ← P1, ← Pl] at t1
    rw [← P0, ← Pl, ← Pl'] at t2
    have e0 := (q3 0 (by omega))
    have e1 := (q3 (l - 1) (by omega))
    change _ ∧ P 1 - P 0 = _ at e0
    change _ ∧ P (l - 1 + 1) - P (l - 1) = _ at e1
    rw [Nat.sub_add_cancel (by omega)] at e1
    have hθl : θ (l - 1) = y := by rw [← q2]; congr 1
    -- the base has direction `y + β`, `0 < β < π`
    obtain ⟨β, σ, hσ, hβ0, hβ1, eβ⟩ := Chains.polar_left (F := P 0 - P l) e1.1 (θ (l - 1)) (by
      rw [← e1.2]
      have : det (P l - P (l - 1)) (P 0 - P l) = turn (P (l - 1)) (P l) (P 0) := by
        simp only [turn, det, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact t2)
    have hβ : 0 < β := by
      refine lt_of_le_of_ne hβ0 fun h0 => ?_
      have : turn (P (l - 1)) (P l) (P 0) = det (P l - P (l - 1)) (P 0 - P l) := by
        simp only [turn, det, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, e1.2, eβ, Chains.det_unit, ← h0] at t2
      simp at t2
    have h5 : 0 < sin (θ 0 - (θ (l - 1) + β)) := by
      have : turn (P l) (P 0) (P 1) = det (P 0 - P l) (P 1 - P 0) := by
        simp only [turn, det, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, e0.2, eβ, Chains.det_unit] at t1
      exact (mul_pos_iff_of_pos_left (mul_pos hσ e0.1)).mp t1
    have hpi := pi_pos
    have hxy := h.le
    have h6 : θ (l - 1) + β < θ 0 + 2 * π := by
      by_contra! hle
      rw [← sin_add_two_pi] at h5
      exact absurd (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by rw [hθl, q1]; linarith)) (not_le.mpr h5)
    have key := @convex_of_edges P (fun i => if i < l then θ i else θ (l - 1) + β)
      (fun i => if i < l then ρ i else σ) l
      (fun i _ => by split_ifs with h; exacts [(q3 i (by omega)).1, hσ])
      (fun i hi => by simp only [ite_eq_left hi]; exact (q3 i (by omega)).2)
      (by simpa using eβ)
      (fun i hi => by
        simp only [ite_eq_left hi]
        split_ifs with h
        · exact q4 i (by omega)
        · obtain rfl : i = l - 1 := by omega
          exact ⟨by linarith, by linarith⟩)
      (by simpa [show 0 < l by omega] using h6)
    intro a' b' c' hs
    obtain ⟨is, h8, h9⟩ := sublist_eq_map_getElem hs
    match is, h8 with
    | [i1, i2, i3], h8 =>
      simp only [map_cons, map_nil, cons.injEq, and_true] at h8
      obtain ⟨rfl, rfl, rfl⟩ := h8
      simp only [pairwise_cons, mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h9
      have := key (i := i1) (j := i2) (l := i3) h9.1.1 h9.2.1 (by omega)
      simp only [hP, getD_eq_getElem _ _ i1.2, getD_eq_getElem _ _ i2.2, getD_eq_getElem _ _ i3.2] at this
      exact this

end OddHulls.B
