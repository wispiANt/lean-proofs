module

public import NCK.Good
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-! For the two-colour word `a⁶b²a²` of Alon, Grabarz, Grytczuk and Więcławska (Proposition 4.9),
every run with positive half period has a row with at least four cuts and a blocked gap. -/

namespace NecklaceCuts

set_option linter.unusedSectionVars false

variable {γ : Type*} [DecidableEq γ]

/-- The base word. -/
def base (a b : γ) : List γ := [a, a, a, a, a, a, b, b, a, a]

/-- Fairness test for `base a b` when `a ≠ b`. -/
def okRow (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : Bool) : Bool :=
  (x₇ != x₈) && (x₁.toNat + x₂.toNat + x₃.toNat + x₄.toNat + x₅.toNat + x₆.toNat + x₉.toNat +
    x₀.toNat == 4)

/-- Minimum row for distinct colours with both boundaries equal to `u`. -/
def baseMin (u : Bool) : List Bool := [u, u, !u, !u, !u, !u, !u, u, u, u]

/-- The seven fair rows with at most three cuts and seventh letter `A = true`. -/
def cheap : List (List Bool) :=
  [[true, true, true, true, false, false, true, false, false, false],
   [true, true, true, false, false, true, true, false, false, false],
   [true, true, false, false, true, true, true, false, false, false],
   [true, false, false, true, true, true, true, false, false, false],
   [false, false, true, true, true, true, true, false, false, false],
   [false, false, false, true, true, true, true, false, false, true],
   [false, false, false, false, true, true, true, false, true, true]]

set_option maxRecDepth 100000 in
theorem census : ∀ x₇ x₁ x₂ x₃ x₄ x₅ x₆ x₈ x₉ x₀ : Bool,
    okRow x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ = true →
    cost x₁ [x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] x₀ ≤ 3 →
    (if x₇ then [x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀]
      else [!x₁, !x₂, !x₃, !x₄, !x₅, !x₆, !x₇, !x₈, !x₉, !x₀]) ∈ cheap := by
  decide

set_option maxRecDepth 100000 in
theorem two_cuts : ∀ x₇ x₁ x₂ x₃ x₄ x₅ x₆ x₈ x₉ x₀ : Bool,
    okRow x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ = true →
    2 ≤ cost x₁ [x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] x₀ ∧
    (cost x₁ [x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] x₀ = 2 →
      [x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀] = baseMin x₁) := by
  decide

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- In a cheap fair row starting on A, cutting gap 1, 5 or 6 forces a pattern at beads 2, 4, 6. -/
theorem gap_rows : ∀ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : Bool,
    okRow true x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ = true →
    cost true [x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] x₀ ≤ 3 →
    (x₂ ≠ true → x₂ = false ∧ x₄ = true ∧ x₆ = true) ∧
    (x₅ ≠ x₆ → x₂ = true ∧ x₄ = false ∧ x₆ = true) ∧
    (x₆ ≠ x₇ → x₂ = true ∧ x₄ = true ∧ x₆ = false) := by
  decide

theorem cost_ends (u v x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : Bool) :
    cost u [x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀] v =
      df u x₁ + cost x₁ [x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉] x₀ + df x₀ v := by
  simp only [cost]; omega

theorem map_fst_cons {σ : Type*} {P : List (γ × σ)} {c : γ} {W : List γ}
    (h : P.map Prod.fst = c :: W) : ∃ s P', P = (c, s) :: P' ∧ P'.map Prod.fst = W := by
  match P, h with
  | (d, s) :: P', h =>
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨s, P', by rw [h.1], h.2⟩

theorem base_beads {σ : Type*} {P : List (γ × σ)} {a b : γ} (h : P.map Prod.fst = base a b) :
    ∃ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : σ, P = [(a, x₁), (a, x₂), (a, x₃), (a, x₄), (a, x₅),
      (a, x₆), (b, x₇), (b, x₈), (a, x₉), (a, x₀)] := by
  obtain ⟨x₁, P₁, rfl, h₁⟩ := map_fst_cons h
  obtain ⟨x₂, P₂, rfl, h₂⟩ := map_fst_cons h₁
  obtain ⟨x₃, P₃, rfl, h₃⟩ := map_fst_cons h₂
  obtain ⟨x₄, P₄, rfl, h₄⟩ := map_fst_cons h₃
  obtain ⟨x₅, P₅, rfl, h₅⟩ := map_fst_cons h₄
  obtain ⟨x₆, P₆, rfl, h₆⟩ := map_fst_cons h₅
  obtain ⟨x₇, P₇, rfl, h₇⟩ := map_fst_cons h₆
  obtain ⟨x₈, P₈, rfl, h₈⟩ := map_fst_cons h₇
  obtain ⟨x₉, P₉, rfl, h₉⟩ := map_fst_cons h₈
  obtain ⟨x₀, P₀, rfl, h₀⟩ := map_fst_cons h₉
  obtain rfl : P₀ = [] := by simpa using h₀
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

theorem fair_base {a b : γ} (hab : a ≠ b) {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : Bool}
    (h : Fair [(a, x₁), (a, x₂), (a, x₃), (a, x₄), (a, x₅), (a, x₆), (b, x₇), (b, x₈), (a, x₉),
      (a, x₀)]) : okRow x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ = true := by
  have t : ∀ x : Bool, (if x = true then 1 else 0) = x.toNat := by decide
  have f : ∀ x : Bool, (if x = false then 1 else 0) = 1 - x.toNat := by decide
  have l : ∀ x : Bool, x.toNat ≤ 1 := by decide
  have h1 := h a
  have h2 := h b
  simp only [List.countP_cons, List.countP_nil, hab, hab.symm, true_and, false_and, decide_eq_true_eq,
    ite_false, Nat.zero_add, Nat.add_zero, t, f] at h1 h2
  have e : (x₇ != x₈) = true := by
    revert h2; cases x₇ <;> cases x₈ <;> decide
  have := l x₁; have := l x₂; have := l x₃; have := l x₄; have := l x₅; have := l x₆
  have := l x₉; have := l x₀
  simp only [okRow, e, Bool.true_and, beq_iff_eq]
  omega

theorem base_minRow {a b : γ} (hab : a ≠ b) : MinRow (base a b) 2 baseMin where
  ne := by simp [base]
  low P hP hf u v := by
    obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀, rfl⟩ := base_beads hP
    have h := (two_cuts _ _ _ _ _ _ _ _ _ _ (fair_base hab hf)).1
    simp only [List.map_cons, List.map_nil]
    have h1 := cost_parity u [x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀] v
    have h2 := cost_ends u v x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀
    omega
  uniq P hP hf u e := by
    obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀, rfl⟩ := base_beads hP
    have h := two_cuts _ _ _ _ _ _ _ _ _ _ (fair_base hab hf)
    simp only [List.map_cons, List.map_nil] at e ⊢
    rw [cost_ends] at e
    obtain rfl : u = x₁ := df_eq (by omega)
    exact h.2 (by omega)

/-- Number of places where two rows differ. -/
def ham (l l' : List Bool) : ℕ := (List.zipWith df l l').sum

theorem ham_row (R : List (γ × (ℤ → Bool))) (t : ℤ) :
    ham (row R t) (row R (t + 1)) = R.countP (fun b => b.2 t ≠ b.2 (t + 1)) := by
  induction R with
  | nil => rfl
  | cons b R ih =>
    simp only [ham, row, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih, List.countP_cons, Nat.add_comm]
    congr 1
    cases b.2 t <;> cases b.2 (t + 1) <;> simp [df]

theorem flip_edges : ∀ r ∈ cheap, ∀ r' ∈ cheap, ham (r.map (!·)) r' ≤ 2 →
    (r' = cheap[6] ∧ r = cheap[0]) ∨ (r' = cheap[0] ∧ r = cheap[6]) := by decide

theorem walk₁ : (∀ r' ∈ cheap, ham cheap[6] r' ≤ 2 → r' = cheap[6] ∨ r' ∈ cheap.drop 3 ∧
    r'[3]? = some true) ∧ ∀ r ∈ cheap.drop 3, r[3]? = some true → ∀ r' ∈ cheap,
    ham r r' ≤ 2 → r'[3]? = some true → r' ∈ cheap.drop 3 := by decide

theorem walk₂ : (∀ r' ∈ cheap, ham cheap[0] r' ≤ 2 → r' = cheap[0] ∨ r' ∈ (cheap.take 3).tail ∧
    r'[3]? = some false) ∧ ∀ r ∈ (cheap.take 3).tail, r[3]? = some false → ∀ r' ∈ cheap,
    ham r r' ≤ 2 → r'[3]? = some false → r' ∈ (cheap.take 3).tail := by decide

/-- For distinct colours and positive half period, some row costs at least four. We use the
rows and flips from Proposition 4.9. Idle steps preclude its length argument, so we track
the single change of bead 4. See also trureturing (Apache-2.0, commit `cbd74b3b`),
`four_cut_visit` in `NecklaceExactlyOnceCutBound.lean`. No code was taken from it. -/
theorem base_four {T : ℤ} (hT : 0 < T) {a b : γ} (hab : a ≠ b) {R : List (γ × (ℤ → Bool))}
    (hR : R.map Prod.fst = base a b) (h : Run T R) (u v : ℤ → Bool) :
    ∃ t, 4 ≤ cost (u t) (row R t) (v t) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀, e⟩ := base_beads hR
  have s4 : Signal T x₄ := h.sig (a, x₄) (by simp [e])
  have s7 : Signal T x₇ := h.sig (b, x₇) (by simp [e])
  have hham := fun t => (ham_row _ t).trans_le (h.step t)
  have hshift := fun t => row_shift hT h.sig t
  have hrow : ∀ t, (if x₇ t then row R t else (row R t).map (!·)) ∈ cheap := fun t => by
    subst e
    have := hcon t
    simp only [row, List.map_cons, List.map_nil] at this ⊢
    rw [cost_ends] at this
    exact census _ _ _ _ _ _ _ _ _ _ (fair_base hab (h.fair t)) (by omega)
  have h4 : ∀ t, (row R t)[3]? = some (x₄ t) := fun t => by subst e; rfl
  generalize row R = r at hrow hham hshift h4
  obtain ⟨τ, hτ⟩ := s7
  have win : ∀ t, τ ≤ t → t < τ + T → r t ∈ cheap := fun t h1 h2 => by
    have h3 := hrow t
    rwa [hτ, Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h3
  have hend : r (τ + T - 1) = (r (τ - 1)).map (!·) := by
    rw [← hshift]; congr 1; ring
  have hstart := win τ le_rfl (by omega)
  have hlast := win (τ + T - 1) (by omega) (by omega)
  have hprev : r (τ - 1) = (r (τ + T - 1)).map (!·) := by
    rw [hend, List.map_map, show ((!·) ∘ (!·) : Bool → Bool) = id from funext Bool.not_not,
      List.map_id]
  have hs := hham (τ - 1)
  rw [sub_add_cancel, hprev] at hs
  -- induction along the window
  have walk : ∀ (c : List Bool) (L : List (List Bool)) (y : Bool), r τ = c →
      x₄ (τ + T - 1) = y →
      ((∀ r' ∈ cheap, ham c r' ≤ 2 → r' = c ∨ r' ∈ L ∧ r'[3]? = some y) ∧
        ∀ r ∈ L, r[3]? = some y → ∀ r' ∈ cheap, ham r r' ≤ 2 → r'[3]? = some y → r' ∈ L) →
      ∀ n : ℕ, (n : ℤ) < T → r (τ + n) = c ∨ (r (τ + n) ∈ L ∧ (r (τ + n))[3]? = some y) := by
    intro c L y h0 h1 ⟨h2, h3⟩ n
    induction n with
    | zero => intro _; left; simpa using h0
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have hw := win (τ + n + 1) (by omega) (by omega)
      have hm := hham (τ + n)
      rw [← add_assoc]
      rcases ih (by omega) with h5 | ⟨h5, h6⟩
      · rw [h5] at hm
        exact h2 _ hw hm
      · right
        have h7 : x₄ (τ + n) = y := by rw [h4] at h6; exact Option.some.inj h6
        have h8 := s4.const hT (p := τ + n) (q := τ + n + 1) (r := τ + T - 1) (by omega) (by omega)
          (by omega) (by rw [h7, h1])
        have h9 : (r (τ + n + 1))[3]? = some y := by rw [h4, h8, h7]
        exact ⟨h3 _ h5 h6 _ hw hm h9, h9⟩
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ T - 1 by omega)
  have eN : τ + (N : ℤ) = τ + T - 1 := by omega
  rcases flip_edges _ hlast _ hstart hs with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · have h7 : x₄ (τ + T - 1) = true := by
      have := h4 (τ + T - 1); rw [h6] at this; exact (Option.some.inj this).symm
    have := walk _ _ _ h5 h7 walk₁ N (by omega)
    rw [eN, h6] at this
    revert this; decide
  · have h7 : x₄ (τ + T - 1) = false := by
      have := h4 (τ + T - 1); rw [h6] at this; exact (Option.some.inj this).symm
    have := walk _ _ _ h5 h7 walk₂ N (by omega)
    rw [eN, h6] at this
    revert this; decide

theorem base_costly {a b : γ} (hab : a ≠ b) : Costly (base a b) 2 2 2 := by
  intro T hT R hR h u v _ _
  obtain ⟨t, ht⟩ := base_four hT hab hR h u v
  refine ⟨t, ?_⟩
  by_cases e : u t = v t
  · exact .inl ⟨e, ht⟩
  · have := cost_parity (u t) (row R t) (v t)
    rw [df_ne e] at this
    exact .inr ⟨e, by omega⟩

/-- In a two-colour run with positive half period, one of gaps 1, 5, 6 is blocked.
Whenever that gap is cut, the row has at least four internal cuts. -/
theorem base_blocked {T : ℤ} (hT : 0 < T) {a b : γ} (hab : a ≠ b)
    {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : ℤ → Bool}
    (h : Run T [(a, x₁), (a, x₂), (a, x₃), (a, x₄), (a, x₅), (a, x₆), (b, x₇), (b, x₈), (a, x₉),
      (a, x₀)]) :
    let K := fun t => cost (x₁ t) [x₂ t, x₃ t, x₄ t, x₅ t, x₆ t, x₇ t, x₈ t, x₉ t] (x₀ t)
    (∀ t, x₁ t ≠ x₂ t → 4 ≤ K t) ∨ (∀ t, x₅ t ≠ x₆ t → 4 ≤ K t) ∨
      (∀ t, x₆ t ≠ x₇ t → 4 ≤ K t) := by
  intro K
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t₁, n₁, k₁⟩, ⟨t₂, n₂, k₂⟩, ⟨t₃, n₃, k₃⟩⟩ := hcon
  have s : ∀ i ∈ [x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀], Signal T i := by
    intro i hi
    have := h.sig
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [this]
  have a₁ := (s x₁ (by simp)).anti hT
  have a₂ := (s x₂ (by simp)).anti hT
  have a₃ := (s x₃ (by simp)).anti hT
  have a₄ := (s x₄ (by simp)).anti hT
  have a₅ := (s x₅ (by simp)).anti hT
  have a₆ := (s x₆ (by simp)).anti hT
  have a₇ := (s x₇ (by simp)).anti hT
  have a₈ := (s x₈ (by simp)).anti hT
  have a₉ := (s x₉ (by simp)).anti hT
  have a₀ := (s x₀ (by simp)).anti hT
  have hK : ∀ t, K (t + T) = K t := fun t => by
    simp only [K, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀]
    exact cost_not (x₁ t) [x₂ t, x₃ t, x₄ t, x₅ t, x₆ t, x₇ t, x₈ t, x₉ t] (x₀ t)
  have ok := fun t => fair_base hab (h.fair t)
  obtain ⟨τ, hτ⟩ := (s x₁ (by simp)).normal hT
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := hτ (fun t => x₁ t ≠ x₂ t ∧ K t < 4)
    (fun t => by simp [hK, a₁, a₂]) t₁ ⟨n₁, k₁⟩
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := hτ (fun t => x₅ t ≠ x₆ t ∧ K t < 4)
    (fun t => by simp [hK, a₅, a₆]) t₂ ⟨n₂, k₂⟩
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := hτ (fun t => x₆ t ≠ x₇ t ∧ K t < 4)
    (fun t => by simp [hK, a₆, a₇]) t₃ ⟨n₃, k₃⟩
  have okp := ok p
  have okq := ok q
  have okr := ok r
  simp only [K, p3, q3, r3] at p4 p5 q5 r5 okp okq okr
  obtain ⟨p6, p7, p8⟩ := (gap_rows _ _ _ _ _ _ _ _ _ okp (by omega)).1 p4.symm
  obtain ⟨q6, q7, q8⟩ := (gap_rows _ _ _ _ _ _ _ _ _ okq (by omega)).2.1 q4
  obtain ⟨r6, r7, r8⟩ := (gap_rows _ _ _ _ _ _ _ _ _ okr (by omega)).2.2 r4
  have c₂ := fun {p q r} => (s x₂ (by simp)).const hT (p := p) (q := q) (r := r)
  have c₄ := fun {p q r} => (s x₄ (by simp)).const hT (p := p) (q := q) (r := r)
  have c₆ := fun {p q r} => (s x₆ (by simp)).const hT (p := p) (q := q) (r := r)
  rcases le_total p q with h12 | h12 <;> rcases le_total q r with h23 | h23 <;>
    rcases le_total p r with h13 | h13
  · have := c₄ h12 h23 (by omega) (by rw [p7, r7]); simp [p7, q7] at this
  · have := c₄ h12 h23 (by omega) (by rw [p7, r7]); simp [p7, q7] at this
  · have := c₆ h13 h23 (by omega) (by rw [p8, q8]); simp [p8, r8] at this
  · have := c₂ h13 h12 (by omega) (by rw [r6, q6]); simp [r6, p6] at this
  · have := c₂ h12 h13 (by omega) (by rw [r6, q6]); simp [q6, p6] at this
  · have := c₆ h23 h13 (by omega) (by rw [p8, q8]); simp [q8, r8] at this
  · have := c₄ h23 h12 (by omega) (by rw [p7, r7]); simp [r7, q7] at this
  · have := c₄ h23 h12 (by omega) (by rw [p7, r7]); simp [r7, q7] at this

end NecklaceCuts
