module

public import NCK.Gadget

@[expose] public section

/-! The main step: inserting three blocks into each of the gaps 1, 5, 6 of the base word raises
the level `(α, β)` to `(min α β + 2, min α (β + 2))`. -/

namespace NecklaceCuts

set_option linter.unusedSectionVars false

variable {γ : Type*} [DecidableEq γ]

/-- The lower bound and equality condition of `MinRow`, with `Costly` at parameters `k, α, β`. -/
structure Good (W : List γ) (k α β : ℕ) (z : Bool → List Bool) : Prop where
  min : MinRow W k z
  costly : Costly W k α β

theorem base_good {a b : γ} (hab : a ≠ b) : Good (base a b) 2 2 2 baseMin :=
  ⟨base_minRow hab, base_costly hab⟩

/-- The base word with words inserted after beads 1, 5 and 6. -/
def nest {σ : Type*} (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : σ) (A B C : List σ) : List σ :=
  [x₁] ++ A ++ [x₂, x₃, x₄, x₅] ++ B ++ [x₆] ++ C ++ [x₇, x₈, x₉, x₀]

theorem nest_map {σ τ : Type*} (f : σ → τ) (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : σ) (A B C : List σ) :
    (nest x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ A B C).map f = nest (f x₁) (f x₂) (f x₃) (f x₄) (f x₅)
      (f x₆) (f x₇) (f x₈) (f x₉) (f x₀) (A.map f) (B.map f) (C.map f) := by
  simp [nest]

theorem nest_perm {σ : Type*} (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : σ) (A B C : List σ) :
    (nest x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ A B C).Perm
      ([x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀] ++ (A ++ (B ++ C))) := by
  classical
  rw [List.perm_iff_count]
  intro c
  simp only [nest, List.count_append, List.count_cons, List.count_nil]
  omega

theorem nest_beads {σ : Type*} {P : List (γ × σ)} {a b : γ} {A B C : List γ}
    (h : P.map Prod.fst = nest a a a a a a b b a a A B C) :
    ∃ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ A' B' C', P = nest (a, x₁) (a, x₂) (a, x₃) (a, x₄) (a, x₅)
      (a, x₆) (b, x₇) (b, x₈) (a, x₉) (a, x₀) A' B' C' ∧ A'.map Prod.fst = A ∧
      B'.map Prod.fst = B ∧ C'.map Prod.fst = C := by
  unfold nest at h
  obtain ⟨P₁, Q₁, rfl, h₁, q₁⟩ := List.map_eq_append_iff.1 h
  obtain ⟨P₂, Q₂, rfl, h₂, q₂⟩ := List.map_eq_append_iff.1 h₁
  obtain ⟨P₃, Q₃, rfl, h₃, q₃⟩ := List.map_eq_append_iff.1 h₂
  obtain ⟨P₄, Q₄, rfl, h₄, q₄⟩ := List.map_eq_append_iff.1 h₃
  obtain ⟨P₅, Q₅, rfl, h₅, q₅⟩ := List.map_eq_append_iff.1 h₄
  obtain ⟨P₆, Q₆, rfl, h₆, q₆⟩ := List.map_eq_append_iff.1 h₅
  obtain ⟨x₁, r₁, rfl, k₁⟩ := map_fst_cons h₆
  obtain ⟨x₂, r₂, rfl, k₂⟩ := map_fst_cons q₅
  obtain ⟨x₃, r₃, rfl, k₃⟩ := map_fst_cons k₂
  obtain ⟨x₄, r₄, rfl, k₄⟩ := map_fst_cons k₃
  obtain ⟨x₅, r₅, rfl, k₅⟩ := map_fst_cons k₄
  obtain ⟨x₆, r₆, rfl, k₆⟩ := map_fst_cons q₃
  obtain ⟨x₇, r₇, rfl, k₇⟩ := map_fst_cons q₁
  obtain ⟨x₈, r₈, rfl, k₈⟩ := map_fst_cons k₇
  obtain ⟨x₉, r₉, rfl, k₉⟩ := map_fst_cons k₈
  obtain ⟨x₀, r₀, rfl, k₀⟩ := map_fst_cons k₉
  obtain rfl := List.map_eq_nil_iff.1 k₁
  obtain rfl := List.map_eq_nil_iff.1 k₅
  obtain rfl := List.map_eq_nil_iff.1 k₆
  obtain rfl := List.map_eq_nil_iff.1 k₀
  exact ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀, Q₆, Q₄, Q₂, rfl, q₆, q₄, q₂⟩

theorem cost_nest (u v x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : Bool) (A B C : List Bool) :
    cost u (nest x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ A B C) v + df x₁ x₂ + df x₅ x₆ + df x₆ x₇ =
      cost u [x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀] v + cost x₁ A x₂ + cost x₅ B x₆ +
        cost x₆ C x₇ := by
  simp only [nest, List.append_assoc, List.cons_append, List.nil_append]
  rw [cost, cost_split, cost, cost, cost, cost_split, cost_split]
  simp only [cost]
  omega

section
variable {a b : γ} {A B C : List γ}

/-- The inserted words avoid the colours of the base word and each other's colours. -/
structure Apart (a b : γ) (A B C : List γ) : Prop where
  ab : a ≠ b
  ha : ∀ y ∈ A ++ (B ++ C), a ≠ y
  hb : ∀ y ∈ A ++ (B ++ C), b ≠ y
  hA : ∀ x ∈ A, ∀ y ∈ B ++ C, x ≠ y
  hB : ∀ x ∈ B, ∀ y ∈ C, x ≠ y

theorem Apart.fair (d : Apart a b A B C) {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : Bool}
    {A' B' C' : List (γ × Bool)} (hA : A'.map Prod.fst = A) (hB : B'.map Prod.fst = B)
    (hC : C'.map Prod.fst = C)
    (h : Fair (nest (a, x₁) (a, x₂) (a, x₃) (a, x₄) (a, x₅) (a, x₆) (b, x₇) (b, x₈) (a, x₉)
      (a, x₀) A' B' C')) :
    Fair [(a, x₁), (a, x₂), (a, x₃), (a, x₄), (a, x₅), (a, x₆), (b, x₇), (b, x₈), (a, x₉),
      (a, x₀)] ∧ Fair A' ∧ Fair B' ∧ Fair C' := by
  have h1 := (h.perm (nest_perm ..)).split (map_fst_disj (W := base a b) (W' := A ++ (B ++ C)) rfl
    (by simp [hA, hB, hC]) (by
      intro x hx
      simp only [base, List.mem_cons, List.not_mem_nil, or_false, or_self_left, or_self] at hx
      rcases hx with hx | hx | hx <;> subst hx
      exacts [d.ha, d.hb, d.ha]))
  have h2 := h1.2.split (map_fst_disj hA (W' := B ++ C) (by simp [hB, hC]) d.hA)
  have h3 := h2.2.split (map_fst_disj hB hC d.hB)
  exact ⟨h1.1, h2.1, h3.1, h3.2⟩

theorem Apart.run (d : Apart a b A B C) {T : ℤ} {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ : ℤ → Bool}
    {A' B' C' : List (γ × (ℤ → Bool))} (hA : A'.map Prod.fst = A) (hB : B'.map Prod.fst = B)
    (hC : C'.map Prod.fst = C)
    (h : Run T (nest (a, x₁) (a, x₂) (a, x₃) (a, x₄) (a, x₅) (a, x₆) (b, x₇) (b, x₈) (a, x₉)
      (a, x₀) A' B' C')) :
    Run T [(a, x₁), (a, x₂), (a, x₃), (a, x₄), (a, x₅), (a, x₆), (b, x₇), (b, x₈), (a, x₉),
      (a, x₀)] ∧ Run T A' ∧ Run T B' ∧ Run T C' := by
  have h1 := (h.perm (nest_perm ..)).split (map_fst_disj (W := base a b) (W' := A ++ (B ++ C)) rfl
    (by simp [hA, hB, hC]) (by
      intro x hx
      simp only [base, List.mem_cons, List.not_mem_nil, or_false, or_self_left, or_self] at hx
      rcases hx with hx | hx | hx <;> subst hx
      exacts [d.ha, d.hb, d.ha]))
  have h2 := h1.2.split (map_fst_disj hA (W' := B ++ C) (by simp [hB, hC]) d.hA)
  have h3 := h2.2.split (map_fst_disj hB hC d.hB)
  exact ⟨h1.1, h2.1, h3.1, h3.2⟩

/-- Candidate row forced by equality for the nested word. -/
def nestMin (zA zB zC : Bool → List Bool) (u : Bool) : List Bool :=
  nest u u (!u) (!u) (!u) (!u) (!u) u u u (zA u) (zB !u) (zC !u)

/-- Properties (a) and (b) for the nested word. -/
theorem nest_minRow (d : Apart a b A B C) {k : ℕ} {zA zB zC : Bool → List Bool}
    (mA : MinRow A (3 * k) zA) (mB : MinRow B (3 * k) zB) (mC : MinRow C (3 * k) zC) :
    MinRow (nest a a a a a a b b a a A B C) (9 * k + 2) (nestMin zA zB zC) where
  ne := by simp [nest]
  low P hP hf u v := by
    obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀, A', B', C', rfl, hA, hB, hC⟩ := nest_beads hP
    obtain ⟨f0, f1, f2, f3⟩ := d.fair hA hB hC hf
    have h0 := (base_minRow d.ab).low _ rfl f0 u v
    have h1 := mA.low _ hA f1 x₁ x₂
    have h2 := mB.low _ hB f2 x₅ x₆
    have h3 := mC.low _ hC f3 x₆ x₇
    rw [nest_map]
    dsimp only
    have h4 := cost_nest u v x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ (A'.map Prod.snd) (B'.map Prod.snd)
      (C'.map Prod.snd)
    simp only [List.map_cons, List.map_nil] at h0
    omega
  uniq P hP hf u e := by
    obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀, A', B', C', rfl, hA, hB, hC⟩ := nest_beads hP
    obtain ⟨f0, f1, f2, f3⟩ := d.fair hA hB hC hf
    have h0 := (base_minRow d.ab).low _ rfl f0 u u
    have h1 := mA.low _ hA f1 x₁ x₂
    have h2 := mB.low _ hB f2 x₅ x₆
    have h3 := mC.low _ hC f3 x₆ x₇
    rw [nest_map] at e ⊢
    dsimp only at e ⊢
    have h4 := cost_nest u u x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ (A'.map Prod.snd) (B'.map Prod.snd)
      (C'.map Prod.snd)
    simp only [List.map_cons, List.map_nil] at h0
    have h5 := (base_minRow d.ab).uniq _ rfl f0 u (by
      simp only [List.map_cons, List.map_nil]; omega)
    simp only [List.map_cons, List.map_nil, baseMin, List.cons.injEq, and_true] at h5
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h5
    simp only [df_self] at h1 h2 h3 h4
    rw [nestMin, ← mA.uniq _ hA f1 _ (by omega), ← mB.uniq _ hB f2 _ (by omega),
      ← mC.uniq _ hC f3 _ (by omega)]

end

/-- Three blocks of the same level with separate colours. -/
structure Triple (W₁ W₂ W₃ : List γ) (k α β : ℕ) (z₁ z₂ z₃ : Bool → List Bool) : Prop where
  g₁ : Good W₁ k α β z₁
  g₂ : Good W₂ k α β z₂
  g₃ : Good W₃ k α β z₃
  d₁ : ∀ x ∈ W₁, ∀ y ∈ W₂ ++ W₃, x ≠ y
  d₂ : ∀ x ∈ W₂, ∀ y ∈ W₃, x ≠ y

theorem Triple.min {W₁ W₂ W₃ : List γ} {k α β : ℕ} {z₁ z₂ z₃ : Bool → List Bool}
    (h : Triple W₁ W₂ W₃ k α β z₁ z₂ z₃) :
    MinRow (W₁ ++ (W₂ ++ W₃)) (3 * k) fun u => z₁ u ++ (z₂ u ++ z₃ u) := by
  have := h.g₁.min.append (h.g₂.min.append h.g₃.min h.d₂) h.d₁
  rwa [show 3 * k = k + (k + k) by ring]

/-- `gap_step` for a triple. -/
theorem Triple.step {W₁ W₂ W₃ : List γ} {k α β : ℕ} {z₁ z₂ z₃ : Bool → List Bool}
    (h : Triple W₁ W₂ W₃ k α β z₁ z₂ z₃) (hk : k % 2 = 0) (hα : 2 ≤ α) {T : ℤ} (hT : 0 < T)
    {R : List (γ × (ℤ → Bool))} (e : R.map Prod.fst = W₁ ++ (W₂ ++ W₃)) (r : Run T R)
    {U V p q : ℤ → Bool} (hU : Signal T U) (hV : Signal T V) (hp : Signal T p) (hq : Signal T q)
    {C : ℤ → ℕ} (hC : ∀ t, C (t + T) = C t) (hC2 : ∀ t, 2 + df (U t) (V t) ≤ C t)
    (hCp : ∀ t, C t % 2 = df (U t) (V t)) (hC4 : ∀ t, p t ≠ q t → 4 ≤ C t)
    (φ : Bool → Bool) (hφ : ∀ t, U t = V t → C t = 2 → p t = φ (U t)) :
    ∃ t, (U t = V t ∧ 3 * k + 2 + (Min.min α β + 2) + df (p t) (q t) ≤
        C t + cost (p t) (row R t) (q t)) ∨
      (U t ≠ V t ∧ 3 * k + 3 + Min.min α (β + 2) + df (p t) (q t) ≤
        C t + cost (p t) (row R t) (q t)) := by
  obtain ⟨R₁, R', rfl, e₁, e'⟩ := List.map_eq_append_iff.1 e
  obtain ⟨R₂, R₃, rfl, e₂, e₃⟩ := List.map_eq_append_iff.1 e'
  have r1 := r.split (map_fst_disj e₁ e' h.d₁)
  have r2 := r1.2.split (map_fst_disj e₂ e₃ h.d₂)
  exact gap_step hT hk hα h.g₁.min h.g₂.min h.g₃.min h.g₁.costly h.g₂.costly h.g₃.costly
    e₁ e₂ e₃ r1.1 r2.1 r2.2 hU hV hp hq hC hC2 hCp hC4 φ hφ

/-- **Main step.** -/
theorem nest_good {a b : γ} {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : List γ} {k α β : ℕ}
    {x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : Bool → List Bool} (hk : k % 2 = 0) (hα : 2 ≤ α)
    (d : Apart a b (A₁ ++ (A₂ ++ A₃)) (B₁ ++ (B₂ ++ B₃)) (C₁ ++ (C₂ ++ C₃)))
    (gA : Triple A₁ A₂ A₃ k α β x₁ x₂ x₃) (gB : Triple B₁ B₂ B₃ k α β y₁ y₂ y₃)
    (gC : Triple C₁ C₂ C₃ k α β z₁ z₂ z₃) :
    Good (nest a a a a a a b b a a (A₁ ++ (A₂ ++ A₃)) (B₁ ++ (B₂ ++ B₃)) (C₁ ++ (C₂ ++ C₃)))
      (9 * k + 2) (min α β + 2) (min α (β + 2))
      (nestMin (fun u => x₁ u ++ (x₂ u ++ x₃ u)) (fun u => y₁ u ++ (y₂ u ++ y₃ u))
        fun u => z₁ u ++ (z₂ u ++ z₃ u)) := by
  refine ⟨nest_minRow d gA.min gB.min gC.min, ?_⟩
  intro T hT R hR hr U V hU hV
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀, A', B', C', rfl, hA, hB, hC⟩ := nest_beads hR
  obtain ⟨r0, rA, rB, rC⟩ := d.run hA hB hC hr
  have low : ∀ {W : List γ} {k : ℕ} {z : Bool → List Bool} {R : List (γ × (ℤ → Bool))},
      MinRow W k z → R.map Prod.fst = W → Run T R → ∀ t u v, k + df u v ≤ cost u (row R t) v := by
    intro W k z R h e r t u v
    have := h.low (snap R t) (by rw [snap_fst, e]) (r.fair t) u v
    rwa [snap_snd] at this
  have lA := fun t => low gA.min hA rA t (x₁ t) (x₂ t)
  have lB := fun t => low gB.min hB rB t (x₅ t) (x₆ t)
  have lC := fun t => low gC.min hC rC t (x₆ t) (x₇ t)
  have l0 := fun t => low (base_minRow d.ab) rfl r0 t (U t) (V t)
  have s0 := fun t => cost_shift hT r0.sig hU hV t
  have u0 := fun t => (base_minRow d.ab).uniq (snap _ t) (snap_fst _ t) (r0.fair t) (U t)
  have total : ∀ t, cost (U t) (row (nest (a, x₁) (a, x₂) (a, x₃) (a, x₄) (a, x₅) (a, x₆) (b, x₇)
      (b, x₈) (a, x₉) (a, x₀) A' B' C') t) (V t) + df (x₁ t) (x₂ t) + df (x₅ t) (x₆ t) +
      df (x₆ t) (x₇ t) = cost (U t) (row [(a, x₁), (a, x₂), (a, x₃), (a, x₄), (a, x₅), (a, x₆),
        (b, x₇), (b, x₈), (a, x₉), (a, x₀)] t) (V t) + cost (x₁ t) (row A' t) (x₂ t) +
        cost (x₅ t) (row B' t) (x₆ t) + cost (x₆ t) (row C' t) (x₇ t) := fun t => by
    rw [row, nest_map]
    exact cost_nest (U t) (V t) (x₁ t) (x₂ t) (x₃ t) (x₄ t) (x₅ t) (x₆ t) (x₇ t) (x₈ t) (x₉ t)
      (x₀ t) (row A' t) (row B' t) (row C' t)
  have ends : ∀ t, cost (x₁ t) [x₂ t, x₃ t, x₄ t, x₅ t, x₆ t, x₇ t, x₈ t, x₉ t] (x₀ t) ≤
      cost (U t) (row [(a, x₁), (a, x₂), (a, x₃), (a, x₄), (a, x₅), (a, x₆), (b, x₇), (b, x₈),
        (a, x₉), (a, x₀)] t) (V t) := fun t => by
    have := cost_ends (U t) (V t) (x₁ t) (x₂ t) (x₃ t) (x₄ t) (x₅ t) (x₆ t) (x₇ t) (x₈ t) (x₉ t)
      (x₀ t)
    simp only [row, List.map_cons, List.map_nil]
    omega
  have uq : ∀ t, U t = V t → cost (U t) (row [(a, x₁), (a, x₂), (a, x₃), (a, x₄), (a, x₅), (a, x₆),
      (b, x₇), (b, x₈), (a, x₉), (a, x₀)] t) (V t) = 2 →
      x₁ t = U t ∧ x₅ t = (!U t) ∧ x₆ t = (!U t) := fun t e h => by
    have := u0 t (by rw [snap_snd]; rw [← e] at h; exact h)
    simp only [snap, List.map_cons, List.map_nil, baseMin, List.cons.injEq] at this
    exact ⟨this.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
  have sg : ∀ i ∈ [x₁, x₂, x₅, x₆, x₇], Signal T i := by
    intro i hi
    have := r0.sig
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp only [this]
  have par := fun t => cost_parity (U t) (row [(a, x₁), (a, x₂), (a, x₃), (a, x₄), (a, x₅), (a, x₆),
      (b, x₇), (b, x₈), (a, x₉), (a, x₀)] t) (V t)
  rcases base_blocked hT d.ab r0 with hg | hg | hg
  · obtain ⟨t, ht⟩ := gA.step hk hα hT hA rA hU hV (sg x₁ (by simp)) (sg x₂ (by simp)) s0 l0 par
      (fun t e => (hg t e).trans (ends t)) (fun u => u) (fun t e h => (uq t e h).1)
    refine ⟨t, ?_⟩
    have := total t; have := lB t; have := lC t
    rcases ht with ⟨e, h⟩ | ⟨e, h⟩
    · exact .inl ⟨e, by omega⟩
    · exact .inr ⟨e, by omega⟩
  · obtain ⟨t, ht⟩ := gB.step hk hα hT hB rB hU hV (sg x₅ (by simp)) (sg x₆ (by simp)) s0 l0 par
      (fun t e => (hg t e).trans (ends t)) (fun u => !u) (fun t e h => (uq t e h).2.1)
    refine ⟨t, ?_⟩
    have := total t; have := lA t; have := lC t
    rcases ht with ⟨e, h⟩ | ⟨e, h⟩
    · exact .inl ⟨e, by omega⟩
    · exact .inr ⟨e, by omega⟩
  · obtain ⟨t, ht⟩ := gC.step hk hα hT hC rC hU hV (sg x₆ (by simp)) (sg x₇ (by simp)) s0 l0 par
      (fun t e => (hg t e).trans (ends t)) (fun u => !u) (fun t e h => (uq t e h).2.2)
    refine ⟨t, ?_⟩
    have := total t; have := lA t; have := lB t
    rcases ht with ⟨e, h⟩ | ⟨e, h⟩
    · exact .inl ⟨e, by omega⟩
    · exact .inr ⟨e, by omega⟩

end NecklaceCuts
