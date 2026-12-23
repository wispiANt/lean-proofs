module

public import NCK.Cost
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Push

@[expose] public section

/-! Abstract blocks: rows, runs, levels, and the step inside one blocked gap. -/

namespace NecklaceCuts

set_option linter.unusedSectionVars false

variable {γ : Type*} [DecidableEq γ]

/-- A coloured row is fair if both letters occur equally often in each colour. -/
def Fair (P : List (γ × Bool)) : Prop :=
  ∀ c, P.countP (fun b => b.1 = c ∧ b.2 = true) = P.countP (fun b => b.1 = c ∧ b.2 = false)

theorem Fair.perm {P Q : List (γ × Bool)} (h : Fair P) (e : P.Perm Q) : Fair Q := fun c => by
  rw [← e.countP_eq, ← e.countP_eq]; exact h c

theorem Fair.split {P Q : List (γ × Bool)} (h : Fair (P ++ Q))
    (d : ∀ x ∈ P, ∀ y ∈ Q, x.1 ≠ y.1) : Fair P ∧ Fair Q := by
  constructor
  · intro c
    by_cases hc : ∃ x ∈ P, x.1 = c
    · obtain ⟨x, hx, rfl⟩ := hc
      have h1 := h x.1
      have h2 : ∀ v : Bool, Q.countP (fun b => b.1 = x.1 ∧ b.2 = v) = 0 := fun v =>
        List.countP_eq_zero.2 fun y hy => by simpa using fun e => absurd e.symm (d x hx y hy)
      simpa only [List.countP_append, h2, Nat.add_zero] using h1
    · have h2 : ∀ v : Bool, P.countP (fun b => b.1 = c ∧ b.2 = v) = 0 := fun v =>
        List.countP_eq_zero.2 fun y hy => by simpa using fun e => absurd ⟨y, hy, e⟩ hc
      rw [h2, h2]
  · intro c
    by_cases hc : ∃ x ∈ Q, x.1 = c
    · obtain ⟨x, hx, rfl⟩ := hc
      have h1 := h x.1
      have h2 : ∀ v : Bool, P.countP (fun b => b.1 = x.1 ∧ b.2 = v) = 0 := fun v =>
        List.countP_eq_zero.2 fun y hy => by simpa using fun e => absurd e (d y hy x hx)
      simpa only [List.countP_append, h2, Nat.zero_add] using h1
    · have h2 : ∀ v : Bool, Q.countP (fun b => b.1 = c ∧ b.2 = v) = 0 := fun v =>
        List.countP_eq_zero.2 fun y hy => by simpa using fun e => absurd ⟨y, hy, e⟩ hc
      rw [h2, h2]

/-- The coloured row at time `t` of a list of beads, each given by its colour and its letters. -/
def snap (R : List (γ × (ℤ → Bool))) (t : ℤ) : List (γ × Bool) := R.map fun b => (b.1, b.2 t)

/-- The letters at time `t`. -/
def row (R : List (γ × (ℤ → Bool))) (t : ℤ) : List Bool := R.map fun b => b.2 t

theorem snap_snd (R : List (γ × (ℤ → Bool))) (t : ℤ) : (snap R t).map Prod.snd = row R t := by
  simp [snap, row]

theorem snap_fst (R : List (γ × (ℤ → Bool))) (t : ℤ) :
    (snap R t).map Prod.fst = R.map Prod.fst := by simp [snap]

theorem row_append (R S : List (γ × (ℤ → Bool))) (t : ℤ) : row (R ++ S) t = row R t ++ row S t := by
  simp [row]

/-- Every row is fair and a step changes at most two beads. For positive half period `T`,
each bead changes once in any `T` consecutive steps. -/
structure Run (T : ℤ) (R : List (γ × (ℤ → Bool))) : Prop where
  fair : ∀ t, Fair (snap R t)
  sig : ∀ b ∈ R, Signal T b.2
  step : ∀ t, R.countP (fun b => b.2 t ≠ b.2 (t + 1)) ≤ 2

theorem Run.perm {T : ℤ} {R S : List (γ × (ℤ → Bool))} (h : Run T R) (e : R.Perm S) : Run T S where
  fair t := (h.fair t).perm (e.map _)
  sig b hb := h.sig b (e.mem_iff.2 hb)
  step t := by rw [← e.countP_eq]; exact h.step t

theorem Run.split {T : ℤ} {R S : List (γ × (ℤ → Bool))} (h : Run T (R ++ S))
    (d : ∀ x ∈ R, ∀ y ∈ S, x.1 ≠ y.1) : Run T R ∧ Run T S := by
  have key := fun t => Fair.split (P := snap R t) (Q := snap S t)
    (by simpa [snap] using h.fair t) (by
      intro x hx y hy
      simp only [snap, List.mem_map] at hx hy
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      exact d x hx y hy)
  have st := h.step
  simp only [List.countP_append] at st
  exact ⟨⟨fun t => (key t).1, fun b hb => h.sig b (List.mem_append_left _ hb),
    fun t => le_trans (Nat.le_add_right _ _) (st t)⟩,
    ⟨fun t => (key t).2, fun b hb => h.sig b (List.mem_append_right _ hb),
    fun t => le_trans (Nat.le_add_left _ _) (st t)⟩⟩

theorem row_shift {T : ℤ} (hT : 0 < T) {R : List (γ × (ℤ → Bool))} (h : ∀ b ∈ R, Signal T b.2)
    (t : ℤ) : row R (t + T) = (row R t).map (!·) := by
  simp only [row, List.map_map]
  exact List.map_congr_left fun b hb => (h b hb).anti hT t

theorem cost_shift {T : ℤ} (hT : 0 < T) {R : List (γ × (ℤ → Bool))} (h : ∀ b ∈ R, Signal T b.2)
    {u v : ℤ → Bool} (hu : Signal T u) (hv : Signal T v) (t : ℤ) :
    cost (u (t + T)) (row R (t + T)) (v (t + T)) = cost (u t) (row R t) (v t) := by
  rw [row_shift hT h, hu.anti hT, hv.anti hT, cost_not]

/-- The word is nonempty and fair rows cost at least `k + df u v`. With both boundaries
equal to `u`, cost `k` forces the row `z u`. -/
structure MinRow (W : List γ) (k : ℕ) (z : Bool → List Bool) : Prop where
  ne : W ≠ []
  low : ∀ P : List (γ × Bool), P.map Prod.fst = W → Fair P → ∀ u v,
    k + df u v ≤ cost u (P.map Prod.snd) v
  uniq : ∀ P : List (γ × Bool), P.map Prod.fst = W → Fair P → ∀ u,
    cost u (P.map Prod.snd) u = k → P.map Prod.snd = z u

/-- Property (c): each run is expensive at some time, whatever the two boundary signals. -/
def Costly (W : List γ) (k α β : ℕ) : Prop :=
  ∀ T : ℤ, 0 < T → ∀ R : List (γ × (ℤ → Bool)), R.map Prod.fst = W → Run T R →
    ∀ u v : ℤ → Bool, Signal T u → Signal T v →
      ∃ t, (u t = v t ∧ k + α ≤ cost (u t) (row R t) (v t)) ∨
        (u t ≠ v t ∧ k + 1 + β ≤ cost (u t) (row R t) (v t))

theorem map_fst_disj {σ : Type*} {A B : List (γ × σ)} {W W' : List γ} (hA : A.map Prod.fst = W)
    (hB : B.map Prod.fst = W') (d : ∀ x ∈ W, ∀ y ∈ W', x ≠ y) :
    ∀ x ∈ A, ∀ y ∈ B, x.1 ≠ y.1 := by
  subst hA hB
  exact fun x hx y hy => d _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)

theorem MinRow.append {W W' : List γ} {k k' : ℕ} {z z' : Bool → List Bool} (h : MinRow W k z)
    (h' : MinRow W' k' z') (d : ∀ x ∈ W, ∀ y ∈ W', x ≠ y) :
    MinRow (W ++ W') (k + k') fun u => z u ++ z' u := by
  have key : ∀ P : List (γ × Bool), P.map Prod.fst = W ++ W' → Fair P → ∃ A B w, P = A ++ B ∧
      A.map Prod.fst = W ∧ B.map Prod.fst = W' ∧ Fair A ∧ Fair B ∧ ∀ u v,
      cost u (P.map Prod.snd) v = cost u (A.map Prod.snd) w + cost w (B.map Prod.snd) v := by
    intro P hP hf
    obtain ⟨A, B, rfl, hA, hB⟩ := List.map_eq_append_iff.1 hP
    have hAn : A.map Prod.snd ≠ [] := by
      have := h.ne; rw [← hA] at this; simpa using this
    have hs := hf.split (map_fst_disj hA hB d)
    exact ⟨A, B, _, rfl, hA, hB, hs.1, hs.2, fun u v => by
      rw [List.map_append, cost_append _ _ _ hAn]⟩
  refine ⟨by simp [h.ne], fun P hP hf u v => ?_, fun P hP hf u e => ?_⟩
  · obtain ⟨A, B, w, rfl, hA, hB, fA, fB, hc⟩ := key P hP hf
    have h1 := h.low A hA fA u w
    have h2 := h'.low B hB fB w v
    have h3 : df u v ≤ df u w + df w v := by cases u <;> cases v <;> cases w <;> decide
    rw [hc]; omega
  · obtain ⟨A, B, w, rfl, hA, hB, fA, fB, hc⟩ := key P hP hf
    have h1 := h.low A hA fA u w
    have h2 := h'.low B hB fB w u
    rw [hc] at e
    obtain rfl : u = w := df_eq (by omega)
    rw [df_self] at h1 h2
    rw [List.map_append, h.uniq A hA fA u (by omega), h'.uniq B hB fB u (by omega)]

/-- If a block is in its minimum row on both sides of a time, it is so at that time. -/
theorem mid {T : ℤ} (hT : 0 < T) {R : List (γ × (ℤ → Bool))} {W : List γ} {k : ℕ}
    {z : Bool → List Bool} (hR : R.map Prod.fst = W) (h : Run T R) (hz : MinRow W k z)
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c < a + T) (w : Bool)
    (ha : cost w (row R a) w = k) (hc' : cost w (row R c) w = k) : cost w (row R b) w = k := by
  have key : ∀ t, cost w (row R t) w = k → row R t = z w := fun t ht => by
    have := hz.uniq (snap R t) (by rw [snap_fst, hR]) (h.fair t) w
    rw [snap_snd] at this
    exact this ht
  have e : row R a = row R c := by rw [key a ha, key c hc']
  have : row R b = row R a := by
    simp only [row] at e ⊢
    refine List.map_congr_left fun x hx => ?_
    exact (h.sig x hx).const hT hab hbc hc (List.map_inj_left.1 e x hx)
  rw [this, ha]

/-- Arithmetic of the case analysis, at a time when the two outer signals differ. -/
theorem arith_odd {k α β C S x y y' dx dy dy' d m : ℕ} (hk : k % 2 = 0) (hx : k + dx ≤ x)
    (hy : k + dy ≤ y) (hy' : k + dy' ≤ y') (hd : d ≤ dx + dy + dy')
    (hd2 : (dx + dy + dy') % 2 = d) (hS : S = x + (y + y')) (hC : 3 ≤ C) (hCp : C % 2 = 1)
    (hC4 : d = 1 → 4 ≤ C) (hm1 : m ≤ α) (hm2 : m ≤ β + 2) (hcon : C + S < 3 * k + 3 + m + d)
    (h : (dx = 0 ∧ k + α ≤ x) ∨ (dx = 1 ∧ k + 1 + β ≤ x)) : False := by
  subst hS
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · omega
  · have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> omega

/-- Arithmetic of the case analysis, at a time when the two outer signals agree. -/
theorem arith_even {k α β C S x y y' dx dy dy' d m : ℕ} (hk : k % 2 = 0) (hx : k + dx ≤ x)
    (hy : k + dy ≤ y) (hy' : k + dy' ≤ y') (py : y % 2 = dy) (py' : y' % 2 = dy')
    (hd : d ≤ dx + dy + dy')
    (hd2 : (dx + dy + dy') % 2 = d) (hS : S = x + (y + y')) (hC : 2 ≤ C) (hCp : C % 2 = 0)
    (hC4 : d = 1 → 4 ≤ C) (hm1 : m ≤ α) (hm2 : m ≤ β) (hcon : C + S < 3 * k + 2 + (m + 2) + d)
    (h : (dx = 0 ∧ k + α ≤ x) ∨ (dx = 1 ∧ k + 1 + β ≤ x)) :
    C = 2 ∧ dx = 0 ∧ dy = 0 ∧ dy' = 0 ∧ y = k ∧ y' = k ∧ k + α ≤ x := by
  subst hS
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hd0 : d = 0 := by
      rcases hd' with rfl | rfl
      · rfl
      · have := hC4 rfl; omega
    subst hd0
    have c2 : C = 2 := by omega
    have : dy = 0 := by omega
    have : dy' = 0 := by omega
    have : y = k := by omega
    have : y' = k := by omega
    exact ⟨c2, rfl, ‹_›, ‹_›, ‹_›, ‹_›, h⟩
  · exfalso
    rcases hd' with rfl | rfl <;> omega

/-- The step inside one blocked gap, with three blocks between the signals `p` and `q`.
`C` is the cost of the remaining beads, the gap being counted as `df p q`.
That a block cannot be in its minimum row on both sides of its own expensive time was used before by
the trureturing library (Apache-2.0, commit `cbd74b3b`) for its bound `k + 3`. -/
theorem gap_step {T : ℤ} (hT : 0 < T) {W₁ W₂ W₃ : List γ} {k α β : ℕ}
    {z₁ z₂ z₃ : Bool → List Bool} (hk : k % 2 = 0) (hα : 2 ≤ α)
    (h₁ : MinRow W₁ k z₁) (h₂ : MinRow W₂ k z₂) (h₃ : MinRow W₃ k z₃)
    (g₁ : Costly W₁ k α β) (g₂ : Costly W₂ k α β) (g₃ : Costly W₃ k α β)
    {R₁ R₂ R₃ : List (γ × (ℤ → Bool))} (e₁ : R₁.map Prod.fst = W₁) (e₂ : R₂.map Prod.fst = W₂)
    (e₃ : R₃.map Prod.fst = W₃) (r₁ : Run T R₁) (r₂ : Run T R₂) (r₃ : Run T R₃)
    {U V p q : ℤ → Bool} (hU : Signal T U) (hV : Signal T V) (hp : Signal T p) (hq : Signal T q)
    {C : ℤ → ℕ} (hC : ∀ t, C (t + T) = C t) (hC2 : ∀ t, 2 + df (U t) (V t) ≤ C t)
    (hCp : ∀ t, C t % 2 = df (U t) (V t)) (hC4 : ∀ t, p t ≠ q t → 4 ≤ C t)
    (φ : Bool → Bool) (hφ : ∀ t, U t = V t → C t = 2 → p t = φ (U t)) :
    ∃ t, (U t = V t ∧ 3 * k + 2 + (min α β + 2) + df (p t) (q t) ≤
        C t + cost (p t) (row (R₁ ++ (R₂ ++ R₃)) t) (q t)) ∨
      (U t ≠ V t ∧ 3 * k + 3 + min α (β + 2) + df (p t) (q t) ≤
        C t + cost (p t) (row (R₁ ++ (R₂ ++ R₃)) t) (q t)) := by
  have n₁ : R₁ ≠ [] := by have := h₁.ne; rw [← e₁] at this; simpa using this
  have n₂ : R₂ ≠ [] := by have := h₂.ne; rw [← e₂] at this; simpa using this
  obtain ⟨S₁, b₁, rfl⟩ : ∃ l0 w, R₁ = l0 ++ [w] := ⟨_, _, (List.dropLast_append_getLast n₁).symm⟩
  obtain ⟨S₂, b₂, rfl⟩ : ∃ l0 w, R₂ = l0 ++ [w] := ⟨_, _, (List.dropLast_append_getLast n₂).symm⟩
  have s₁ : Signal T b₁.2 := r₁.sig _ (by simp)
  have s₂ : Signal T b₂.2 := r₂.sig _ (by simp)
  generalize hw₁ : b₁.2 = w₁ at s₁
  generalize hw₂ : b₂.2 = w₂ at s₂
  have hsum : ∀ t, cost (p t) (row ((S₁ ++ [b₁]) ++ ((S₂ ++ [b₂]) ++ R₃)) t) (q t) =
      cost (p t) (row (S₁ ++ [b₁]) t) (w₁ t) + (cost (w₁ t) (row (S₂ ++ [b₂]) t) (w₂ t) +
        cost (w₂ t) (row R₃ t) (q t)) := by
    intro t
    rw [row_append, cost_append _ _ _ (by simp [row]), row_append (S₂ ++ [b₂]),
      cost_append _ _ _ (by simp [row])]
    simp [row, hw₁, hw₂]
  simp only [hsum]
  generalize S₁ ++ [b₁] = R₁ at *
  generalize S₂ ++ [b₂] = R₂ at *
  -- lower bounds and parities
  have low : ∀ {W : List γ} {z : Bool → List Bool} {R : List (γ × (ℤ → Bool))},
      MinRow W k z → R.map Prod.fst = W → Run T R → ∀ t u v, k + df u v ≤ cost u (row R t) v := by
    intro W z R h e r t u v
    have := h.low (snap R t) (by rw [snap_fst, e]) (r.fair t) u v
    rwa [snap_snd] at this
  have l₁ := fun t => low h₁ e₁ r₁ t (p t) (w₁ t)
  have l₂ := fun t => low h₂ e₂ r₂ t (w₁ t) (w₂ t)
  have l₃ := fun t => low h₃ e₃ r₃ t (w₂ t) (q t)
  have p₁ := fun t => cost_parity (p t) (row R₁ t) (w₁ t)
  have p₂ := fun t => cost_parity (w₁ t) (row R₂ t) (w₂ t)
  have p₃ := fun t => cost_parity (w₂ t) (row R₃ t) (q t)
  have c₁ := cost_shift hT r₁.sig hp s₁
  have c₂ := cost_shift hT r₂.sig s₁ s₂
  have c₃ := cost_shift hT r₃.sig s₂ hq
  have dsh : ∀ {u v : ℤ → Bool}, Signal T u → Signal T v → ∀ t,
      df (u (t + T)) (v (t + T)) = df (u t) (v t) := fun hu hv t => by
    rw [hu.anti hT, hv.anti hT, df_not]
  have d₀ := dsh hU hV
  have d₁ := dsh hp s₁
  have d₂ := dsh s₁ s₂
  have d₃ := dsh s₂ hq
  have dp : ∀ t, df (p t) (q t) ≤ df (p t) (w₁ t) + df (w₁ t) (w₂ t) + df (w₂ t) (q t) ∧
      (df (p t) (w₁ t) + df (w₁ t) (w₂ t) + df (w₂ t) (q t)) % 2 = df (p t) (q t) := by
    intro t
    generalize p t = a; generalize q t = b; generalize w₁ t = c; generalize w₂ t = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  by_contra hcon
  push Not at hcon
  -- the cheap state in which the block with cost `x` is expensive
  have arith : ∀ t, ∀ x y y' : ℕ, ∀ dx dy dy' : ℕ, k + dx ≤ x → k + dy ≤ y → k + dy' ≤ y' →
      x % 2 = dx → y % 2 = dy → y' % 2 = dy' → df (p t) (q t) ≤ dx + dy + dy' →
      (dx + dy + dy') % 2 = df (p t) (q t) →
      cost (p t) (row R₁ t) (w₁ t) + (cost (w₁ t) (row R₂ t) (w₂ t) +
        cost (w₂ t) (row R₃ t) (q t)) = x + (y + y') →
      (dx = 0 ∧ k + α ≤ x) ∨ (dx = 1 ∧ k + 1 + β ≤ x) →
      df (U t) (V t) = 0 ∧ C t = 2 ∧ dx = 0 ∧ dy = 0 ∧ dy' = 0 ∧ y = k ∧ y' = k ∧ k + α ≤ x := by
    intro t x y y' dx dy dy' hx hy hy' px py py' h1 h2 h3 h4
    have a1 := hC2 t
    have a2 := hCp t
    have a3 := df_le (p t) (q t)
    have a4 : df (p t) (q t) = 1 → 4 ≤ C t := fun h => hC4 t fun e => by simp [e, df_self] at h
    obtain ⟨hc1, hc2⟩ := hcon t
    rw [h3] at hc1 hc2
    have b1 : min α β ≤ α := min_le_left _ _
    have b2 : min α β ≤ β := min_le_right _ _
    have b3 : min α (β + 2) ≤ α := min_le_left _ _
    have b4 : min α (β + 2) ≤ β + 2 := min_le_right _ _
    by_cases hUV : U t = V t
    · have a0 : df (U t) (V t) = 0 := by rw [hUV, df_self]
      rw [a0] at a1 a2
      exact ⟨a0, arith_even hk hx hy hy' py py' h1 h2 rfl a1 a2 a4 b1 b2 (hc1 hUV) h4⟩
    · rw [df_ne hUV] at a1 a2
      exact (arith_odd hk hx hy hy' h1 h2 rfl a1 a2 a4 b3 b4 (hc2 hUV) h4).elim
  obtain ⟨t₁, ht₁⟩ := g₁ T hT R₁ e₁ r₁ p w₁ hp s₁
  obtain ⟨t₂, ht₂⟩ := g₂ T hT R₂ e₂ r₂ w₁ w₂ s₁ s₂
  obtain ⟨t₃, ht₃⟩ := g₃ T hT R₃ e₃ r₃ w₂ q s₂ hq
  have conv : ∀ (u v : Bool) (x : ℕ), (u = v ∧ k + α ≤ x) ∨ (u ≠ v ∧ k + 1 + β ≤ x) →
      (df u v = 0 ∧ k + α ≤ x) ∨ (df u v = 1 ∧ k + 1 + β ≤ x) := by
    rintro u v x (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact .inl ⟨by rw [h, df_self], h'⟩
    · exact .inr ⟨df_ne h, h'⟩
  have f₁ := arith t₁ _ _ _ _ _ _ (l₁ t₁) (l₂ t₁) (l₃ t₁) (p₁ t₁) (p₂ t₁) (p₃ t₁) (dp t₁).1
    (dp t₁).2 rfl (conv _ _ _ ht₁)
  have f₂ := arith t₂ _ _ _ _ _ _ (l₂ t₂) (l₁ t₂) (l₃ t₂) (p₂ t₂) (p₁ t₂) (p₃ t₂)
    (by have := (dp t₂).1; omega) (by have := (dp t₂).2; omega) (by omega) (conv _ _ _ ht₂)
  have f₃ := arith t₃ _ _ _ _ _ _ (l₃ t₃) (l₁ t₃) (l₂ t₃) (p₃ t₃) (p₁ t₃) (p₂ t₃)
    (by have := (dp t₃).1; omega) (by have := (dp t₃).2; omega) (by omega) (conv _ _ _ ht₃)
  obtain ⟨τ, hτ⟩ := hU.normal hT
  obtain ⟨a₁, m₁, M₁, u₁, F₁⟩ := hτ (fun t => df (U t) (V t) = 0 ∧ C t = 2 ∧ df (p t) (w₁ t) = 0 ∧
    df (w₁ t) (w₂ t) = 0 ∧ df (w₂ t) (q t) = 0 ∧ cost (w₁ t) (row R₂ t) (w₂ t) = k ∧
    cost (w₂ t) (row R₃ t) (q t) = k ∧ k + α ≤ cost (p t) (row R₁ t) (w₁ t))
    (fun t => by simp only [d₀, d₁, d₂, d₃, c₁, c₂, c₃, hC]) t₁ f₁
  obtain ⟨a₂, m₂, M₂, u₂, F₂⟩ := hτ (fun t => df (U t) (V t) = 0 ∧ C t = 2 ∧
    df (w₁ t) (w₂ t) = 0 ∧ df (p t) (w₁ t) = 0 ∧ df (w₂ t) (q t) = 0 ∧
    cost (p t) (row R₁ t) (w₁ t) = k ∧
    cost (w₂ t) (row R₃ t) (q t) = k ∧ k + α ≤ cost (w₁ t) (row R₂ t) (w₂ t))
    (fun t => by simp only [d₀, d₁, d₂, d₃, c₁, c₂, c₃, hC]) t₂ f₂
  obtain ⟨a₃, m₃, M₃, u₃, F₃⟩ := hτ (fun t => df (U t) (V t) = 0 ∧ C t = 2 ∧
    df (w₂ t) (q t) = 0 ∧ df (p t) (w₁ t) = 0 ∧ df (w₁ t) (w₂ t) = 0 ∧
    cost (p t) (row R₁ t) (w₁ t) = k ∧
    cost (w₁ t) (row R₂ t) (w₂ t) = k ∧ k + α ≤ cost (w₂ t) (row R₃ t) (q t))
    (fun t => by simp only [d₀, d₁, d₂, d₃, c₁, c₂, c₃, hC]) t₃ f₃
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := F₁
  obtain ⟨y0, y1, y3, y2, y4, y5, y6, y7⟩ := F₂
  obtain ⟨v0, v1, v4, v2, v3, v5, v6, v7⟩ := F₃
  have x8 := hφ a₁ (df_eq x0) x1
  have y8 := hφ a₂ (df_eq y0) y1
  have v8 := hφ a₃ (df_eq v0) v1
  rw [u₁] at x8
  rw [u₂] at y8
  rw [u₃] at v8
  generalize φ true = w at x8 y8 v8
  rw [← df_eq x4, ← df_eq x3, ← df_eq x2, x8] at x6
  rw [← df_eq x3, ← df_eq x2, x8] at x5
  rw [← df_eq x2, x8] at x7
  rw [← df_eq y4, ← df_eq y3, ← df_eq y2, y8] at y6
  rw [← df_eq y3, ← df_eq y2, y8] at y7
  rw [← df_eq y2, y8] at y5
  rw [← df_eq v4, ← df_eq v3, ← df_eq v2, v8] at v7
  rw [← df_eq v3, ← df_eq v2, v8] at v6
  rw [← df_eq v2, v8] at v5
  rcases le_total a₁ a₂ with h12 | h12 <;> rcases le_total a₂ a₃ with h23 | h23 <;>
    rcases le_total a₁ a₃ with h13 | h13
  · have := mid hT e₂ r₂ h₂ h12 h23 (by omega) w x5 v6; omega
  · have := mid hT e₂ r₂ h₂ h12 h23 (by omega) w x5 v6; omega
  · have := mid hT e₃ r₃ h₃ h13 h23 (by omega) w x6 y6; omega
  · have := mid hT e₁ r₁ h₁ h13 h12 (by omega) w v5 y5; omega
  · have := mid hT e₁ r₁ h₁ h12 h13 (by omega) w y5 v5; omega
  · have := mid hT e₃ r₃ h₃ h23 h13 (by omega) w y6 x6; omega
  · have := mid hT e₂ r₂ h₂ h23 h12 (by omega) w v6 x5; omega
  · have := mid hT e₂ r₂ h₂ h23 h12 (by omega) w v6 x5; omega

end NecklaceCuts
