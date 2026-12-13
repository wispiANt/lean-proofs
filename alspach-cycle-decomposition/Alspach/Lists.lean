module

public import Alspach.Bridge

@[expose] public section

/-!
# Lists of cycle lengths, and "equivalent on S"

* `IsAdmissible n M`: `3 ≤ m ≤ n` and `ΣM = n ⌊(n-1)/2⌋` (Bryant-Horsley 2010 §1; `(M)*` form);
* `nu i M`: the number of `i`s in `M`;
* `IsAncestor n M`: the six conditions before Asym Theorem 4.1 (p. 1269), verbatim with integer
  inequalities written without truncated subtraction (`2ν₄ ≤ n - 6` as `2ν₄ + 6 ≤ n`);
* `Larger M' M`: the order of Asym Theorem 4.1's proof (lists written non-increasing);
* `KeepsOn S P P'` (the last clause of Asym Lemma 2.1: a vertex of `S` in a `k`-cycle of `P` is in a
  `k`-cycle of `P'`);
* `EquivOn S P P'`: V §5.1's "equivalent on `S`" for cycle packings: the cycles meeting `S` can
  be listed as `G₁, ..., G_t` and `G'₁, ..., G'_t` with `Gᵢ ≅ G'ᵢ` (same length), the same
  vertices of `S`, and the same edges with both ends in `S` (`CycAgreeOn`). It implies `KeepsOn`
  both ways (`EquivOn.keepsOn`) and is stronger. `EquivOff U = EquivOn Uᶜ`.
  Even-order packings with a 1-factor are not modelled.
All list predicates are `Decidable`.
-/

namespace Alspach

/-- `M` is `n`-admissible (the `(M)*` form: sum `n ⌊(n-1)/2⌋`). -/
def IsAdmissible (n : ℕ) (M : List ℕ) : Prop :=
  (∀ m ∈ M, 3 ≤ m ∧ m ≤ n) ∧ M.sum = n * ((n - 1) / 2)

instance (n : ℕ) (M : List ℕ) : Decidable (IsAdmissible n M) :=
  decidable_of_iff ((∀ m ∈ M, 3 ≤ m ∧ m ≤ n) ∧ M.sum = n * ((n - 1) / 2)) Iff.rfl

/-- `ν_i(M)`. -/
def nu (i : ℕ) (M : List ℕ) : ℕ := M.count i

/-- `ν₆(M) + ν₇(M) + ... + ν_{n-1}(M)`. -/
def nuMid (n : ℕ) (M : List ℕ) : ℕ := M.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n))

/-- `M` is an `n`-ancestor list (Asym p. 1269, conditions (1)-(6)). -/
def IsAncestor (n : ℕ) (M : List ℕ) : Prop :=
  IsAdmissible n M ∧
  nuMid n M ≤ 1 ∧
  (3 ≤ nu 5 M → 2 * nu 4 M + 6 ≤ n) ∧
  (2 ≤ nu 5 M → 3 * nu 3 M + 10 ≤ n) ∧
  (1 ≤ nu 4 M → 1 ≤ nu 5 M → 3 * nu 3 M + 9 ≤ n) ∧
  (1 ≤ nu (n - 2) M + nu (n - 1) M → nu 4 M = 0 ∧ nu 5 M = 0) ∧
  (1 ≤ nu (n - 4) M + nu (n - 3) M → nu 5 M = 0)

instance (n : ℕ) (M : List ℕ) : Decidable (IsAncestor n M) := by
  unfold IsAncestor; infer_instance

/-- Asym Theorem 4.1's order on non-increasing lists: more entries, or equally many and
lexicographically larger. -/
def Larger (M' M : List ℕ) : Prop :=
  M.length < M'.length ∨ (M.length = M'.length ∧ M < M')

instance (M' M : List ℕ) : Decidable (Larger M' M) := by
  unfold Larger; infer_instance

/-! ## Equivalent on `S` (V §5.1) -/

variable {V : Type*} [DecidableEq V]

/-- `w` lies in a `k`-cycle of `P`. -/
def InCycle (P : List (List V)) (w : V) (k : ℕ) : Prop := ∃ c ∈ P, c.length = k ∧ w ∈ c

/-- Every vertex of `S` that lies in a `k`-cycle of `P` lies in a `k`-cycle of `P'`
(the last clause of Asym Lemma 2.1, with `S = V \ {α, β}`). -/
def KeepsOn (S : Set V) (P P' : List (List V)) : Prop :=
  ∀ w ∈ S, ∀ k, InCycle P w k → InCycle P' w k

/-- One matched pair of V §5.1: cycles `c`, `c'` are isomorphic (same length), contain the same
vertices of `S`, and have the same edges `xy` with `x ≠ y` both in `S`. -/
def CycAgreeOn (S : Set V) (c c' : List V) : Prop :=
  c.length = c'.length ∧ (∀ x ∈ S, x ∈ c ↔ x ∈ c') ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (s(x, y) ∈ cycleEdges c ↔ s(x, y) ∈ cycleEdges c')

open Classical in
/-- The cycles of `P` that meet `S`, in their order in `P`. -/
noncomputable def meeting (S : Set V) (P : List (List V)) : List (List V) :=
  P.filter (fun c => decide (∃ x ∈ c, x ∈ S))

/-- V §5.1: `P` and `P'` are equivalent on `S`. The cycles of `P` meeting `S` and those of `P'`
meeting `S` can be written `G₁, ..., G_t` and `G'₁, ..., G'_t` (orders `Q`, `Q'` of the two
lists) with `CycAgreeOn S Gᵢ G'ᵢ` for every `i`. -/
def EquivOn (S : Set V) (P P' : List (List V)) : Prop :=
  ∃ Q Q' : List (List V), Q.Perm (meeting S P) ∧ Q'.Perm (meeting S P') ∧
    List.Forall₂ (CycAgreeOn S) Q Q'

/-- Equivalent off `U`. -/
abbrev EquivOff (U : Set V) (P P' : List (List V)) : Prop := EquivOn Uᶜ P P'

variable {S T : Set V} {P P' P'' Q : List (List V)}

theorem mem_meeting {c : List V} : c ∈ meeting S P ↔ c ∈ P ∧ ∃ x ∈ c, x ∈ S := by
  unfold meeting
  simp [List.mem_filter]

theorem meeting_append : meeting S (P ++ Q) = meeting S P ++ meeting S Q := by
  unfold meeting
  rw [List.filter_append]

theorem inCycle_append {w : V} {k : ℕ} :
    InCycle (P ++ Q) w k ↔ InCycle P w k ∨ InCycle Q w k := by
  simp only [InCycle, List.mem_append]
  constructor
  · rintro ⟨c, hc | hc, h⟩
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨c, hc, h⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, Or.inl hc, h⟩
    · exact ⟨c, Or.inr hc, h⟩

/-! ### `KeepsOn` -/

theorem KeepsOn.refl : KeepsOn S P P := fun _ _ _ h => h

theorem KeepsOn.trans (h1 : KeepsOn S P P') (h2 : KeepsOn S P' P'') : KeepsOn S P P'' :=
  fun w hw k h => h2 w hw k (h1 w hw k h)

theorem KeepsOn.mono (h : KeepsOn S P P') (hTS : T ⊆ S) : KeepsOn T P P' :=
  fun w hw k => h w (hTS hw) k

theorem KeepsOn.append_right (h : KeepsOn S P P') : KeepsOn S (P ++ Q) (P' ++ Q) := by
  intro w hw k hk
  rcases inCycle_append.1 hk with hk | hk
  · exact inCycle_append.2 (Or.inl (h w hw k hk))
  · exact inCycle_append.2 (Or.inr hk)

/-! ### `CycAgreeOn` -/

theorem CycAgreeOn.refl (c : List V) : CycAgreeOn S c c :=
  ⟨rfl, fun _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩

theorem CycAgreeOn.symm {c c' : List V} (h : CycAgreeOn S c c') : CycAgreeOn S c' c :=
  ⟨h.1.symm, fun x hx => (h.2.1 x hx).symm, fun x hx y hy hxy => (h.2.2 x hx y hy hxy).symm⟩

theorem CycAgreeOn.trans {c c' c'' : List V} (h1 : CycAgreeOn S c c')
    (h2 : CycAgreeOn S c' c'') : CycAgreeOn S c c'' :=
  ⟨h1.1.trans h2.1, fun x hx => (h1.2.1 x hx).trans (h2.2.1 x hx),
    fun x hx y hy hxy => (h1.2.2 x hx y hy hxy).trans (h2.2.2 x hx y hy hxy)⟩

theorem CycAgreeOn.mono {c c' : List V} (h : CycAgreeOn S c c') (hTS : T ⊆ S) :
    CycAgreeOn T c c' :=
  ⟨h.1, fun x hx => h.2.1 x (hTS hx), fun x hx y hy => h.2.2 x (hTS hx) y (hTS hy)⟩

theorem CycAgreeOn.meets_iff {c c' : List V} (h : CycAgreeOn S c c') :
    (∃ x ∈ c, x ∈ S) ↔ ∃ x ∈ c', x ∈ S :=
  ⟨fun ⟨x, hx, hxS⟩ => ⟨x, (h.2.1 x hxS).1 hx, hxS⟩,
    fun ⟨x, hx, hxS⟩ => ⟨x, (h.2.1 x hxS).2 hx, hxS⟩⟩

/-! ### `Forall₂` helpers -/

section Forall2

variable {α : Type*} {R : α → α → Prop}

theorem forall₂_symm' (hR : ∀ a b, R a b → R b a) {l l' : List α} (h : List.Forall₂ R l l') :
    List.Forall₂ R l' l := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hR _ _ hab) ih

theorem forall₂_trans' (hR : ∀ a b c, R a b → R b c → R a c) {l₁ l₂ l₃ : List α}
    (h12 : List.Forall₂ R l₁ l₂) (h23 : List.Forall₂ R l₂ l₃) : List.Forall₂ R l₁ l₃ := by
  induction h12 generalizing l₃ with
  | nil => cases h23; exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h23 with
    | cons hbc h' => exact List.Forall₂.cons (hR _ _ _ hab hbc) (ih h')

theorem forall₂_append' {l₁ l₂ l₃ l₄ : List α} (h12 : List.Forall₂ R l₁ l₂)
    (h34 : List.Forall₂ R l₃ l₄) : List.Forall₂ R (l₁ ++ l₃) (l₂ ++ l₄) := by
  induction h12 with
  | nil => exact h34
  | cons hab _ ih => exact List.Forall₂.cons hab ih

theorem forall₂_filter' {p : α → Bool} (hp : ∀ a b, R a b → p a = p b) {l l' : List α}
    (h : List.Forall₂ R l l') : List.Forall₂ R (l.filter p) (l'.filter p) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b _ _ hab _ ih =>
    rw [List.filter_cons, List.filter_cons, hp _ _ hab]
    by_cases hb : p b = true
    · rw [if_pos hb, if_pos hb]; exact List.Forall₂.cons hab ih
    · rw [if_neg hb, if_neg hb]; exact ih

theorem forall₂_exists_mem {l l' : List α} (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) :
    ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at ha
  | @cons a' b' _ _ hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b', by simp, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

end Forall2

/-! ### `EquivOn` -/

theorem EquivOn.refl : EquivOn S P P :=
  ⟨meeting S P, meeting S P, List.Perm.refl _, List.Perm.refl _,
    List.forall₂_same.2 fun c _ => CycAgreeOn.refl c⟩

theorem EquivOn.symm (h : EquivOn S P P') : EquivOn S P' P := by
  obtain ⟨Q, Q', h1, h2, hF⟩ := h
  exact ⟨Q', Q, h2, h1, forall₂_symm' (fun _ _ h => h.symm) hF⟩

theorem EquivOn.trans (h1 : EquivOn S P P') (h2 : EquivOn S P' P'') : EquivOn S P P'' := by
  obtain ⟨Q1, Q1', hp1, hp1', F1⟩ := h1
  obtain ⟨Q2, Q2', hp2, hp2', F2⟩ := h2
  obtain ⟨m, Fm, hm⟩ := List.perm_comp_forall₂ (hp1'.trans hp2.symm) F2
  exact ⟨Q1, m, hp1, hm.trans hp2', forall₂_trans' (fun _ _ _ h h' => h.trans h') F1 Fm⟩

open Classical in
theorem meeting_mono (hTS : T ⊆ S) (P : List (List V)) :
    meeting T P = (meeting S P).filter (fun c => decide (∃ x ∈ c, x ∈ T)) := by
  unfold meeting
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases h : ∃ x ∈ c, x ∈ T
  · have h' : ∃ x ∈ c, x ∈ S := by
      obtain ⟨x, hx, hxT⟩ := h
      exact ⟨x, hx, hTS hxT⟩
    simp [h, h']
  · simp [h]

theorem EquivOn.mono (h : EquivOn S P P') (hTS : T ⊆ S) : EquivOn T P P' := by
  classical
  obtain ⟨Q, Q', h1, h2, hF⟩ := h
  refine ⟨Q.filter (fun c => decide (∃ x ∈ c, x ∈ T)),
    Q'.filter (fun c => decide (∃ x ∈ c, x ∈ T)), ?_, ?_, ?_⟩
  · rw [meeting_mono hTS]; exact h1.filter _
  · rw [meeting_mono hTS]; exact h2.filter _
  · refine (forall₂_filter' ?_ hF).imp fun _ _ h => h.mono hTS
    intro a b hab
    exact decide_eq_decide.2 (hab.mono hTS).meets_iff

theorem EquivOn.append_right (h : EquivOn S P P') : EquivOn S (P ++ Q) (P' ++ Q) := by
  obtain ⟨Q1, Q1', h1, h2, hF⟩ := h
  refine ⟨Q1 ++ meeting S Q, Q1' ++ meeting S Q, ?_, ?_, ?_⟩
  · rw [meeting_append]; exact h1.append_right _
  · rw [meeting_append]; exact h2.append_right _
  · exact forall₂_append' hF (List.forall₂_same.2 fun c _ => CycAgreeOn.refl c)

/-- Equivalence on `S` implies `KeepsOn`: a vertex of `S` in a `k`-cycle of `P` is in a
`k`-cycle of `P'`. -/
theorem EquivOn.keepsOn (h : EquivOn S P P') : KeepsOn S P P' := by
  obtain ⟨Q, Q', h1, h2, hF⟩ := h
  rintro w hw k ⟨c, hc, hlen, hwc⟩
  have hcQ : c ∈ Q := h1.mem_iff.2 (mem_meeting.2 ⟨hc, w, hwc, hw⟩)
  obtain ⟨c', hc', hA⟩ := forall₂_exists_mem hF hcQ
  exact ⟨c', (mem_meeting.1 (h2.mem_iff.1 hc')).1, hA.1.symm.trans hlen, (hA.2.1 w hw).1 hwc⟩

/-- Replacing every cycle by one that agrees with it on `S` keeps the packing equivalent on
`S`. -/
theorem equivOn_map {g : List V → List V} (h : ∀ c ∈ P, CycAgreeOn S c (g c)) :
    EquivOn S P (P.map g) := by
  have hm : meeting S (P.map g) = (meeting S P).map g := by
    unfold meeting
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro c hc
    simp only [Function.comp_apply]
    exact decide_eq_decide.2 (h c hc).meets_iff.symm
  refine ⟨meeting S P, (meeting S P).map g, List.Perm.refl _, by rw [hm], ?_⟩
  exact List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun c hc => h c (mem_meeting.1 hc).1)

end Alspach
