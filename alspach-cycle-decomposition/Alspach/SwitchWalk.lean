module

public import Alspach.Lists

@[expose] public section

/-!
# The alternating path of an `(α, β)`-switch, abstractly

Bryant-Horsley 2009, proof of Lemma 2.1: in the red-blue graph `G(P, α, β)` every component is
an alternating path or cycle, and the ends of the non-trivial paths pair up `Z`. Here the graph
is on "slots" (`τ`): the slot `αx` and the slot `βx` of a vertex `x` are joined by `fl`
(the transposition `π = (αβ)`), and the two end slots of each `α`/`β`-free segment of a cycle
are joined by `lk`. `Own s` says the slot's edge is used by the packing. A *start* is an owned
slot whose flip is not owned (a vertex of `Z`).

`walk_spec`: the component of a start `s₀` (owned slots reachable by `lk` steps and owned `fl`
steps) contains exactly one other start, `partner s₀`, and `partner (partner s₀) = s₀`.
The proof follows the path `s₀, fl (lk s₀), ...`; it cannot revisit a slot (`fl ∘ lk` is
injective and `s₀` has no predecessor), so it ends, at a slot whose link is a start.
-/

namespace Alspach

section Walk

variable {τ : Type*} (Own : τ → Prop) (fl lk : τ → τ)

/-- Hypotheses on the slot structure. -/
structure WalkData : Prop where
  fl_fl : ∀ s, fl (fl s) = s
  fl_ne : ∀ s, Own s → fl s ≠ s
  lk_own : ∀ s, Own s → Own (lk s)
  lk_lk : ∀ s, Own s → lk (lk s) = s
  lk_ne : ∀ s, Own s → lk s ≠ s

/-- One step in the slot graph: along a link, or across a vertex to an owned slot. -/
def WStep (s t : τ) : Prop := Own s ∧ (t = lk s ∨ (Own t ∧ t = fl s))

/-- `s₀` and `t` are in the same component. -/
def Reach (s t : τ) : Prop := Relation.ReflTransGen (WStep Own fl lk) s t

variable {Own fl lk}

theorem WStep.symm (hd : WalkData Own fl lk) {s t : τ} (h : WStep Own fl lk s t) :
    WStep Own fl lk t s := by
  obtain ⟨hs, rfl | ⟨ht, rfl⟩⟩ := h
  · exact ⟨hd.lk_own s hs, Or.inl (hd.lk_lk s hs).symm⟩
  · exact ⟨ht, Or.inr ⟨hs, (hd.fl_fl s).symm⟩⟩

theorem Reach.symm (hd : WalkData Own fl lk) {s t : τ} (h : Reach Own fl lk s t) :
    Reach Own fl lk t s := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hbc.symm hd) ih

theorem Reach.trans {s t u : τ} (h1 : Reach Own fl lk s t) (h2 : Reach Own fl lk t u) :
    Reach Own fl lk s u := Relation.ReflTransGen.trans h1 h2

theorem Reach.own (hd : WalkData Own fl lk) {s t : τ} (hs : Own s) (h : Reach Own fl lk s t) :
    Own t := by
  induction h with
  | refl => exact hs
  | tail _ hbc _ =>
    obtain ⟨hb, h | ⟨hc, _⟩⟩ := hbc
    · rw [h]; exact hd.lk_own _ hb
    · exact hc

/-- The walk from a start `s₀` ends at a second start `e ≠ s₀` in the component of `s₀`, and the
component has no other start. -/
theorem walk_exists (hd : WalkData Own fl lk) [Finite τ] {s₀ : τ} (h0 : Own s₀)
    (h0' : ¬ Own (fl s₀)) :
    ∃ e, e ≠ s₀ ∧ Own e ∧ ¬ Own (fl e) ∧ Reach Own fl lk s₀ e ∧
      ∀ x, Reach Own fl lk s₀ x → ¬ Own (fl x) → x = s₀ ∨ x = e := by
  classical
  obtain ⟨t, ht0, hts⟩ : ∃ t : ℕ → τ, t 0 = s₀ ∧ ∀ i, t (i + 1) = fl (lk (t i)) :=
    ⟨fun i => (fun s => fl (lk s))^[i] s₀, rfl,
      fun i => Function.iterate_succ_apply' (fun s => fl (lk s)) i s₀⟩
  have Ginj : ∀ a b, Own a → Own b → fl (lk a) = fl (lk b) → a = b := by
    intro a b ha hb h
    have h' : lk a = lk b := by
      have := congrArg fl h
      rwa [hd.fl_fl, hd.fl_fl] at this
    rw [← hd.lk_lk a ha, ← hd.lk_lk b hb, h']
  have ex : ∃ k, ¬ Own (fl (lk (t k))) := by
    by_contra hall
    push_neg at hall
    have own : ∀ i, Own (t i) := by
      intro i
      induction i with
      | zero => rw [ht0]; exact h0
      | succ i _ => rw [hts]; exact hall i
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite t
    have back : ∀ m a b, t (a + m) = t (b + m) → t a = t b := by
      intro m
      induction m with
      | zero => intro a b h; simpa using h
      | succ m ih =>
        intro a b h
        apply ih
        rw [← Nat.add_assoc, ← Nat.add_assoc, hts, hts] at h
        exact Ginj _ _ (own _) (own _) h
    have key : ∀ d, 0 < d → t 0 ≠ t d := by
      intro d hd0 h
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [ht0, hts] at h
      apply h0'
      rw [h, hd.fl_fl]
      exact hd.lk_own _ (own d')
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact key (j - i) (by omega)
        (back i 0 (j - i) (by rw [Nat.zero_add, Nat.sub_add_cancel hlt.le]; exact heq))
    · exact key (i - j) (by omega)
        (back j 0 (i - j) (by rw [Nat.zero_add, Nat.sub_add_cancel hlt.le]; exact heq.symm))
  obtain ⟨k, hk, hmin⟩ : ∃ k, ¬ Own (fl (lk (t k))) ∧ ∀ i < k, Own (fl (lk (t i))) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i hi => not_not.1 (Nat.find_min ex hi)⟩
  have own : ∀ i ≤ k, Own (t i) := by
    intro i hi
    induction i with
    | zero => rw [ht0]; exact h0
    | succ i _ => rw [hts]; exact hmin i (by omega)
  have reach : ∀ i ≤ k, Reach Own fl lk s₀ (t i) := by
    intro i hi
    induction i with
    | zero => rw [ht0]; exact Relation.ReflTransGen.refl
    | succ i ih =>
      have hi' : i ≤ k := by omega
      refine ((ih hi').tail (⟨own i hi', Or.inl rfl⟩ : WStep Own fl lk (t i) (lk (t i)))).tail ?_
      exact ⟨hd.lk_own _ (own i hi'), Or.inr ⟨by rw [hts]; exact hmin i (by omega), hts i⟩⟩
  have closure : ∀ x, Reach Own fl lk s₀ x → ∃ i ≤ k, x = t i ∨ x = lk (t i) := by
    intro x hx
    induction hx with
    | refl => exact ⟨0, Nat.zero_le _, Or.inl ht0.symm⟩
    | tail _ hxy ih =>
      obtain ⟨i, hi, hx⟩ := ih
      obtain ⟨_, hy | ⟨hyo, hy⟩⟩ := hxy
      · rcases hx with rfl | rfl
        · exact ⟨i, hi, Or.inr hy⟩
        · exact ⟨i, hi, Or.inl (hy.trans (hd.lk_lk _ (own i hi)))⟩
      · rcases hx with rfl | rfl
        · cases i with
          | zero =>
            rw [hy, ht0] at hyo
            exact absurd hyo h0'
          | succ i =>
            exact ⟨i, by omega, Or.inr (by rw [hy, hts, hd.fl_fl])⟩
        · rcases Nat.lt_or_ge i k with hik | hik
          · exact ⟨i + 1, hik, Or.inl (by rw [hy, hts])⟩
          · obtain rfl : i = k := by omega
            rw [hy] at hyo
            exact absurd hyo hk
  have free : ∀ x, Reach Own fl lk s₀ x → ¬ Own (fl x) → x = s₀ ∨ x = lk (t k) := by
    intro x hx hfx
    obtain ⟨i, hi, rfl | rfl⟩ := closure x hx
    · cases i with
      | zero => exact Or.inl ht0
      | succ i =>
        exfalso; apply hfx
        rw [hts, hd.fl_fl]
        exact hd.lk_own _ (own i (by omega))
    · rcases Nat.lt_or_ge i k with hik | hik
      · exfalso; apply hfx
        rw [← hts]
        exact own (i + 1) hik
      · obtain rfl : i = k := by omega
        exact Or.inr rfl
  have hne : lk (t k) ≠ s₀ := by
    intro he
    have rev : ∀ i ≤ k, t i = lk (t (k - i)) := by
      intro i hi
      induction i with
      | zero => rw [Nat.sub_zero, he, ht0]
      | succ i ih =>
        have ih := ih (by omega)
        rw [hts, ih, hd.lk_lk _ (own _ (by omega))]
        obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
        rw [hj, hts, hd.fl_fl]
        have : k - (i + 1) = j := by omega
        rw [this]
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' k
    · have h1 := rev m (by omega)
      rw [show k - m = m by omega] at h1
      exact hd.lk_ne _ (own m (by omega)) h1.symm
    · have h1 := rev (m + 1) (by omega)
      rw [show k - (m + 1) = m by omega, hts] at h1
      exact hd.fl_ne _ (hd.lk_own _ (own m (by omega))) h1
  exact ⟨lk (t k), hne, hd.lk_own _ (own k le_rfl), hk,
    (reach k le_rfl).tail ⟨own k le_rfl, Or.inl rfl⟩, free⟩

variable (Own fl lk) in
open Classical in
/-- The other start in the component of `s`: the terminus of the switch with origin `s`. -/
noncomputable def partner (s : τ) : τ :=
  if h : ∃ e, e ≠ s ∧ ¬ Own (fl e) ∧ Reach Own fl lk s e then h.choose else s

/-- The pairing of starts (Bryant-Horsley 2009, "the end-points of the non-trivial alternating
red-blue paths give a partition of `Z` into pairs"). -/
theorem walk_spec (hd : WalkData Own fl lk) [Finite τ] {s₀ : τ} (h0 : Own s₀)
    (h0' : ¬ Own (fl s₀)) :
    partner Own fl lk s₀ ≠ s₀ ∧ Own (partner Own fl lk s₀) ∧
      ¬ Own (fl (partner Own fl lk s₀)) ∧ Reach Own fl lk s₀ (partner Own fl lk s₀) ∧
      (∀ x, Reach Own fl lk s₀ x → ¬ Own (fl x) → x = s₀ ∨ x = partner Own fl lk s₀) ∧
      partner Own fl lk (partner Own fl lk s₀) = s₀ := by
  obtain ⟨e, hne, he, he', hr, hfree⟩ := walk_exists hd h0 h0'
  have hp : partner Own fl lk s₀ = e := by
    have hex : ∃ e, e ≠ s₀ ∧ ¬ Own (fl e) ∧ Reach Own fl lk s₀ e := ⟨e, hne, he', hr⟩
    unfold partner
    rw [dif_pos hex]
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    rcases hfree _ h3 h2 with h | h
    · exact absurd h h1
    · exact h
  have hq : partner Own fl lk e = s₀ := by
    have hex : ∃ x, x ≠ e ∧ ¬ Own (fl x) ∧ Reach Own fl lk e x :=
      ⟨s₀, hne.symm, h0', hr.symm hd⟩
    unfold partner
    rw [dif_pos hex]
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    rcases hfree _ (hr.trans h3) h2 with h | h
    · exact h
    · exact absurd h h1
  rw [hp]
  exact ⟨hne, he, he', hr, hfree, hq⟩

end Walk

end Alspach
