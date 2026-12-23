module

public import ArStar.Average

@[expose] public section

/-! A small verified branch and bound search for the inequality in one cyclic order. -/

namespace ArStar

open Finset

/-- An arc: size and position of the first point. -/
abbrev Ar := ℕ × ℕ

/-- Clockwise distance. -/
def dist' (n x y : ℕ) : ℕ := if x ≤ y then y - x else y + n - x

/-- Penalty of a pair of arcs, `none` for forbidden pairs. -/
def penal (n : ℕ) (pd pn : ℕ → ℕ → ℕ) (p q : Ar) : Option ℕ :=
  let d := dist' n p.2 q.2
  let d' := dist' n q.2 p.2
  if p.1 ≤ d ∧ q.1 ≤ d' then
    if p.1 ≤ q.1 then (if 2 * p.1 + q.1 ≤ n then some (pd p.1 q.1) else none)
    else (if 2 * q.1 + p.1 ≤ n then some (pd q.1 p.1) else none)
  else if d' + p.1 ≤ q.1 then (if 2 * p.1 ≤ q.1 then some (pn p.1 q.1) else none)
  else if d + q.1 ≤ p.1 then (if 2 * q.1 ≤ p.1 then some (pn q.1 p.1) else none)
  else some 0

/-- Insertion into a list with decreasing gains. -/
def insD (x : ℕ × Ar) : List (ℕ × Ar) → List (ℕ × Ar)
  | [] => [x]
  | y :: l => if y.1 ≤ x.1 then x :: y :: l else y :: insD x l

lemma mem_insD {x y : ℕ × Ar} {l : List (ℕ × Ar)} : y ∈ insD x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insD]
  | cons a l ih =>
    unfold insD; split_ifs
    · simp
    · simp [ih]; tauto

/-- Candidates after choosing `p`: forbidden ones and those without gain are dropped. -/
def upd (n : ℕ) (pd pn : ℕ → ℕ → ℕ) (p : Ar) : List (ℕ × Ar) → List (ℕ × Ar)
  | [] => []
  | x :: l => match penal n pd pn p x.2 with
    | none => upd n pd pn p l
    | some c => if x.1 ≤ c then upd n pd pn p l else insD (x.1 - c, x.2) (upd n pd pn p l)

lemma mem_upd {n : ℕ} {pd pn : ℕ → ℕ → ℕ} {p : Ar} {v c : ℕ} {q : Ar} {l : List (ℕ × Ar)}
    (h : (v, q) ∈ l) (hc : penal n pd pn p q = some c) (hv : c < v) : (v - c, q) ∈ upd n pd pn p l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    unfold upd
    rcases List.mem_cons.1 h with h | h
    · subst h
      simp only [hc]
      rw [ite_eq_right (by omega), mem_insD]; exact Or.inl rfl
    · have := ih h
      split
      · exact this
      · split_ifs
        · exact this
        · rw [mem_insD]; exact Or.inr this

/-- Gain of the `m`-th candidate. -/
def nth (l : List (ℕ × Ar)) (m : ℕ) : ℕ := match l.drop (m - 1) with
  | [] => 0
  | x :: _ => x.1

/-- Total excess over `t`. -/
def exc (t : ℕ) : List (ℕ × Ar) → ℕ
  | [] => 0
  | x :: l => (x.1 - t) + exc t l

/-- The search. -/
def bb (n : ℕ) (pd pn : ℕ → ℕ → ℕ) : ℕ → List (ℕ × Ar) → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, c, m, M =>
    if m * nth c m + exc (nth c m) c ≤ M then true else
    match c with
    | [] => false
    | x :: l => if x.1 ≤ M then
        (if m = 0 then true else bb n pd pn f (upd n pd pn x.2 l) (m - 1) (M - x.1)) && bb n pd pn f l m M
      else false

lemma penal_symm {n : ℕ} {pd pn : ℕ → ℕ → ℕ} {p q : Ar} (hp : 1 ≤ p.1) (hq : 1 ≤ q.1) (hne : p ≠ q)
    (hpn : p.2 < n) (hqn : q.2 < n) : penal n pd pn p q = penal n pd pn q p := by
  obtain ⟨a, x⟩ := p
  obtain ⟨e, y⟩ := q
  simp only at *
  have hsum : dist' n x y + dist' n y x = n ∨ (x = y ∧ dist' n x y = 0 ∧ dist' n y x = 0) := by
    unfold dist'; split_ifs <;> omega
  unfold penal
  simp only
  generalize dist' n x y = d at *
  generalize dist' n y x = d' at *
  have hxy : x = y → a ≠ e := fun h h' => hne (by rw [h, h'])
  split_ifs <;> first | rfl | (exfalso; omega) | skip
  all_goals (obtain rfl : a = e := by omega)
  all_goals first | rfl | (exfalso; omega)

/-- Value of the penalties, zero for forbidden pairs. -/
def pval (n : ℕ) (pd pn : ℕ → ℕ → ℕ) (p q : Ar) : ℕ := (penal n pd pn p q).getD 0

lemma sum_exc {𝒥 : Finset Ar} {h : Ar → ℕ} {c : List (ℕ × Ar)} (t : ℕ)
    (hc : ∀ q ∈ 𝒥, h q = 0 ∨ (h q, q) ∈ c) : ∑ q ∈ 𝒥, h q ≤ 𝒥.card * t + exc t c := by
  classical
  induction c generalizing 𝒥 with
  | nil =>
    rw [sum_eq_zero fun q hq => ?_]
    · exact Nat.zero_le _
    · rcases hc q hq with h | h
      · exact h
      · simp at h
  | cons x l ih =>
    by_cases hx : x.2 ∈ 𝒥 ∧ h x.2 = x.1
    · obtain ⟨h1, h2⟩ := hx
      have := ih (𝒥 := 𝒥.erase x.2) (fun q hq => by
        obtain ⟨h3, h4⟩ := mem_erase.1 hq
        rcases hc q h4 with h | h
        · exact Or.inl h
        · rcases List.mem_cons.1 h with h | h
          · exact absurd (congrArg Prod.snd h) h3
          · exact Or.inr h)
      rw [← add_sum_erase _ _ h1, h2]
      have h5 := card_erase_add_one h1
      have h6 : 𝒥.card * t = (𝒥.erase x.2).card * t + t := by rw [← h5]; ring
      unfold exc; omega
    · have := ih (𝒥 := 𝒥) (fun q hq => by
        rcases hc q hq with h | h
        · exact Or.inl h
        · rcases List.mem_cons.1 h with h | h
          · exact absurd ⟨by rw [← h]; exact hq, by rw [← h]⟩ hx
          · exact Or.inr h)
      unfold exc; omega

theorem bb_sound {n : ℕ} {pd pn : ℕ → ℕ → ℕ} : ∀ (f : ℕ) (c : List (ℕ × Ar)) (m M : ℕ) (𝒥 : Finset Ar)
    (h : Ar → ℕ), bb n pd pn f c m M = true → 𝒥.card ≤ m → (∀ q ∈ 𝒥, h q = 0 ∨ (h q, q) ∈ c) →
    (∀ q ∈ 𝒥, 1 ≤ q.1 ∧ q.2 < n) → (∀ p ∈ 𝒥, ∀ q ∈ 𝒥, p ≠ q → penal n pd pn p q ≠ none) →
    2 * ∑ q ∈ 𝒥, h q ≤ 2 * M + ∑ p ∈ 𝒥, ∑ q ∈ 𝒥.erase p, pval n pd pn p q := by
  classical
  intro f
  induction f with
  | zero => intro c m M 𝒥 h hb; simp [bb] at hb
  | succ f ih =>
    intro c m M 𝒥 h hb hm hc hr hn
    unfold bb at hb
    by_cases h0 : m * nth c m + exc (nth c m) c ≤ M
    · have h1 := sum_exc (nth c m) hc
      have h2 : 𝒥.card * nth c m ≤ m * nth c m := Nat.mul_le_mul_right _ hm
      omega
    rw [ite_eq_right h0] at hb
    cases c with
    | nil => simp at hb
    | cons x l =>
      simp only at hb
      by_cases hxM : x.1 ≤ M
      swap
      · rw [ite_eq_right hxM] at hb; simp at hb
      rw [ite_eq_left hxM, Bool.and_eq_true] at hb
      obtain ⟨hb1, hb2⟩ := hb
      by_cases hx : x.2 ∈ 𝒥 ∧ h x.2 = x.1
      · obtain ⟨h1, h2⟩ := hx
        have hpos := card_pos.2 ⟨_, h1⟩
        rw [ite_eq_right (by omega)] at hb1
        set p := x.2 with hp
        have h5 := card_erase_add_one h1
        have key := ih (upd n pd pn p l) (m - 1) (M - x.1) (𝒥.erase p) (fun q => h q - pval n pd pn p q)
          hb1 (by omega) ?_ (fun q hq => hr q (mem_of_mem_erase hq))
          (fun a ha b hb => hn a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
        · -- compare the sums
          have e1 : ∑ q ∈ 𝒥, h q = x.1 + ∑ q ∈ 𝒥.erase p, h q := by rw [← add_sum_erase _ _ h1, h2]
          have e2 : ∑ q ∈ 𝒥.erase p, h q ≤ ∑ q ∈ 𝒥.erase p, (h q - pval n pd pn p q) +
              ∑ q ∈ 𝒥.erase p, pval n pd pn p q := by
            rw [← sum_add_distrib]; exact sum_le_sum fun q _ => by omega
          have e3 : ∑ a ∈ 𝒥, ∑ q ∈ 𝒥.erase a, pval n pd pn a q =
              ∑ q ∈ 𝒥.erase p, pval n pd pn p q + (∑ q ∈ 𝒥.erase p, pval n pd pn p q +
                ∑ a ∈ 𝒥.erase p, ∑ q ∈ (𝒥.erase p).erase a, pval n pd pn a q) := by
            rw [← add_sum_erase _ _ h1]
            congr 1
            rw [← sum_add_distrib]
            refine sum_congr rfl fun a ha => ?_
            obtain ⟨ha1, ha2⟩ := mem_erase.1 ha
            have hpa : p ∈ 𝒥.erase a := mem_erase.2 ⟨ha1.symm, h1⟩
            rw [← add_sum_erase _ _ hpa, erase_right_comm]
            congr 1
            unfold pval
            rw [penal_symm (hr a ha2).1 (hr p h1).1 ha1 (hr a ha2).2 (hr p h1).2]
          rw [e1, e3]
          omega
        · intro q hq
          obtain ⟨hq1, hq2⟩ := mem_erase.1 hq
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hn p h1 q hq2 hq1.symm)
          have hpv : pval n pd pn p q = v := by unfold pval; rw [hv]; rfl
          simp only [hpv]
          by_cases hvq : h q ≤ v
          · left; omega
          · right
            rcases hc q hq2 with h' | h'
            · omega
            · rcases List.mem_cons.1 h' with h' | h'
              · exact absurd (congrArg Prod.snd h') hq1
              · exact mem_upd h' hv (by omega)
      · refine ih l m M 𝒥 h hb2 hm (fun q hq => ?_) hr hn
        rcases hc q hq with h' | h'
        · exact Or.inl h'
        · rcases List.mem_cons.1 h' with h' | h'
          · exact absurd ⟨by rw [← h']; exact hq, by rw [← h']⟩ hx
          · exact Or.inr h'

/-- All arcs of sizes `2,…,a`, with gains. -/
def cands (n : ℕ) (w : ℕ → ℕ) (a : ℕ) : List (ℕ × Ar) :=
  (List.range (a - 1)).flatMap fun i => (List.range n).map fun y => (w (i + 2), (i + 2, y))

lemma mem_cands {n : ℕ} {w : ℕ → ℕ} {a e y : ℕ} (h1 : 2 ≤ e) (h2 : e ≤ a) (h3 : y < n) :
    (w e, (e, y)) ∈ cands n w a := by
  refine List.mem_flatMap.2 ⟨e - 2, List.mem_range.2 (by omega), List.mem_map.2 ⟨y, List.mem_range.2 h3, ?_⟩⟩
  rw [show e - 2 + 2 = e by omega]

/-- The whole search: one run for each size of a largest arc, which starts at `0`. -/
def runs (n k tot fuel : ℕ) (w : ℕ → ℕ) (pd pn : ℕ → ℕ → ℕ) (M : ℕ) : Bool :=
  (List.range (k - 1)).all fun i =>
    decide (w (i + 2) ≤ M) &&
      bb n pd pn fuel (upd n pd pn (i + 2, 0) (cands n w (i + 2))) (tot - 1) (M - w (i + 2))

theorem runs_sound {n k tot fuel : ℕ} {w : ℕ → ℕ} {pd pn : ℕ → ℕ → ℕ} {M : ℕ}
    (h : runs n k tot fuel w pd pn M = true) (𝒥 : Finset Ar) (hc : 𝒥.card ≤ tot)
    (hs : ∀ q ∈ 𝒥, 2 ≤ q.1 ∧ q.1 ≤ k ∧ q.2 < n)
    (hz : ∀ q ∈ 𝒥, (∀ p ∈ 𝒥, p.1 ≤ q.1) → (q.1, 0) ∈ 𝒥 ∨ 𝒥 = ∅)
    (hn : ∀ p ∈ 𝒥, ∀ q ∈ 𝒥, p ≠ q → penal n pd pn p q ≠ none) :
    2 * ∑ q ∈ 𝒥, w q.1 ≤ 2 * M + ∑ p ∈ 𝒥, ∑ q ∈ 𝒥.erase p, pval n pd pn p q := by
  classical
  rcases 𝒥.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨q0, hq0, hmax⟩ := exists_max_image 𝒥 (fun q => q.1) hne
  have hp : (q0.1, 0) ∈ 𝒥 := (hz q0 hq0 hmax).resolve_right hne.ne_empty
  obtain ⟨b1, b2, b3⟩ := hs q0 hq0
  have h1 := List.all_eq_true.1 h (q0.1 - 2) (List.mem_range.2 (by omega))
  rw [show q0.1 - 2 + 2 = q0.1 by omega, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨h1, h2⟩ := h1
  set p : Ar := (q0.1, 0) with hpdef
  have h5 := card_erase_add_one hp
  have key := bb_sound fuel (upd n pd pn p (cands n w q0.1)) (tot - 1) (M - w q0.1) (𝒥.erase p)
    (fun q => w q.1 - pval n pd pn p q) h2 (by omega) ?_
    (fun q hq => by have := hs q (mem_of_mem_erase hq); omega)
    (fun a ha b hb => hn a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
  · have e1 : ∑ q ∈ 𝒥, w q.1 = w q0.1 + ∑ q ∈ 𝒥.erase p, w q.1 := by rw [← add_sum_erase _ _ hp]
    have e2 : ∑ q ∈ 𝒥.erase p, w q.1 ≤ ∑ q ∈ 𝒥.erase p, (w q.1 - pval n pd pn p q) +
        ∑ q ∈ 𝒥.erase p, pval n pd pn p q := by
      rw [← sum_add_distrib]; exact sum_le_sum fun q _ => by omega
    have e3 : ∑ a ∈ 𝒥, ∑ q ∈ 𝒥.erase a, pval n pd pn a q =
        ∑ q ∈ 𝒥.erase p, pval n pd pn p q + (∑ q ∈ 𝒥.erase p, pval n pd pn p q +
          ∑ a ∈ 𝒥.erase p, ∑ q ∈ (𝒥.erase p).erase a, pval n pd pn a q) := by
      rw [← add_sum_erase _ _ hp]
      congr 1
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := mem_erase.1 ha
      have hpa : p ∈ 𝒥.erase a := mem_erase.2 ⟨ha1.symm, hp⟩
      rw [← add_sum_erase _ _ hpa, erase_right_comm]
      congr 1
      unfold pval
      have s1 := hs a ha2; have s2 := hs p hp
      rw [penal_symm (by omega) (by omega) ha1 s1.2.2 s2.2.2]
    rw [e1, e3]
    omega
  · intro q hq
    obtain ⟨hq1, hq2⟩ := mem_erase.1 hq
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hn p hp q hq2 hq1.symm)
    have hpv : pval n pd pn p q = v := by unfold pval; rw [hv]; rfl
    simp only [hpv]
    by_cases hvq : w q.1 ≤ v
    · left; omega
    · right
      have s1 := hs q hq2
      have := mem_cands (w := w) s1.1 (hmax q hq2) s1.2.2
      exact mem_upd this hv (by omega)

end ArStar
