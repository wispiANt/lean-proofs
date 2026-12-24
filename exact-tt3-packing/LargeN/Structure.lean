module

public import LargeN.FracDefs2
public import LargeN.Balance
public import LargeN.OneLevel

@[expose] public section

/-!
# The path determines the structure (3.5, steps (a), (d) to (g), Conclusion)

All errors are counted per vertex, in units of `u = ρ n`.
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

section toolkit
variable {adj : V → V → Prop}

/-- The vertices of `S` that `v` does not beat (`v` itself included). -/
def miss (adj : V → V → Prop) (v : V) (S : Finset V) : Finset V := {w ∈ S | ¬ adj v w}

lemma st_sdiff (S N : Finset V) : (#(S \ N) : ℝ) = #S - #N + #(N \ S) := by
  have h1 := card_sdiff_add_card_inter S N
  have h2 := card_sdiff_add_card_inter N S
  rw [inter_comm] at h2
  have h1' : (#(S \ N) : ℝ) + #(S ∩ N) = #S := by exact_mod_cast h1
  have h2' : (#(N \ S) : ℝ) + #(S ∩ N) = #N := by exact_mod_cast h2
  linarith

lemma st_le_union {α : Type} [DecidableEq α] {S A B : Finset α} (h : S ⊆ A ∪ B) : (#S : ℝ) ≤ #A + #B := by
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

lemma st_mono {S A : Finset V} (h : S ⊆ A) : (#S : ℝ) ≤ #A := by
  exact_mod_cast card_le_card h

lemma miss_transfer (v : V) (S N : Finset V) :
    (#(miss adj v S) : ℝ) ≤ #(miss adj v N) + #(S \ N) := by
  refine st_le_union fun w hw => ?_
  simp only [miss, mem_filter, mem_union, mem_sdiff] at hw ⊢; tauto

lemma miss_mono (v : V) {S N : Finset V} (h : S ⊆ N) : (#(miss adj v S) : ℝ) ≤ #(miss adj v N) :=
  st_mono (filter_subset_filter _ h)

/-- A set in which every vertex beats all but `m` vertices is small. -/
lemma st_clique (h : IsTour adj) (I : Finset V) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ v ∈ I, (#(miss adj v I) : ℝ) ≤ m) : (#I : ℝ) ≤ 2 * m + 1 := by
  have h1 := small_in h I ⌊m⌋₊
  have h2 : {v ∈ I | #{u ∈ I | adj u v} ≤ ⌊m⌋₊} = I := by
    refine filter_true_of_mem fun v hv => ?_
    refine (card_le_card ?_).trans (Nat.le_floor (hm v hv))
    exact monotone_filter_right _ fun w _ hw => h.asymm hw
  rw [h2] at h1
  have h3 : (#I : ℝ) ≤ 2 * ⌊m⌋₊ + 1 := by exact_mod_cast h1
  linarith [Nat.floor_le hm0]

/-- Pairs counted by the second vertex. -/
lemma st_pairs [Fintype V] (X Y : Finset V) {m : ℝ} (hm : ∀ v ∈ X, (#(miss adj v Y) : ℝ) ≤ m) :
    (#{p : V × V | p.2 ∈ X ∧ p.1 ∈ Y ∧ ¬ adj p.2 p.1} : ℝ) ≤ m * #X := by
  have h1 : #{p : V × V | p.2 ∈ X ∧ p.1 ∈ Y ∧ ¬ adj p.2 p.1} = ∑ v ∈ X, #(miss adj v Y) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := X)]
    · refine sum_congr rfl fun v hv => ?_
      refine card_bij (fun p _ => p.1) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp; simp only [miss, mem_filter] at hp ⊢
        obtain ⟨⟨-, -, h2, h3⟩, rfl⟩ := hp; exact ⟨h2, h3⟩
      · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' e
        simp only [mem_filter] at hp hp' e
        rw [Prod.mk.injEq]; exact ⟨e, hp.2.trans hp'.2.symm⟩
      · intro w hw; simp only [miss, mem_filter] at hw
        exact ⟨(w, v), by simp [hv, hw.1, hw.2], rfl⟩
    · intro p hp; simp at hp; exact hp.1
  rw [h1]; push_cast
  calc _ ≤ ∑ _v ∈ X, m := sum_le_sum hm
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Two sets that almost beat each other. -/
lemma st_bip [Fintype V] (h : IsTour adj) (B C : Finset V) {s t : ℝ}
    (hs : ∀ v ∈ B, (#(miss adj v C) : ℝ) ≤ s) (ht : ∀ v ∈ C, (#(miss adj v B) : ℝ) ≤ t) :
    (#B : ℝ) * #C ≤ s * #B + t * #C := by
  have h1 := st_pairs B C hs
  have h2 := st_pairs C B ht
  have h3 : B ×ˢ C ⊆ (({p : V × V | p.2 ∈ B ∧ p.1 ∈ C ∧ ¬ adj p.2 p.1} : Finset _).image Prod.swap) ∪
      ({p : V × V | p.2 ∈ C ∧ p.1 ∈ B ∧ ¬ adj p.2 p.1} : Finset _) := by
    rintro ⟨b, c⟩ hp
    rw [mem_product] at hp
    rw [mem_union, mem_image]
    by_cases e : adj b c
    · right; simp only [mem_filter, mem_univ, true_and]; exact ⟨hp.2, hp.1, h.asymm e⟩
    · left; exact ⟨(c, b), by simp only [mem_filter, mem_univ, true_and]; exact ⟨hp.1, hp.2, e⟩, rfl⟩
  have h4 := st_le_union h3
  have h5 : (#(({p : V × V | p.2 ∈ B ∧ p.1 ∈ C ∧ ¬ adj p.2 p.1} : Finset _).image Prod.swap) : ℝ) ≤
      #({p : V × V | p.2 ∈ B ∧ p.1 ∈ C ∧ ¬ adj p.2 p.1} : Finset _) := by
    exact_mod_cast card_image_le
  rw [card_product] at h4; push_cast at h4
  linarith

/-- Numerical form of `st_bip`. -/
lemma st_bip_num {b c s t r : ℝ} (hb : 0 ≤ b) (h : b * c ≤ s * b + t * c) (hr : 0 ≤ r)
    (hc : s < c) (h' : t * c ≤ r * (c - s)) : b ≤ r := by
  by_contra hb'
  nlinarith [mul_lt_mul_of_pos_right (not_le.1 hb') (sub_pos.2 hc)]

end toolkit

section core
variable [Fintype V] {adj : V → V → Prop}

/-- The partition. -/
def stc (W1 W2 : Finset V) (v : V) : Fin 3 := if v ∈ W1 then 0 else if v ∈ W2 then 1 else 2

lemma st_defects_sub (h : IsTour adj) (W1 W2 P2 W3 P3 : Finset V) :
    defects adj univ (stc W1 W2) ⊆
      ({p : V × V | p.2 ∈ W1 ∧ p.1 ∈ W2 ∧ ¬ adj p.2 p.1} : Finset _) ∪
      (({p : V × V | p.2 ∈ P2 ∧ p.1 ∈ W3 ∧ ¬ adj p.2 p.1} : Finset _) ∪
      (({p : V × V | p.2 ∈ P3 ∧ p.1 ∈ W1 ∧ ¬ adj p.2 p.1} : Finset _) ∪
      ((univ \ (W1 ∪ W2 ∪ W3)) ×ˢ univ ∪ (univ ×ˢ (univ \ (W1 ∪ W2 ∪ W3)) ∪
      (univ ×ˢ (W2 \ P2) ∪ univ ×ˢ (W3 \ P3)))))) := by
  rintro ⟨a, b⟩ hp
  simp only [defects, mem_filter, mem_product, mem_univ, true_and] at hp
  obtain ⟨h1, h2⟩ := hp
  have h3 := h.asymm h2
  simp only [mem_union, mem_filter, mem_product, mem_univ, true_and, mem_sdiff, and_true]
  unfold stc at h1
  split_ifs at h1 <;> first | (exfalso; revert h1; decide) | tauto

/-- Bound for the defects. -/
lemma st_defects (h : IsTour adj) (W1 W2 P2 W3 P3 : Finset V) {u m : ℝ} (hu : 0 ≤ u) (hm0 : 0 ≤ m)
    (e1 : ∀ v ∈ W1, (#(miss adj v W2) : ℝ) ≤ 15 * u)
    (e2 : ∀ v ∈ P2, (#(miss adj v W3) : ℝ) ≤ 15 * u)
    (e3 : ∀ v ∈ P3, (#(miss adj v W1) : ℝ) ≤ m * u)
    (hM : (#(univ \ (W1 ∪ W2 ∪ W3)) : ℝ) ≤ 52 * u)
    (d2 : (#(W2 \ P2) : ℝ) ≤ 17 * u) (d3 : (#(W3 \ P3) : ℝ) ≤ 17 * u) :
    (#(defects adj univ (stc W1 W2)) : ℝ) ≤ (168 + m) * u * Fintype.card V := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have cn : ∀ X : Finset V, (#X : ℝ) ≤ n := fun X => by rw [hn]; exact_mod_cast card_le_univ X
  have s := st_le_union (st_defects_sub h W1 W2 P2 W3 P3)
  have s1 := s.trans (add_le_add_right (st_le_union subset_rfl) _)
  have s2 := s1.trans (add_le_add_right (add_le_add_right (st_le_union subset_rfl) _) _)
  have s3 := s2.trans (add_le_add_right (add_le_add_right (add_le_add_right
    (st_le_union subset_rfl) _) _) _)
  have s4 := s3.trans (add_le_add_right (add_le_add_right (add_le_add_right (add_le_add_right
    (st_le_union subset_rfl) _) _) _) _)
  have s5 := s4.trans (add_le_add_right (add_le_add_right (add_le_add_right (add_le_add_right
    (add_le_add_right (st_le_union subset_rfl) _) _) _) _) _)
  simp only [card_product, card_univ, Nat.cast_mul, ← hn] at s5
  have p1 := (st_pairs W1 W2 e1).trans (mul_le_mul_of_nonneg_left (cn W1) (by positivity))
  have p2 := (st_pairs P2 W3 e2).trans (mul_le_mul_of_nonneg_left (cn P2) (by positivity))
  have p3 := (st_pairs P3 W1 e3).trans (mul_le_mul_of_nonneg_left (cn P3) (by positivity))
  have q1 := mul_le_mul_of_nonneg_right hM hn0
  have q2 := mul_le_mul_of_nonneg_right d2 hn0
  have q3 := mul_le_mul_of_nonneg_right d3 hn0
  linarith

/-- Class sizes. -/
lemma st_classes (W1 W2 W3 : Finset V) {u : ℝ} (hu : 1 ≤ u)
    (hM : (#(univ \ (W1 ∪ W2 ∪ W3)) : ℝ) ≤ 52 * u)
    (o12 : (#(W1 ∩ W2) : ℝ) ≤ 31 * u) (o23 : (#(W2 ∩ W3) : ℝ) ≤ 48 * u)
    (o13 : (#(W1 ∩ W3) : ℝ) ≤ 16 * u)
    (s12 : |(#W1 : ℝ) - #W2| ≤ 24 * u) (s23 : |(#W2 : ℝ) - #W3| ≤ 41 * u) (i : Fin 3) :
    3 * (#{v ∈ univ | stc W1 W2 v = i} : ℝ) ≤ Fintype.card V + 303 * u := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  rw [abs_le] at s12 s23
  have a1 : (#(W1 ∪ W2) : ℝ) + #(W1 ∩ W2) = #W1 + #W2 := by
    exact_mod_cast card_union_add_card_inter W1 W2
  have a2 : (#(W1 ∪ W2 ∪ W3) : ℝ) + #((W1 ∪ W2) ∩ W3) = #(W1 ∪ W2) + #W3 := by
    exact_mod_cast card_union_add_card_inter (W1 ∪ W2) W3
  have a3 : (#((W1 ∪ W2) ∩ W3) : ℝ) ≤ #(W1 ∩ W3) + #(W2 ∩ W3) :=
    st_le_union (by rw [union_inter_distrib_right])
  have a4 := st_sdiff univ (W1 ∪ W2 ∪ W3)
  have a5 := st_sdiff univ (W1 ∪ W2)
  rw [sdiff_eq_empty_iff_subset.2 (subset_univ _), card_univ, ← hn, card_empty, Nat.cast_zero] at a4 a5
  have a6 : (#(W1 ∪ W2 ∪ W3) : ℝ) ≤ n := by rw [hn]; exact_mod_cast card_le_univ _
  fin_cases i
  · have : (#{v ∈ univ | stc W1 W2 v = 0} : ℝ) ≤ #W1 := st_mono fun v hv => by
      by_contra c; have hv := (mem_filter.1 hv).2
      unfold stc at hv; split_ifs at hv <;> simp_all
    simp only [Fin.zero_eta]; linarith
  · have : (#{v ∈ univ | stc W1 W2 v = 1} : ℝ) ≤ #W2 := st_mono fun v hv => by
      by_contra c; have hv := (mem_filter.1 hv).2
      unfold stc at hv; split_ifs at hv <;> simp_all
    simp only [Fin.mk_one]; linarith
  · have : (#{v ∈ univ | stc W1 W2 v = 2} : ℝ) ≤ #(univ \ (W1 ∪ W2)) := st_mono fun v hv => by
      rw [mem_sdiff, mem_union]; refine ⟨mem_univ _, ?_⟩
      have hv := (mem_filter.1 hv).2
      unfold stc at hv; split_ifs at hv <;> simp_all
    simp only [Fin.reduceFinMk]; linarith

/-- The conclusion. -/
lemma st_conclusion (h : IsTour adj) (W1 W2 P2 W3 P3 : Finset V) {u : ℝ} (hu : 1000 ≤ u)
    (hn : 0 < (Fintype.card V : ℝ))
    (e1 : ∀ v ∈ W1, (#(miss adj v W2) : ℝ) ≤ 15 * u)
    (e2 : ∀ v ∈ P2, (#(miss adj v W3) : ℝ) ≤ 15 * u)
    (e3 : ∀ v ∈ P3, (#(miss adj v W1) : ℝ) ≤ 190 * u)
    (hM : (#(univ \ (W1 ∪ W2 ∪ W3)) : ℝ) ≤ 52 * u)
    (d2 : (#(W2 \ P2) : ℝ) ≤ 17 * u) (d3 : (#(W3 \ P3) : ℝ) ≤ 17 * u)
    (o12 : (#(W1 ∩ W2) : ℝ) ≤ 31 * u) (o23 : (#(W2 ∩ W3) : ℝ) ≤ 48 * u)
    (o13 : (#(W1 ∩ W3) : ℝ) ≤ 16 * u)
    (s12 : |(#W1 : ℝ) - #W2| ≤ 24 * u) (s23 : |(#W2 : ℝ) - #W3| ≤ 41 * u) :
    DistLT adj univ (1000 * u * Fintype.card V) := by
  have hd := st_defects h W1 W2 P2 W3 P3 (by linarith) (by norm_num) e1 e2 e3 hM d2 d3
  have hc := st_classes W1 W2 W3 (by linarith) hM o12 o23 o13 s12 s23
  have hu0 : (0 : ℝ) ≤ 101 * u := by linarith
  obtain ⟨c, hb, hc'⟩ := exists_balanced_defects (adj := adj) univ (stc W1 W2) ⌈101 * u⌉₊ (by
    intro i
    have h1 := hc i
    have h2 := Nat.le_ceil (101 * u)
    rw [card_univ]
    have : 3 * (#{v ∈ univ | stc W1 W2 v = i} : ℝ) ≤ Fintype.card V + 3 * (⌈101 * u⌉₊ : ℝ) := by
      linarith
    exact_mod_cast this)
  refine ⟨c, hb, ?_⟩
  have h2 := (Nat.ceil_lt_add_one hu0).le
  have h3 : (#(defects adj univ c) : ℝ) ≤ #(defects adj univ (stc W1 W2)) +
      2 * (3 * (⌈101 * u⌉₊ : ℝ) + 3) * Fintype.card V := by
    rw [card_univ] at hc'; exact_mod_cast hc'
  have h4 : 2 * (3 * (⌈101 * u⌉₊ : ℝ) + 3) * Fintype.card V ≤
      (606 * u + 12) * Fintype.card V := mul_le_mul_of_nonneg_right (by linarith) hn.le
  nlinarith

end core

section steps
variable [Fintype V] {adj G Q : V → V → Prop} {K ρ lam μ : ℝ} {z : V → V → ℝ}

/-- `N⁺(x)` in `Q`. -/
def Nq (Q : V → V → Prop) (x : V) : Finset V := {y | Q x y}

lemma card_Nq (x : V) : (#(Nq Q x) : ℝ) = al Q x := rfl

lemma st_al_le (x : V) : al Q x ≤ Fintype.card V := by
  unfold al; exact_mod_cast card_le_univ _
lemma st_be_le (x : V) : be Q x ≤ Fintype.card V := by
  unfold be; exact_mod_cast card_le_univ _

/-- A vertex of `W⁺(x)` beats almost all of `N⁺(x)`. -/
lemma st_miss_Nq (hQ : ∀ x y, Q x y → adj x y ∧ G x y) (hρ : 0 ≤ ρ) {x v : V}
    (hv : v ∈ Wp G Q ρ x) : (#(miss adj v (Nq Q x)) : ℝ) ≤ ρ * Fintype.card V := by
  have h1 := (mem_filter.1 hv).2.2
  have h2 : (#(miss adj v (Nq Q x)) : ℝ) + jp Q x v ≤ al Q x := by
    unfold jp al
    norm_cast
    rw [← card_union_of_disjoint]
    · refine card_le_card fun w hw => ?_
      simp only [miss, Nq, mem_union, mem_filter, mem_univ, true_and] at hw ⊢; tauto
    · rw [disjoint_left]; intro w hw hw'
      simp only [miss, Nq, mem_filter, mem_univ, true_and] at hw hw'
      exact hw.2 (hQ _ _ hw'.2).1
  nlinarith [mul_le_mul_of_nonneg_left (st_al_le (Q := Q) x) hρ]

/-- Step (e): almost all of `N⁺(x)` lies in `W⁻(y)`. -/
lemma st_Nq_sub (hρ : 0 < ρ) {x y : V} (hA : GoodA adj G Q K (ρ ^ 2) z lam x y)
    (hG : (#{u | u ≠ y ∧ ¬ G y u} : ℝ) ≤ ρ ^ 2 * Fintype.card V / 100)
    (h1 : 27 ≤ ρ ^ 2 * Fintype.card V) :
    (#(Nq Q x \ Wm G Q ρ y) : ℝ) ≤ 2 * (ρ ^ 2 * Fintype.card V) := by
  have h2 := hA.a4'
  rw [Real.sqrt_sq hρ.le] at h2
  have h3 : Nq Q x \ Wm G Q ρ y ⊆ ({y' | Q x y' ∧ y' ≠ y ∧ jm Q y y' < (1 - ρ) * be Q y} : Finset V) ∪
      (({u | u ≠ y ∧ ¬ G y u} : Finset V) ∪ {y}) := by
    intro v hv
    simp only [Nq, Wm, mem_sdiff, mem_filter, mem_univ, true_and, mem_union, mem_singleton,
      not_and, not_le] at hv ⊢
    by_cases e : v = y
    · tauto
    by_cases e' : G y v
    · exact Or.inl ⟨hv.1, e, hv.2 e'⟩
    · tauto
  have h4 := st_le_union h3
  have h5 := st_le_union (subset_refl (({u | u ≠ y ∧ ¬ G y u} : Finset V) ∪ {y}))
  rw [card_singleton, Nat.cast_one] at h5
  linarith

/-- Step (d). -/
lemma st_deg (hρ : 0 < ρ) (hK : 3 ≤ K) {x y : V} (hA : GoodA adj G Q K (ρ ^ 2) z lam x y)
    (hρ1 : ρ ≤ 1) : |be Q y - al Q x| ≤ 2 * (ρ * Fintype.card V) := by
  have hθ : 0 < ρ ^ 2 := by positivity
  have hθ1 : ρ ^ 2 ≤ 1 := by nlinarith
  have a2 := hA.a2
  have b2 := hA.a2'
  have hKθ : K ≤ K / ρ ^ 2 := by rw [le_div_iff₀ hθ]; nlinarith
  have a3 := hA.a3
  have na := st_al_le (Q := Q) x
  have nb := st_be_le (Q := Q) y
  unfold tt ha hb at a3
  rw [max_eq_left (hKθ.trans a2), max_eq_left (hKθ.trans b2)] at a3
  rw [div_le_iff₀ hθ] at a2 b2
  set a := al Q x
  set b := be Q y
  set n : ℝ := (Fintype.card V : ℝ)
  have ha : 0 < a := by by_contra c; nlinarith
  have hb : 0 < b := by by_contra c; nlinarith
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_iff₀ (mul_pos ha hb)] at a3
  have k1 : a ≤ ρ ^ 2 * (a * b) := by nlinarith
  have k2 : b ≤ ρ ^ 2 * (a * b) := by nlinarith
  have k3 : (b - a) ^ 2 ≤ 4 * (ρ ^ 2 * (a * b)) := by nlinarith
  have k4 : a * b ≤ n * n := mul_le_mul na nb hb.le (ha.le.trans na)
  refine abs_le_of_sq_le_sq ?_ (by have := ha.le.trans na; positivity)
  nlinarith [mul_le_mul_of_nonneg_left k4 hθ.le]

lemma st_zT {z : V → V → ℝ} (hz : ∀ x y, z x y = z y x) {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : b ≠ c) : zT z {a, b, c} = z a b + z a c + z b c := by
  have e : ({a, b, c} : Finset V).offDiag = {(a, b), (a, c), (b, a), (b, c), (c, a), (c, b)} := by
    ext ⟨p, q⟩
    simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl, h⟩ <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp_all [Ne.symm]
  unfold zT
  rw [e, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton]
  · simp only; rw [hz b a, hz c a, hz c b]; ring
  all_goals simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
  all_goals refine ?_
  all_goals (try constructor) <;> grind

lemma st_trG (hs : ∀ x y, G x y → G y x) {a b c : V} (h1 : G a b) (h2 : G a c)
    (h3 : G b c) (ht : Tr adj {a, b, c}) : ({a, b, c} : Finset V) ∈ trG adj G := by
  simp only [trG, mem_filter, mem_univ, true_and]
  refine ⟨ht, ?_⟩
  intro p hp q hq n
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first | exact absurd rfl n | assumption | (apply hs; assumption)

/-- Step (a) for one triple. -/
lemma st_seen (hz : ∀ x y, z x y = z y x) (hs : ∀ x y, G x y → G y x)
    (hi : ∀ x, ¬ G x x) (hlam : 0 < lam) (hμ : μ ≤ lam / 16) {x y v : V}
    (hxy : G x y) (hx : G x v) (hy : G y v) (hval : lam / 2 < z x y) (ht : Tr adj {x, y, v})
    (hv : ¬ (({x, y, v} : Finset V) ∈ trG adj G ∧ lam / 4 < zT z {x, y, v})) :
    z x v < -2 * μ ∨ z y v < -2 * μ := by
  have ne : ∀ {a b}, G a b → a ≠ b := fun h e => hi _ (e ▸ h)
  have h1 : zT z {x, y, v} ≤ lam / 4 := by
    by_contra c; exact hv ⟨st_trG hs hxy hx hy ht, not_le.1 c⟩
  rw [st_zT hz (ne hxy) (ne hx) (ne hy)] at h1
  by_contra c
  rw [not_or, not_lt, not_lt] at c
  linarith [c.1, c.2]

end steps

section final
variable [Fintype V] {adj G Q : V → V → Prop} {K ρ lam μ : ℝ} {z : V → V → ℝ}

/-- Step (a) with (b): almost all vertices are in one of the classes. -/
lemma st_cover (h : IsTour adj) (hs : ∀ x y, G x y → G y x) (hi : ∀ x, ¬ G x x)
    (hQ : ∀ x y, Q x y → adj x y ∧ G x y) (hz : ∀ x y, z x y = z y x) (hlam : 0 < lam)
    (hμ : μ ≤ lam / 16) {t c : ℝ} (ht : 27 ≤ t)
    (hG : ∀ v, (#{u | u ≠ v ∧ ¬ G v u} : ℝ) ≤ t / 100) {x₁ x₂ x₃ : V} (q1 : Q x₁ x₂)
    (q2 : Q x₂ x₃) (l1 : lam / 2 < z x₁ x₂) (l2 : lam / 2 < z x₂ x₃)
    (a1 : (#{v | ({x₁, x₂, v} : Finset V) ∈ trG adj G ∧ lam / 4 < zT z {x₁, x₂, v}} : ℝ) ≤ t)
    (a2 : (#{v | ({x₂, x₃, v} : Finset V) ∈ trG adj G ∧ lam / 4 < zT z {x₂, x₃, v}} : ℝ) ≤ t)
    (W1 W2 W3 : Finset V)
    (c1 : (#{v | G x₁ v ∧ z x₁ v < -2 * μ ∧ v ∉ W1} : ℝ) ≤ c)
    (c2 : (#{v | G x₂ v ∧ z x₂ v < -2 * μ ∧ v ∉ W2} : ℝ) ≤ c)
    (c3 : (#{v | G x₃ v ∧ z x₃ v < -2 * μ ∧ v ∉ W3} : ℝ) ≤ c) :
    (#(univ \ (W1 ∪ W2 ∪ W3)) : ℝ) ≤ 3 * c + 3 * t := by
  set C1 : Finset V := {v | G x₁ v ∧ z x₁ v < -2 * μ ∧ v ∉ W1} with hC1
  set C2 : Finset V := {v | G x₂ v ∧ z x₂ v < -2 * μ ∧ v ∉ W2} with hC2
  set C3 : Finset V := {v | G x₃ v ∧ z x₃ v < -2 * μ ∧ v ∉ W3} with hC3
  set E1 : Finset V := {v | ({x₁, x₂, v} : Finset V) ∈ trG adj G ∧ lam / 4 < zT z {x₁, x₂, v}} with hE1
  set E2 : Finset V := {v | ({x₂, x₃, v} : Finset V) ∈ trG adj G ∧ lam / 4 < zT z {x₂, x₃, v}} with hE2
  let N : V → Finset V := fun x => {u | u ≠ x ∧ ¬ G x u}
  have hN : ∀ x, (#(N x) : ℝ) ≤ t / 100 := hG
  have hsub : univ \ (W1 ∪ W2 ∪ W3) ⊆ (C1 ∪ (C2 ∪ C3)) ∪ ((E1 ∪ E2) ∪
      ((N x₁ ∪ (N x₂ ∪ N x₃)) ∪ {x₁, x₂, x₃})) := by
    intro v hv
    simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or] at hv
    by_contra hc
    simp only [mem_union, not_or, mem_insert, mem_singleton] at hc
    obtain ⟨⟨n1, n2, n3⟩, ⟨m1, m2⟩, ⟨k1, k2, k3⟩, j1, j2, j3⟩ := hc
    simp only [hC1, hC2, hC3, hE1, hE2, N, mem_filter, mem_univ, true_and] at n1 n2 n3 m1 m2 k1 k2 k3
    have g1 : G x₁ v := by by_contra e; exact k1 ⟨j1, e⟩
    have g2 : G x₂ v := by by_contra e; exact k2 ⟨j2, e⟩
    have g3 : G x₃ v := by by_contra e; exact k3 ⟨j3, e⟩
    rcases h.total j2 with e | e
    · have ht : Tr adj {x₁, x₂, v} := by
        rw [insert_comm]; exact h.tr_in (hQ _ _ q1).1 e (Ne.symm j1)
      rcases st_seen hz hs hi hlam hμ (hQ _ _ q1).2 g1 g2 l1 ht m1 with f | f
      · exact n1 ⟨g1, f, hv.1.1⟩
      · exact n2 ⟨g2, f, hv.1.2⟩
    · have ht : Tr adj {x₂, x₃, v} := h.tr_out (hQ _ _ q2).1 e (Ne.symm j3)
      rcases st_seen hz hs hi hlam hμ (hQ _ _ q2).2 g2 g3 l2 ht m2 with f | f
      · exact n2 ⟨g2, f, hv.1.2⟩
      · exact n3 ⟨g3, f, hv.2⟩
  have u1 := st_le_union hsub
  have u2 := st_le_union (subset_refl (C1 ∪ (C2 ∪ C3)))
  have u3 := st_le_union (subset_refl (C2 ∪ C3))
  have u4 := st_le_union (subset_refl ((E1 ∪ E2) ∪ ((N x₁ ∪ (N x₂ ∪ N x₃)) ∪ {x₁, x₂, x₃})))
  have u5 := st_le_union (subset_refl (E1 ∪ E2))
  have u6 := st_le_union (subset_refl ((N x₁ ∪ (N x₂ ∪ N x₃)) ∪ {x₁, x₂, x₃}))
  have u7 := st_le_union (subset_refl (N x₁ ∪ (N x₂ ∪ N x₃)))
  have u8 := st_le_union (subset_refl (N x₂ ∪ N x₃))
  have u9 : (#({x₁, x₂, x₃} : Finset V) : ℝ) ≤ 3 := by exact_mod_cast card_le_three
  linarith [hN x₁, hN x₂, hN x₃]

/-- Step (e). -/
lemma st_beat (hQ : ∀ x y, Q x y → adj x y ∧ G x y) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2000) (hK : 3 ≤ K)
    {x y : V} (hA : GoodA adj G Q K (ρ ^ 2) z lam x y)
    (hG : (#{u | u ≠ y ∧ ¬ G y u} : ℝ) ≤ ρ ^ 2 * Fintype.card V / 100)
    (h1 : 27 ≤ ρ ^ 2 * Fintype.card V)
    (hW : |(#(Wm G Q ρ y) : ℝ) - be Q y| ≤ 11 * ρ * Fintype.card V) :
    ∀ v ∈ Wp G Q ρ x, (#(miss adj v (Wm G Q ρ y)) : ℝ) ≤ 15 * (ρ * Fintype.card V) := by
  intro v hv
  have k1 := miss_transfer (adj := adj) v (Wm G Q ρ y) (Nq Q x)
  have k2 := st_miss_Nq hQ hρ.le hv
  have k3 := st_sdiff (Wm G Q ρ y) (Nq Q x)
  have k4 := st_Nq_sub hρ hA hG h1
  have k5 := abs_le.1 (st_deg hρ hK hA (by linarith))
  have k6 : ρ ^ 2 * Fintype.card V ≤ ρ * Fintype.card V / 2000 := by
    have : (0 : ℝ) ≤ ρ * Fintype.card V := by positivity
    nlinarith
  rw [card_Nq] at k3
  linarith [(abs_le.1 hW).2, k5.2]

/-- Double counting of `j⁺(x, ·)`. -/
lemma st_sum_jp (x : V) : ∑ v, jp Q x v = ∑ y ∈ Nq Q x, be Q y := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
    (t := Nq Q x) (fun v y => Q v y)
  simp only [bipartiteAbove, bipartiteBelow, Nq, filter_filter] at this
  unfold jp be Nq; exact_mod_cast this

/-- Step (g): `α` is at least about half of `|W⁻|`. -/
lemma st_al_large (hK : 3 ≤ K) {t : ℝ} {x : V}
    (v2 : ∑ x' with G x x', |wp Q K x x' - wm Q K x x'| ≤ t)
    (v3 : ∑ x' with G x x', (ep Q K x x' + em Q K x x') ≤ t)
    (v4 : ∑ y with Q x y, max 0 (tt Q K x y / 2 - 1) ≤ t)
    (hbK : K ≤ (1 - ρ) * be Q x) : (#(Wm G Q ρ x) : ℝ) ≤ 2 * al Q x + 4 * t + 1 := by
  have hK0 : 0 < K := by linarith
  have hh : 0 < ha Q K x := ha_pos hK0 x
  have s1 : (#(Wm G Q ρ x) : ℝ) ≤ ∑ v ∈ Wm G Q ρ x, (jp Q x v / ha Q K x +
      (|wp Q K x v - wm Q K x v| + (ep Q K x v + em Q K x v))) := by
    rw [card_eq_sum_ones]; push_cast
    refine sum_le_sum fun v hv => ?_
    have h1 : wm Q K x v = 1 := min_eq_left (by
      rw [le_div_iff₀ hK0, one_mul]; exact hbK.trans (mem_filter.1 hv).2.2)
    have h2 := em_nonneg (Q := Q) hK0 x v
    have h3 : ep Q K x v = wp Q K x v - jp Q x v / ha Q K x := rfl
    have h4 := neg_abs_le (wp Q K x v - wm Q K x v)
    linarith
  rw [sum_add_distrib, sum_add_distrib] at s1
  have hs : Wm G Q ρ x ⊆ ({v | G x v} : Finset V) := fun v hv => by
    simp only [mem_filter, mem_univ, true_and]; exact (mem_filter.1 hv).2.1
  have s2 := (sum_le_sum_of_subset_of_nonneg hs fun v _ _ =>
    abs_nonneg (wp Q K x v - wm Q K x v)).trans v2
  have s3 := (sum_le_sum_of_subset_of_nonneg hs fun v _ _ =>
    add_nonneg (ep_nonneg (Q := Q) hK0 x v) (em_nonneg (Q := Q) hK0 x v)).trans v3
  have s4 : ∑ v ∈ Wm G Q ρ x, jp Q x v / ha Q K x ≤ ∑ v, jp Q x v / ha Q K x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => div_nonneg (jp_nonneg _ _) hh.le
  rw [← sum_div univ, st_sum_jp, sum_div (Nq Q x)] at s4
  have s5 : ∑ y ∈ Nq Q x, be Q y / ha Q K x ≤
      ∑ y ∈ Nq Q x, (2 * max 0 (tt Q K x y / 2 - 1) + (2 + 1 / ha Q K x)) := by
    refine sum_le_sum fun y hy => ?_
    have hy : Q x y := (mem_filter.1 hy).2
    have h1 := le_max_right 0 (tt Q K x y / 2 - 1)
    have h2 : 0 ≤ (al Q x - 1) / hb Q K y :=
      div_nonneg (by linarith [one_le_al hy]) (hb_pos hK0 y).le
    have h3 : tt Q K x y = (be Q y - 1) / ha Q K x + (al Q x - 1) / hb Q K y := rfl
    rw [sub_div] at h3
    linarith
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_Nq] at s5
  have s6 : al Q x * (1 / ha Q K x) ≤ 1 := by
    rw [mul_one_div, div_le_one hh]; exact al_le_ha x
  have v4' : ∑ y ∈ Nq Q x, max 0 (tt Q K x y / 2 - 1) ≤ t := v4
  linarith

/-- Steps (f), (g) and the conclusion, from the numbers. -/
lemma st_core (h : IsTour adj) (W1 W2 P2 W3 P3 A : Finset V) {u : ℝ} (hu : 1000 ≤ u)
    (hn : 2000 * u ≤ Fintype.card V)
    (e1 : ∀ v ∈ W1, (#(miss adj v W2) : ℝ) ≤ 15 * u)
    (e2 : ∀ v ∈ P2, (#(miss adj v W3) : ℝ) ≤ 15 * u)
    (eA : ∀ v ∈ P3, (#(miss adj v A) : ℝ) ≤ u)
    (hM : (#(univ \ (W1 ∪ W2 ∪ W3)) : ℝ) ≤ 52 * u)
    (d2 : (#(W2 \ P2) : ℝ) ≤ 17 * u) (d3 : (#(W3 \ P3) : ℝ) ≤ 17 * u)
    (hc : 600 * u ≤ #W2) (hc3 : 600 * u ≤ #W3)
    (s12 : |(#W1 : ℝ) - #W2| ≤ 24 * u) (s23 : |(#W2 : ℝ) - #W3| ≤ 41 * u)
    (sA : (#P3 : ℝ) - 11 * u ≤ #A) : DistLT adj univ (1000 * u * Fintype.card V) := by
  have hu0 : 0 ≤ u := by linarith
  have o12 : (#(W1 ∩ W2) : ℝ) ≤ 31 * u := by
    have := st_clique h (W1 ∩ W2) (m := 15 * u) (by linarith) fun v hv =>
      (miss_mono v inter_subset_right).trans (e1 v (mem_inter.1 hv).1)
    linarith
  have o23' : (#(P2 ∩ W3) : ℝ) ≤ 31 * u := by
    have := st_clique h (P2 ∩ W3) (m := 15 * u) (by linarith) fun v hv =>
      (miss_mono v inter_subset_right).trans (e2 v (mem_inter.1 hv).1)
    linarith
  have o23 : (#(W2 ∩ W3) : ℝ) ≤ 48 * u := by
    have := st_le_union (S := W2 ∩ W3) (A := P2 ∩ W3) (B := W2 \ P2) fun v hv => by
      simp only [mem_union, mem_inter, mem_sdiff] at hv ⊢; tauto
    linarith
  have c2 := st_le_union (S := W2) (A := W2 ∩ P2) (B := W2 \ P2) fun v hv => by
    simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have c3 := st_le_union (S := W3) (A := W3 ∩ P3) (B := W3 \ P3) fun v hv => by
    simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have o13 : (#(W1 ∩ W3) : ℝ) ≤ 16 * u := by
    refine st_bip_num (Nat.cast_nonneg _) (st_bip h (W1 ∩ W3) (W2 ∩ P2) (s := 15 * u) (t := 15 * u)
      (fun v hv => (miss_mono v inter_subset_left).trans (e1 v (mem_inter.1 hv).1))
      (fun v hv => (miss_mono v inter_subset_right).trans (e2 v (mem_inter.1 hv).2)))
      (by linarith) (by linarith) ?_
    have : 240 * u ≤ #(W2 ∩ P2) := by linarith
    nlinarith
  have A2 : (#(A ∩ (W2 ∩ P2)) : ℝ) ≤ 2 * u := by
    refine st_bip_num (Nat.cast_nonneg _) (st_bip h (A ∩ (W2 ∩ P2)) (W3 ∩ P3) (s := 15 * u) (t := u)
      (fun v hv => (miss_mono v inter_subset_left).trans
        (e2 v (mem_inter.1 (mem_inter.1 hv).2).2))
      (fun v hv => (miss_mono v inter_subset_left).trans (eA v (mem_inter.1 hv).2)))
      (by linarith) (by linarith) ?_
    have : 30 * u ≤ #(W3 ∩ P3) := by linarith
    nlinarith
  have A3 : (#(A ∩ (W3 ∩ P3)) : ℝ) ≤ 3 * u := by
    have := st_clique h (A ∩ (W3 ∩ P3)) hu0 fun v hv =>
      (miss_mono v inter_subset_left).trans (eA v (mem_inter.1 (mem_inter.1 hv).2).2)
    linarith
  have A1 : (#(A \ W1) : ℝ) ≤ 91 * u := by
    have k1 := st_le_union (S := A \ W1) (A := (A ∩ (W2 ∩ P2)) ∪ (W2 \ P2))
      (B := ((A ∩ (W3 ∩ P3)) ∪ (W3 \ P3)) ∪ (univ \ (W1 ∪ W2 ∪ W3))) fun v hv => by
        simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and] at hv ⊢; tauto
    have k2 := st_le_union (subset_refl ((A ∩ (W2 ∩ P2)) ∪ (W2 \ P2)))
    have k3 := st_le_union (subset_refl (((A ∩ (W3 ∩ P3)) ∪ (W3 \ P3)) ∪ (univ \ (W1 ∪ W2 ∪ W3))))
    have k4 := st_le_union (subset_refl ((A ∩ (W3 ∩ P3)) ∪ (W3 \ P3)))
    linarith
  have A4 := st_sdiff W1 A
  have A5 : (#(W3 ∩ P3) : ℝ) ≤ #P3 := st_mono inter_subset_right
  have s12' := abs_le.1 s12
  have s23' := abs_le.1 s23
  refine st_conclusion h W1 W2 P2 W3 P3 hu (by linarith) e1 e2 (fun v hv => ?_) hM d2 d3 o12 o23
    o13 s12 s23
  have := miss_transfer (adj := adj) v W1 A
  linarith [eA v hv]

end final

set_option maxHeartbeats 400000 in
/-- 3.5, steps (a), (d) to (g) and the conclusion. -/
theorem structure_of_local (hL : LocalStmt) : StructureStmt := by
  intro V _ adj G Q K ρ z lam μ x₁ x₂ x₃ h hs hi hQ hρ hρ1 hK hKn hG hz hlam _ hμ g1 g2 g3 a12 a23
  have hθ : 0 < ρ ^ 2 := by positivity
  have L := fun x gx => hL V adj G Q K ρ z μ x h hs hi hQ hρ hρ1 hK hKn (hG x) gx
  obtain ⟨c1, w1⟩ := (L x₁ g1).1 a12.a2
  obtain ⟨-, w2'⟩ := (L x₂ g2).1 a23.a2
  obtain ⟨c2, w2⟩ := (L x₂ g2).2.1 a12.a2'
  obtain ⟨d2', d2⟩ := (L x₂ g2).2.2 a23.a2 a12.a2'
  obtain ⟨c3, w3⟩ := (L x₃ g3).2.1 a23.a2'
  have ht : 27 ≤ ρ ^ 2 * (Fintype.card V : ℝ) := by linarith
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hun : 2000 * (ρ * (Fintype.card V : ℝ)) ≤ Fintype.card V := by nlinarith
  have htu : 2000 * (ρ ^ 2 * (Fintype.card V : ℝ)) ≤ ρ * Fintype.card V := by
    nlinarith [mul_le_mul_of_nonneg_left hun hρ.le]
  have e1 := st_beat hQ hρ hρ1 hK a12 (hG x₂) ht w2
  have e2 := st_beat hQ hρ hρ1 hK a23 (hG x₃) ht w3
  have hM := st_cover h hs hi hQ hz hlam hμ ht hG a12.arc a23.arc a12.val a23.val a12.a1 a23.a1
    _ _ _ c1 c2 c3
  have m1 := abs_le.1 (st_deg hρ hK a12 (by linarith))
  have m2 := abs_le.1 (st_deg hρ hK a23 (by linarith))
  have w1a := abs_le.1 w1
  have w2a := abs_le.1 w2
  have w2b := abs_le.1 w2'
  have w3a := abs_le.1 w3
  have r1 := st_sdiff (Wm G Q ρ x₂) (Wp G Q ρ x₂)
  have p1 : (0 : ℝ) ≤ #(Wm G Q ρ x₂ \ Wp G Q ρ x₂) := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ #(Wp G Q ρ x₂ \ Wm G Q ρ x₂) := Nat.cast_nonneg _
  have s12 : |(#(Wp G Q ρ x₁) : ℝ) - #(Wm G Q ρ x₂)| ≤ 24 * (ρ * Fintype.card V) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have s23 : |(#(Wm G Q ρ x₂) : ℝ) - #(Wm G Q ρ x₃)| ≤ 41 * (ρ * Fintype.card V) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have t1 := abs_le.1 s12
  have t2 := abs_le.1 s23
  have r2 : (Fintype.card V : ℝ) ≤ #(Wp G Q ρ x₁) + #(Wm G Q ρ x₂) + #(Wm G Q ρ x₃) +
      #(univ \ (Wp G Q ρ x₁ ∪ Wm G Q ρ x₂ ∪ Wm G Q ρ x₃)) := by
    have k1 := st_sdiff univ (Wp G Q ρ x₁ ∪ Wm G Q ρ x₂ ∪ Wm G Q ρ x₃)
    rw [sdiff_eq_empty_iff_subset.2 (subset_univ _), card_univ, card_empty, Nat.cast_zero] at k1
    have k2 := st_le_union (subset_refl (Wp G Q ρ x₁ ∪ Wm G Q ρ x₂ ∪ Wm G Q ρ x₃))
    have k3 := st_le_union (subset_refl (Wp G Q ρ x₁ ∪ Wm G Q ρ x₂))
    linarith
  have hb3 : K ≤ (1 - ρ) * be Q x₃ := by
    have := a23.a2'
    rw [div_le_iff₀ hθ] at this
    have b0 : 0 ≤ be Q x₃ := Nat.cast_nonneg _
    nlinarith [mul_nonneg b0 (show 0 ≤ 1 - ρ - ρ ^ 2 by nlinarith)]
  have v4 : ∑ y with Q x₃ y, max 0 (tt Q K x₃ y / 2 - 1) ≤ ρ ^ 2 * Fintype.card V :=
    le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_left _ _)) g3.v4
  have r3 := st_al_large (G := G) hK g3.v2 g3.v3 v4 hb3
  have ha3 : K / ρ ^ 2 ≤ al Q x₃ := by
    rw [div_le_iff₀ hθ]
    have : (Fintype.card V : ℝ) / 9 ≤ al Q x₃ := by linarith
    nlinarith
  obtain ⟨-, w3'⟩ := (L x₃ g3).1 ha3
  obtain ⟨-, d3⟩ := (L x₃ g3).2.2 ha3 a23.a2'
  have := st_core h (Wp G Q ρ x₁) (Wm G Q ρ x₂) (Wp G Q ρ x₂) (Wm G Q ρ x₃) (Wp G Q ρ x₃) (Nq Q x₃)
    (u := ρ * Fintype.card V) (by linarith) hun e1 e2 (fun v hv => st_miss_Nq hQ hρ.le hv)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) s12 s23
    (by rw [card_Nq]; linarith [(abs_le.1 w3').2])
  convert this using 1; ring

end LargeN
