module

public import LargeN.Interfaces

@[expose] public section

/-!
# The leave (Section 7.5)
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-- Fibre size after inserting an element. -/
lemma leave_ins {α β : Type} [DecidableEq α] (F : Finset α) (f : α → β) (e : α) (he : e ∉ F) (z : β) :
    #{a ∈ insert e F | f a = z} = #{a ∈ F | f a = z} + if f e = z then 1 else 0 := by
  rw [filter_insert]; split_ifs with h
  · rw [card_insert_of_notMem (by simp [he])]
  · rfl

/-- Fibre size after erasing an element. -/
lemma leave_era {α β : Type} [DecidableEq α] (F : Finset α) (f : α → β) (e : α) (he : e ∈ F) (z : β) :
    #{a ∈ F.erase e | f a = z} + (if f e = z then 1 else 0) = #{a ∈ F | f a = z} := by
  conv_rhs => rw [← insert_erase he]
  rw [leave_ins _ _ _ (notMem_erase e F)]

/-- `F` is a subgraph of `G` between `X` and `Y` with degrees at most the demands. -/
def LeaveP (X Y : Finset V) (G : V → V → Prop) (d d' : V → ℕ) (F : Finset (V × V)) : Prop :=
  (∀ e ∈ F, e.1 ∈ X ∧ e.2 ∈ Y ∧ G e.1 e.2) ∧ (∀ x ∈ X, #{e ∈ F | e.1 = x} ≤ d x) ∧
    ∀ y ∈ Y, #{e ∈ F | e.2 = y} ≤ d' y

/-- The elements that cannot be joined to a given vertex. -/
lemma leave_bad {α : Type} (Y : Finset V) (Q : V → Prop) (F : Finset α) (f : α → V) (m : ℕ)
    (h1 : #{y ∈ Y | ¬ Q y} ≤ m) (h2 : #F ≤ 4) :
    ∃ B : Finset V, #B ≤ m + 4 ∧ ∀ y ∈ Y, y ∉ B → Q y ∧ ∀ e ∈ F, f e ≠ y := by
  refine ⟨{y ∈ Y | ¬ Q y} ∪ F.image f, (card_union_le _ _).trans
    (add_le_add h1 (card_image_le.trans h2)), fun y hy hB => ?_⟩
  simp only [mem_union, mem_filter, mem_image, not_or, not_and, not_not, not_exists] at hB
  exact ⟨hB.1 hy, fun e he => hB.2 e he⟩

/-- Edges with an end in a small set. -/
lemma leave_few (F : Finset (V × V)) (f : V × V → V) (B : Finset V)
    (h : ∀ e ∈ F, #{a ∈ F | f a = f e} ≤ 4) : #{e ∈ F | f e ∈ B} ≤ 4 * #B := by
  refine card_le_mul_card_image_of_maps_to (f := f) (fun a ha => (mem_filter.1 ha).2) 4 ?_
  intro b _
  by_cases hb : ∃ e ∈ F, f e = b
  · obtain ⟨e, he, rfl⟩ := hb
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h e he)
  · rw [card_eq_zero.2]
    · omega
    · refine filter_eq_empty_iff.2 fun a ha hab => hb ⟨a, (mem_filter.1 ha).1, hab⟩

/-- A subgraph that misses some demand can be enlarged. -/
lemma leave_step (X Y : Finset V) (G : V → V → Prop) (d d' : V → ℕ) (m s : ℕ)
    (hd : ∀ x ∈ X, d x ≤ 4) (hd' : ∀ y ∈ Y, d' y ≤ 4)
    (hm : ∀ x ∈ X, #{y ∈ Y | ¬ G x y} ≤ m) (hm' : ∀ y ∈ Y, #{x ∈ X | ¬ G x y} ≤ m)
    (hs : ∑ x ∈ X, d x = s) (hs' : ∑ y ∈ Y, d' y = s) (hl : 12 * (m + 4) < s)
    (F : Finset (V × V)) (hF : LeaveP X Y G d d' F) (hc : #F < s) :
    ∃ F', LeaveP X Y G d d' F' ∧ #F < #F' := by
  obtain ⟨h1, h2, h3⟩ := hF
  have cX : #F = ∑ x ∈ X, #{e ∈ F | e.1 = x} :=
    card_eq_sum_card_fiberwise fun e he => (h1 e he).1
  have cY : #F = ∑ y ∈ Y, #{e ∈ F | e.2 = y} :=
    card_eq_sum_card_fiberwise fun e he => (h1 e he).2.1
  obtain ⟨x, hx, hxd⟩ : ∃ x ∈ X, #{e ∈ F | e.1 = x} < d x :=
    exists_lt_of_sum_lt (by rw [← cX, hs]; exact hc)
  obtain ⟨B, hB, hBQ⟩ := leave_bad Y (G x) {e ∈ F | e.1 = x} Prod.snd m (hm x hx)
    ((h2 x hx).trans (hd x hx))
  have nx : ∀ y ∈ Y, y ∉ B → G x y ∧ (x, y) ∉ F := fun y hy hyB =>
    ⟨(hBQ y hy hyB).1, fun h => (hBQ y hy hyB).2 (x, y) (mem_filter.2 ⟨h, rfl⟩) rfl⟩
  by_cases hdir : ∃ y ∈ Y, y ∉ B ∧ #{e ∈ F | e.2 = y} < d' y
  · obtain ⟨y, hy, hyB, hyd⟩ := hdir
    obtain ⟨g, nF⟩ := nx y hy hyB
    refine ⟨insert (x, y) F, ⟨?_, ?_, ?_⟩, by rw [card_insert_of_notMem nF]; omega⟩
    · intro e he
      rcases mem_insert.1 he with rfl | he
      · exact ⟨hx, hy, g⟩
      · exact h1 e he
    · intro z hz
      rw [leave_ins _ Prod.fst _ nF]; have := h2 z hz
      split_ifs with q
      · subst q; exact hxd
      · exact this
    · intro z hz
      rw [leave_ins _ Prod.snd _ nF]; have := h3 z hz
      split_ifs with q
      · subst q; exact hyd
      · exact this
  · push Not at hdir
    have hbig : s ≤ #F + 4 * (m + 4) := by
      have : ∑ y ∈ Y, d' y ≤ ∑ y ∈ Y, (#{e ∈ F | e.2 = y} + if y ∈ B then 4 else 0) := by
        refine sum_le_sum fun y hy => ?_
        split_ifs with q
        · have := hd' y hy; omega
        · exact hdir y hy q
      rw [sum_add_distrib, ← cY, hs', ← sum_filter, sum_const, smul_eq_mul] at this
      have h4 : #{y ∈ Y | y ∈ B} ≤ #B := card_le_card fun a ha => (mem_filter.1 ha).2
      omega
    obtain ⟨y, hy, hyd⟩ : ∃ y ∈ Y, #{e ∈ F | e.2 = y} < d' y :=
      exists_lt_of_sum_lt (by rw [← cY, hs']; exact hc)
    obtain ⟨C, hC, hCQ⟩ := leave_bad X (fun z => G z y) {e ∈ F | e.2 = y} Prod.fst m (hm' y hy)
      ((h3 y hy).trans (hd' y hy))
    have f1 := leave_few F Prod.snd B fun e he => (h3 _ (h1 e he).2.1).trans (hd' _ (h1 e he).2.1)
    have f2 := leave_few F Prod.fst C fun e he => (h2 _ (h1 e he).1).trans (hd _ (h1 e he).1)
    obtain ⟨⟨x', y'⟩, he, hyB, hxC⟩ : ∃ e ∈ F, e.2 ∉ B ∧ e.1 ∉ C := by
      by_contra hno
      push Not at hno
      have : F ⊆ {e ∈ F | e.2 ∈ B} ∪ {e ∈ F | e.1 ∈ C} := by
        intro e he
        by_cases q : e.2 ∈ B
        · exact mem_union_left _ (mem_filter.2 ⟨he, q⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨he, hno e he q⟩)
      have := (card_le_card this).trans (card_union_le _ _)
      omega
    obtain ⟨hx', hy', -⟩ := h1 _ he
    obtain ⟨g, nF⟩ := nx y' hy' hyB
    have g' := (hCQ x' hx' hxC).1
    have nF' : (x', y) ∉ F := fun h => (hCQ x' hx' hxC).2 _ (mem_filter.2 ⟨h, rfl⟩) rfl
    have nxx : x' ≠ x := by rintro rfl; exact nF he
    have n1 : (x', y) ∉ F.erase (x', y') := fun h => nF' (mem_of_mem_erase h)
    have n2 : (x, y') ∉ insert (x', y) (F.erase (x', y')) := by
      simp only [mem_insert, mem_erase, Prod.mk.injEq, not_or]
      exact ⟨fun h => nxx h.1.symm, fun h => nF h.2⟩
    refine ⟨insert (x, y') (insert (x', y) (F.erase (x', y'))), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      rcases mem_insert.1 he with rfl | he
      · exact ⟨hx, hy', g⟩
      rcases mem_insert.1 he with rfl | he
      · exact ⟨hx', hy, g'⟩
      · exact h1 e (mem_of_mem_erase he)
    · intro z hz
      rw [leave_ins _ Prod.fst _ n2, leave_ins _ Prod.fst _ n1, leave_era _ Prod.fst _ he]
      have := h2 z hz
      dsimp only
      split_ifs with q
      · subst q; exact hxd
      · exact this
    · intro z hz
      rw [leave_ins _ Prod.snd _ n2, leave_ins _ Prod.snd _ n1]
      have := h3 z hz
      have t := leave_era _ Prod.snd _ he z
      dsimp only at t ⊢
      by_cases q : y = z
      · subst q; rw [if_pos rfl]; omega
      · rw [if_neg q]; omega
    · rw [card_insert_of_notMem n2, card_insert_of_notMem n1, card_erase_of_mem he]
      have := card_pos.2 ⟨_, he⟩
      omega

/-- Degree demands at most `4` are realised in a nearly complete bipartite graph. -/
lemma leave_real (X Y : Finset V) (G : V → V → Prop) (d d' : V → ℕ) (m s : ℕ)
    (hd : ∀ x ∈ X, d x ≤ 4) (hd' : ∀ y ∈ Y, d' y ≤ 4)
    (hm : ∀ x ∈ X, #{y ∈ Y | ¬ G x y} ≤ m) (hm' : ∀ y ∈ Y, #{x ∈ X | ¬ G x y} ≤ m)
    (hs : ∑ x ∈ X, d x = s) (hs' : ∑ y ∈ Y, d' y = s) (hl : 12 * (m + 4) < s) :
    ∃ F : V → V → Prop, (∀ x y, F x y → x ∈ X ∧ y ∈ Y ∧ G x y) ∧
      (∀ x ∈ X, #{y ∈ Y | F x y} = d x) ∧ ∀ y ∈ Y, #{x ∈ X | F x y} = d' y := by
  obtain ⟨F, hF, hmax⟩ := exists_max_image {F ∈ (X ×ˢ Y).powerset | LeaveP X Y G d d' F} card
    ⟨∅, by simp [LeaveP]⟩
  replace hF := (mem_filter.1 hF).2
  have hge : s ≤ #F := by
    by_contra hc
    obtain ⟨F', hF', hlt⟩ := leave_step X Y G d d' m s hd hd' hm hm' hs hs' hl F hF (not_le.1 hc)
    refine absurd (hmax F' (mem_filter.2 ⟨mem_powerset.2 fun e he => ?_, hF'⟩)) (not_le.2 hlt)
    exact mem_product.2 ⟨(hF'.1 e he).1, (hF'.1 e he).2.1⟩
  obtain ⟨h1, h2, h3⟩ := hF
  have cX : #F = ∑ x ∈ X, #{e ∈ F | e.1 = x} :=
    card_eq_sum_card_fiberwise fun e he => (h1 e he).1
  have cY : #F = ∑ y ∈ Y, #{e ∈ F | e.2 = y} :=
    card_eq_sum_card_fiberwise fun e he => (h1 e he).2.1
  have eX := (sum_eq_sum_iff_of_le h2).1 (le_antisymm (sum_le_sum h2) (by omega))
  have eY := (sum_eq_sum_iff_of_le h3).1 (le_antisymm (sum_le_sum h3) (by omega))
  refine ⟨fun x y => (x, y) ∈ F, fun x y h => h1 _ h, fun x hx => ?_, fun y hy => ?_⟩
  · rw [← eX x hx]
    refine card_bij (fun y _ => (x, y)) ?_ ?_ ?_
    · intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.2, trivial⟩
    · intro a _ b _ h; exact (Prod.mk.inj h).2
    · rintro ⟨a, b⟩ h
      simp only [mem_filter] at h
      obtain ⟨h, rfl⟩ := h
      exact ⟨b, by simp only [mem_filter]; exact ⟨(h1 _ h).2.1, h⟩, rfl⟩
  · rw [← eY y hy]
    refine card_bij (fun x _ => (x, y)) ?_ ?_ ?_
    · intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.2, trivial⟩
    · intro a _ b _ h; exact (Prod.mk.inj h).1
    · rintro ⟨a, b⟩ h
      simp only [mem_filter] at h
      obtain ⟨h, rfl⟩ := h
      exact ⟨a, by simp only [mem_filter]; exact ⟨(h1 _ h).1, h⟩, rfl⟩

/-- Any total up to the sum of the capacities is attained. -/
lemma leave_split (A : Finset V) (d : V → ℕ) (t : ℕ) (h : t ≤ ∑ v ∈ A, d v) :
    ∃ e : V → ℕ, (∀ v, e v ≤ d v) ∧ ∑ v ∈ A, e v = t := by
  induction t with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ t ih =>
    obtain ⟨e, he, hs⟩ := ih (by omega)
    obtain ⟨v, hv, hlt⟩ : ∃ v ∈ A, e v < d v := exists_lt_of_sum_lt (by omega)
    refine ⟨fun u => e u + if u = v then 1 else 0, fun u => ?_, ?_⟩
    · have := he u
      dsimp only
      split_ifs with q
      · subst q; exact hlt
      · exact this
    · rw [sum_add_distrib, hs, sum_ite_eq' A v, if_pos hv]

/-- Degrees at most `4` with given parities and given sum. -/
lemma leave_deg (A : Finset V) (D : V → ℕ) (S : ℕ) (h1 : #A ≤ S) (h2 : S ≤ 3 * #A)
    (hp : (∑ v ∈ A, D v) % 2 = S % 2) :
    ∃ h : V → ℕ, (∀ v, h v ≤ 4 ∧ h v % 2 = D v % 2) ∧ ∑ v ∈ A, h v = S := by
  have hb : ∑ v ∈ A, D v % 2 ≤ #A := by
    simpa using sum_le_card_nsmul A (fun v => D v % 2) 1 fun v _ => by omega
  have hc : ∑ v ∈ A, (2 - D v % 2) + ∑ v ∈ A, D v % 2 = 2 * #A := by
    rw [← sum_add_distrib, sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
    intro v _; omega
  have hq : (∑ v ∈ A, D v % 2) % 2 = S % 2 := by rw [← hp, ← sum_nat_mod]
  obtain ⟨e, he, hs⟩ := leave_split A (fun v => 2 - D v % 2) ((S - ∑ v ∈ A, D v % 2) / 2) (by omega)
  refine ⟨fun v => D v % 2 + 2 * e v, fun v => ?_, ?_⟩
  · have := he v; dsimp only at this ⊢; omega
  · rw [sum_add_distrib, ← mul_sum, hs]; omega

/-- A symmetric irreflexive relation has an even number of ordered pairs. -/
lemma leave_even (B : Finset V) (G : V → V → Prop) (hG : ∀ x y, G x y → G y x)
    (hi : ∀ x, ¬ G x x) : Even (∑ v ∈ B, #{u ∈ B | G v u}) := by
  have e : ∑ v ∈ B, #{u ∈ B | G v u} = #{p ∈ B ×ˢ B | G p.1 p.2} := by
    simp only [card_filter, sum_product]
  rw [e, ← ZMod.natCast_eq_zero_iff_even, ← nsmul_one, ← sum_const]
  refine sum_involution (fun p _ => p.swap) (fun _ _ => by decide) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h _ q
    obtain rfl : y = x := (Prod.mk.inj q).1
    exact hi _ (mem_filter.1 h).2
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product, Prod.swap] at h ⊢
    exact ⟨h.1.symm, hG _ _ h.2⟩
  · intro p _; exact Prod.swap_swap p

/-- The numbers `L_ij`. -/
lemma leave_num (C0 C1 C2 L : ℕ) (h : (C0 + C1 + C2) % 2 = L % 2) (hL : 6 ≤ L) :
    ∃ l0 l1 l2 : ℕ, l0 % 2 = C0 % 2 ∧ l1 % 2 = C1 % 2 ∧ l2 % 2 = C2 % 2 ∧ l0 + l1 + l2 = L ∧
      (3 * l0 ≤ L + 6 ∧ L ≤ 3 * l0 + 6) ∧ (3 * l1 ≤ L + 6 ∧ L ≤ 3 * l1 + 6) ∧
      (3 * l2 ≤ L + 6 ∧ L ≤ 3 * l2 + 6) := by
  have : ∃ r0 r1 : ℕ, r0 ≤ 1 ∧ r1 ≤ r0 ∧ L = (L / 3 - (L / 3 + C0) % 2) + 2 * r0 +
      ((L / 3 - (L / 3 + C1) % 2) + 2 * r1) + (L / 3 - (L / 3 + C2) % 2) := by
    refine ⟨if L ≤ (L / 3 - (L / 3 + C0) % 2) + (L / 3 - (L / 3 + C1) % 2) +
      (L / 3 - (L / 3 + C2) % 2) then 0 else 1, if L ≤ (L / 3 - (L / 3 + C0) % 2) +
      (L / 3 - (L / 3 + C1) % 2) + (L / 3 - (L / 3 + C2) % 2) + 2 then 0 else 1, ?_, ?_, ?_⟩ <;>
    split_ifs <;> omega
  obtain ⟨r0, r1, a, b, e⟩ := this
  exact ⟨_, _, _, by omega, by omega, by omega, e.symm, by omega, by omega, by omega⟩

/-- Split a neighbourhood count by class. -/
lemma leave_cls (A : Finset V) (c : V → Fin 3) (Q : V → Prop) [DecidablePred Q]
    (i : Fin 3) :
    #{u ∈ A | Q u} = #{u ∈ {u ∈ A | c u = i} | Q u} + #{u ∈ {u ∈ A | c u = i + 1} | Q u} +
      #{u ∈ {u ∈ A | c u = i + 2} | Q u} := by
  simp only [card_filter, sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  have : ∀ a b : Fin 3, (a = b ∧ a ≠ b + 1 ∧ a ≠ b + 2) ∨ (a ≠ b ∧ a = b + 1 ∧ a ≠ b + 2) ∨
    (a ≠ b ∧ a ≠ b + 1 ∧ a = b + 2) := by decide
  rcases this (c u) i with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;>
    first
    | rw [if_pos h, if_neg h', if_neg h'', add_zero, add_zero]
    | rw [if_neg h, if_pos h', if_neg h'', add_zero, zero_add]
    | rw [if_neg h, if_neg h', if_pos h'', add_zero, zero_add]

/-- Counting pairs over two classes from either side. -/
lemma leave_swap (X Y : Finset V) (G : V → V → Prop) (hG : ∀ x y, G x y → G y x) :
    ∑ y ∈ Y, #{x ∈ X | G y x} = ∑ x ∈ X, #{y ∈ Y | G x y} := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := Y) G
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this]
  exact sum_congr rfl fun y _ => congrArg card (filter_congr fun x _ => ⟨hG _ _, hG _ _⟩)

/-- Ordered cross pairs are twice the pairs from each class to the next one. -/
lemma leave_cross (A : Finset V) (c : V → Fin 3) (G : V → V → Prop)
    (hG : ∀ x y, G x y → G y x) :
    #{p ∈ A ×ˢ A | G p.1 p.2 ∧ c p.1 ≠ c p.2} =
      2 * ∑ i, ∑ v ∈ {v ∈ A | c v = i}, #{u ∈ {u ∈ A | c u = i + 1} | G v u} := by
  have e : #{p ∈ A ×ˢ A | G p.1 p.2 ∧ c p.1 ≠ c p.2} =
      ∑ v ∈ A, #{u ∈ A | G v u ∧ c v ≠ c u} := by
    simp only [card_filter, sum_product]
  have f : ∀ i, ∑ v ∈ {v ∈ A | c v = i}, #{u ∈ A | G v u ∧ c v ≠ c u} =
      ∑ v ∈ {v ∈ A | c v = i}, #{u ∈ {u ∈ A | c u = i + 1} | G v u} +
      ∑ v ∈ {v ∈ A | c v = i + 2}, #{u ∈ {u ∈ A | c u = i} | G v u} := by
    intro i
    rw [leave_swap {v ∈ A | c v = i} {v ∈ A | c v = i + 2} G hG, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨-, rfl⟩ := mem_filter.1 hv
    have n1 : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 := by decide
    refine (leave_cls A c (fun u => G v u ∧ c v ≠ c u) (c v)).trans ?_
    rw [card_eq_zero.2, zero_add]
    · congr 2 <;> refine filter_congr fun u hu => ?_ <;> rw [(mem_filter.1 hu).2]
      · exact and_iff_left (n1 _).1
      · exact and_iff_left (n1 _).2
    · exact filter_eq_empty_iff.2 fun u hu h => h.2 (mem_filter.1 hu).2.symm
  rw [e, ← sum_fiberwise A c, sum_congr rfl fun i _ => f i]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
  ring

/-- The leave, from the integer data. -/
lemma leave_main (A : Finset V) (c : V → Fin 3) (G : V → V → Prop) (L m : ℕ)
    (hG : ∀ x y, G x y → G y x) (hi : ∀ x, ¬ G x x)
    (hm : ∀ v ∈ A, #{u ∈ A | u ≠ v ∧ ¬ G v u} ≤ m)
    (h1 : ∀ i, 3 * #{v ∈ A | c v = i} + 12 ≤ 2 * L)
    (h2 : ∀ i, 2 * L + 12 ≤ 9 * #{v ∈ A | c v = i}) (hl : 36 * (m + 4) + 6 < L)
    (hC : #{p ∈ A ×ˢ A | G p.1 p.2 ∧ c p.1 ≠ c p.2} % 4 = (2 * L) % 4) :
    ∃ F : V → V → Prop, (∀ x y, F x y → F y x) ∧
      (∀ x y, F x y → x ∈ A ∧ y ∈ A ∧ G x y ∧ c x ≠ c y) ∧
      (∀ v ∈ A, #{u ∈ A | F v u} ≤ 4 ∧ #{u ∈ A | F v u} % 2 = #{u ∈ A | G v u} % 2) ∧
      #{p ∈ A ×ˢ A | F p.1 p.2} = 2 * L := by
  have a1 : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 ∧ a + 1 + 2 = a ∧ a + 2 + 1 = a := by
    decide
  set K : Fin 3 → Finset V := fun i => {v ∈ A | c v = i} with hK
  have mK : ∀ i v, v ∈ K i ↔ v ∈ A ∧ c v = i := fun i v => mem_filter
  set C : Fin 3 → ℕ := fun i => ∑ v ∈ K i, #{u ∈ K (i + 1) | G v u} with hCd
  have hT := leave_cross A c G hG
  change _ = 2 * ∑ i, C i at hT
  rw [Fin.sum_univ_three] at hT
  obtain ⟨l, hl2, hls, hlb⟩ : ∃ l : Fin 3 → ℕ, (∀ i, l i % 2 = C i % 2) ∧ ∑ i, l i = L ∧
      ∀ i, 3 * l i ≤ L + 6 ∧ L ≤ 3 * l i + 6 := by
    obtain ⟨l0, l1, l2, p0, p1, p2, s, b0, b1, b2⟩ :=
      leave_num (C 0) (C 1) (C 2) L (by omega) (by omega)
    refine ⟨![l0, l1, l2], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · rw [Fin.sum_univ_three]; exact s
    · intro i; fin_cases i <;> assumption
  have par : ∀ i, (∑ v ∈ K i, #{u ∈ A | G v u}) % 2 = (l i + l (i + 2)) % 2 := by
    intro i
    have e : ∑ v ∈ K i, #{u ∈ A | G v u} =
        ∑ v ∈ K i, #{u ∈ K i | G v u} + C i + C (i + 2) := by
      have : C (i + 2) = ∑ v ∈ K i, #{u ∈ K (i + 2) | G v u} := by
        simp only [hCd]; rw [(a1 i).2.2.2.2]; exact leave_swap _ _ G hG
      rw [this, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => leave_cls A c _ i
    have := Nat.even_iff.1 (leave_even (K i) G hG hi)
    have := hl2 i; have := hl2 (i + 2)
    omega
  have hh : ∀ i, ∃ h : V → ℕ, (∀ v, h v ≤ 4 ∧ h v % 2 = #{u ∈ A | G v u} % 2) ∧
      ∑ v ∈ K i, h v = l i + l (i + 2) := by
    intro i
    have := h1 i; have := h2 i; have := hlb i; have := hlb (i + 2)
    exact leave_deg (K i) _ _ (by simp only [hK]; omega) (by simp only [hK]; omega) (par i)
  choose h hh4 hhs using hh
  have hp : ∀ i, ∃ p : V → ℕ, (∀ v, p v ≤ h i v) ∧ ∑ v ∈ K i, p v = l i := fun i =>
    leave_split (K i) (h i) (l i) (by rw [hhs]; omega)
  choose p hpl hps using hp
  have hr : ∀ i, ∃ F : V → V → Prop, (∀ x y, F x y → x ∈ K i ∧ y ∈ K (i + 1) ∧ G x y) ∧
      (∀ x ∈ K i, #{y ∈ K (i + 1) | F x y} = p i x) ∧
      ∀ y ∈ K (i + 1), #{x ∈ K i | F x y} = h (i + 1) y - p (i + 1) y := by
    intro i
    refine leave_real (K i) (K (i + 1)) G (p i) (fun v => h (i + 1) v - p (i + 1) v) m (l i)
      (fun v _ => (hpl i v).trans (hh4 i v).1)
      (fun v _ => (Nat.sub_le _ _).trans (hh4 (i + 1) v).1) ?_ ?_ (hps i) ?_ ?_
    · intro x hx
      obtain ⟨hxA, hxc⟩ := (mK _ _).1 hx
      refine (card_le_card fun y hy => ?_).trans (hm x hxA)
      obtain ⟨hy, g⟩ := mem_filter.1 hy
      obtain ⟨hyA, hyc⟩ := (mK _ _).1 hy
      refine mem_filter.2 ⟨hyA, ?_, g⟩
      rintro rfl; exact (a1 i).1 (hxc.symm.trans hyc)
    · intro x hx
      obtain ⟨hxA, hxc⟩ := (mK _ _).1 hx
      refine (card_le_card fun y hy => ?_).trans (hm x hxA)
      obtain ⟨hy, g⟩ := mem_filter.1 hy
      obtain ⟨hyA, hyc⟩ := (mK _ _).1 hy
      refine mem_filter.2 ⟨hyA, ?_, fun g' => g (hG _ _ g')⟩
      rintro rfl; exact (a1 i).1 (hyc.symm.trans hxc)
    · rw [sum_tsub_distrib _ fun v _ => hpl (i + 1) v, hhs, hps, (a1 i).2.2.2.1]; omega
    · have := hlb i; omega
  choose Φ hΦ hrow hcol using hr
  have hdeg : ∀ v ∈ A, #{u ∈ A | ∃ i, Φ i v u ∨ Φ i u v} = h (c v) v := by
    intro v hv
    obtain ⟨n1, n2, n3, e1, e2⟩ := a1 (c v)
    have hvK : v ∈ K (c v) := (mK _ _).2 ⟨hv, rfl⟩
    have r := hrow (c v) v hvK
    have t := hcol (c v + 2) v (by rw [e2]; exact hvK)
    rw [e2] at t
    refine (leave_cls A c (fun u => ∃ i, Φ i v u ∨ Φ i u v) (c v)).trans ?_
    rw [card_eq_zero.2, zero_add]
    · have := hpl (c v) v
      have u1 : #{u ∈ {u ∈ A | c u = c v + 1} | ∃ i, Φ i v u ∨ Φ i u v} = p (c v) v := by
        rw [← r]; refine congrArg card (filter_congr fun u hu => ⟨?_, fun q => ⟨_, Or.inl q⟩⟩)
        have hu := (mem_filter.1 hu).2
        rintro ⟨i, q | q⟩
        · obtain ⟨a, -, -⟩ := hΦ i _ _ q
          rwa [((mK _ _).1 a).2]
        · obtain ⟨a, b, -⟩ := hΦ i _ _ q
          have a := ((mK _ _).1 a).2; have b := ((mK _ _).1 b).2
          exfalso; clear * - hu a b; revert hu a b
          generalize c u = x; generalize c v = y; revert x y i; decide
      have u2 : #{u ∈ {u ∈ A | c u = c v + 2} | ∃ i, Φ i v u ∨ Φ i u v} =
          h (c v) v - p (c v) v := by
        rw [← t]; refine congrArg card (filter_congr fun u hu => ⟨?_, fun q => ⟨_, Or.inr q⟩⟩)
        have hu := (mem_filter.1 hu).2
        rintro ⟨i, q | q⟩
        · obtain ⟨a, b, -⟩ := hΦ i _ _ q
          have a := ((mK _ _).1 a).2; have b := ((mK _ _).1 b).2
          exfalso; clear * - hu a b; revert hu a b
          generalize c u = x; generalize c v = y; revert x y i; decide
        · obtain ⟨a, -, -⟩ := hΦ i _ _ q
          rwa [← hu, ((mK _ _).1 a).2]
      rw [u1, u2]; omega
    · refine filter_eq_empty_iff.2 fun u hu => ?_
      have hu := (mem_filter.1 hu).2
      rintro ⟨i, q | q⟩ <;>
      · obtain ⟨a, b, -⟩ := hΦ i _ _ q
        have a := ((mK _ _).1 a).2; have b := ((mK _ _).1 b).2
        clear * - hu a b; revert hu a b
        generalize c u = x; generalize c v = y; revert x y i; decide
  refine ⟨fun x y => ∃ i, Φ i x y ∨ Φ i y x, fun x y ⟨i, q⟩ => ⟨i, q.symm⟩, ?_, ?_, ?_⟩
  · rintro x y ⟨i, q | q⟩ <;> obtain ⟨a, b, g⟩ := hΦ i _ _ q <;>
      obtain ⟨a, a'⟩ := (mK _ _).1 a <;> obtain ⟨b, b'⟩ := (mK _ _).1 b
    · exact ⟨a, b, g, by rw [a', b']; exact (a1 i).1⟩
    · exact ⟨b, a, hG _ _ g, by rw [a', b']; exact (a1 i).1.symm⟩
  · intro v hv
    simp only [hdeg v hv]; exact hh4 _ v
  · have e : #{p ∈ A ×ˢ A | ∃ i, Φ i p.1 p.2 ∨ Φ i p.2 p.1} =
        ∑ v ∈ A, #{u ∈ A | ∃ i, Φ i v u ∨ Φ i u v} := by
      simp only [card_filter, sum_product]
    have f : ∀ i, ∑ v ∈ A with c v = i, h (c v) v = l i + l (i + 2) := fun i => by
      rw [← hhs i]; exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]
    refine Eq.trans (b := ∑ v ∈ A, #{u ∈ A | ∃ i, Φ i v u ∨ Φ i u v}) (by convert e) ?_
    rw [sum_congr rfl hdeg, ← sum_fiberwise A c, sum_congr rfl fun i _ => f i]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add] at hls ⊢
    omega

/-- 7.5, the leave. -/
theorem leave : LeaveStmt := by
  refine ⟨100000, fun V A c G L hG hi hn hc hm h1 h2 hC => ?_⟩
  have hcl : ∀ i, 97 * #A ≤ 300 * #{v ∈ A | c v = i} := by
    intro i
    have := (abs_le.1 (hc i)).1
    have : (97 * #A : ℝ) ≤ 300 * #{v ∈ A | c v = i} := by linarith
    exact_mod_cast this
  have hL : 10 * L ≤ 11 * #A := by
    have : (10 * L : ℝ) ≤ 11 * #A := by linarith
    exact_mod_cast this
  refine leave_main A c G L (#A / 1000) hG hi (fun v hv => ?_) (fun i => ?_) (fun i => ?_) ?_ hC
  · have := hm v hv
    have : (#{u ∈ A | u ≠ v ∧ ¬ G v u} * 1000 : ℝ) ≤ #A := by linarith
    exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by exact_mod_cast this)
  · have := h1 i; omega
  · have := hcl i; omega
  · have := h1 0; have := hcl 0; omega

end LargeN
