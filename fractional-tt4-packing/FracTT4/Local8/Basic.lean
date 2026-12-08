module

public import FracTT4.Defs
public import FracTT4.DualCert
public import FracTT4.Local8.Check

@[expose] public section

/-!
# The eight-vertex local lemma: checkers and their soundness

* The computable checkers live in `Local8.Check` (core Lean only).
* Hand proofs: weak duality for the local LP (`weakDual`), relabeling invariance (`good_rel`),
  soundness of `check` (`good_of_check`), and coverage of all labeled tournaments by the census
  (`cov_base`, `cov_step`).
-/

namespace FracTT4.L8

open Finset

/-! ## Generic list and Bool lemmas -/

theorem lsum_eq {α : Type} (f : α → ℕ) : ∀ l : List α, lsum f l = (l.map f).sum
  | [] => rfl
  | a :: l => by
      show f a + lsum f l = _
      rw [lsum_eq f l]; simp

theorem lsum_one {α : Type} (l : List α) : lsum (fun _ => 1) l = l.length := by
  rw [lsum_eq]; simp

theorem lall_iff {α : Type} {f : α → Bool} :
    ∀ {l : List α}, lall f l = true ↔ ∀ x ∈ l, f x = true
  | [] => by show (true = true) ↔ _; simp
  | a :: l => by
      show (f a && lall f l) = true ↔ _
      rw [Bool.and_eq_true, lall_iff]; simp

theorem lany_iff {α : Type} {f : α → Bool} :
    ∀ {l : List α}, lany f l = true ↔ ∃ x ∈ l, f x = true
  | [] => by show (false = true) ↔ _; simp
  | a :: l => by
      show (f a || lany f l) = true ↔ _
      rw [Bool.or_eq_true, lany_iff]; simp

theorem allIdx_sound {α : Type} {f : Nat → α → Bool} :
    ∀ {l : List α} {i : Nat}, allIdx f l i = true →
      ∀ k, i ≤ k → k < i + l.length → ∃ a, f k a = true
  | [], i, _, k, h1, h2 => by simp at h2; omega
  | a :: as, i, h, k, h1, h2 => by
      have h' : (f i a && allIdx f as (i + 1)) = true := h
      rw [Bool.and_eq_true] at h'
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact ⟨a, h'.1⟩
      · exact allIdx_sound h'.2 k h1 (by simp at h2; omega)

theorem getD_mem {α : Type} : ∀ {l : List α} {k : ℕ} (d : α), k < l.length → l.getD k d ∈ l
  | [], _, _, h => by simp at h
  | a :: l, 0, _, _ => by simp
  | a :: l, k + 1, d, h => by
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem _ (getD_mem d (by simpa using h))

theorem list_sum_getD {α : Type} (d : α) (g : α → ℕ) :
    ∀ l : List α, (l.map g).sum = ∑ k ∈ Finset.range l.length, g (l.getD k d)
  | [] => by simp
  | a :: l => by
      rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
        list_sum_getD d g l]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem sum_erase7 (F : ℕ → ℝ) :
    ∑ u ∈ (univ : Finset (Fin 8)).erase 7, F u = ∑ u ∈ Finset.range 7, F u := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_eight]
  simp [Finset.sum_range_succ] <;> ring

theorem blt_eq_decide (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp

theorem mem_pairs : ∀ i j : Fin 8, i < j → ((i : ℕ), (j : ℕ)) ∈ pairs := by decide +kernel

theorem mem_range8 : ∀ i < 8, i ∈ range8 := by decide +kernel

/-- Bits: every Boolean pattern on `{0,…,k-1}` is the low part of some `m < 2^k`. -/
theorem exists_mask (f : ℕ → Bool) : ∀ k, ∃ m < 2 ^ k, ∀ i < k, m.testBit i = f i
  | 0 => ⟨0, by norm_num, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1 => by
      obtain ⟨m, hm, h⟩ := exists_mask f k
      refine ⟨if f k then 2 ^ k + m else m, ?_, ?_⟩
      · rw [pow_succ]; split_ifs <;> omega
      · intro i hi
        rcases Nat.lt_or_ge i k with hik | hik
        · split_ifs
          · rw [Nat.testBit_two_pow_add_gt hik]; exact h i hik
          · exact h i hik
        · have hik' : i = k := by omega
          subst hik'
          split_ifs with hf
          · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm, hf]
          · simp [Nat.testBit_lt_two_pow hm, hf]

def fin8 (n : ℕ) : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by norm_num)⟩

theorem fin8_val (i : Fin 8) : fin8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-! ## Tournaments: basic facts and relabeling -/

theorem asymm {n : ℕ} (T : Tournament n) {u v : Fin n} (h : T.adj u v) : ¬ T.adj v u := by
  intro h'
  by_cases huv : u = v
  · subst huv; exact T.irrefl _ h
  · exact ((T.tour u v huv).1 h) h'

theorem ne7_of_lt {a b : Fin 8} (h : a < b) : a ≠ 7 := by
  intro h7; subst h7; revert b; decide

/-- A chain `A → B → C → D` with all six forward arcs spans a TT4. -/
theorem tt4_chain (T : Tournament 8) {A B C D : Fin 8} (hAB : T.adj A B) (hAC : T.adj A C)
    (hAD : T.adj A D) (hBC : T.adj B C) (hBD : T.adj B D) (hCD : T.adj C D) :
    ({A, B, C, D} : Finset (Fin 8)) ∈ tt4 T := by
  have ne : ∀ {u v : Fin 8}, T.adj u v → u ≠ v := fun h e => T.irrefl _ (e ▸ h)
  simp only [tt4, Finset.mem_filter, Finset.mem_univ, true_and, IsTT4]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (ne hCD)]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals first | exact ⟨ne hAB, ne hAC, ne hAD⟩ | exact ⟨ne hBC, ne hBD⟩
  · intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl <;>
      first
      | assumption
      | exact absurd hxy (asymm T ‹_›)
      | exact absurd hyz (asymm T ‹_›)
      | exact absurd hxy (T.irrefl _)
      | exact absurd hyz (T.irrefl _)

theorem tourB_of (T : Tournament 8) [DecidableRel T.adj] : IsTourB (fun i j => decide (T.adj i j)) := by
  refine ⟨fun u => by simp [T.irrefl u], fun u v huv => ?_⟩
  by_cases h : T.adj v u
  · have h' : ¬ T.adj u v := asymm T h
    simp [h, h']
  · have h' : T.adj u v := (T.tour u v huv).2 h
    simp [h, h']

/-- Relabel a tournament along a permutation. -/
def rel (T : Tournament 8) (σ : Equiv.Perm (Fin 8)) : Tournament 8 where
  adj a b := T.adj (σ a) (σ b)
  irrefl a := T.irrefl (σ a)
  tour a b h := T.tour (σ a) (σ b) (σ.injective.ne h)

def rely (y : Fin 8 × Fin 8 → ℝ) (σ : Equiv.Perm (Fin 8)) : Fin 8 × Fin 8 → ℝ :=
  fun e => y (σ e.1, σ e.2)

section Real

open scoped Classical

theorem inside_eq (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) (X : Finset (Fin 8)) :
    inside T y X = ∑ e, if e.1 ∈ X ∧ e.2 ∈ X ∧ T.adj e.1 e.2 then y e else 0 := by
  have h : arcsIn T X =
      univ.filter (fun e : Fin 8 × Fin 8 => e.1 ∈ X ∧ e.2 ∈ X ∧ T.adj e.1 e.2) := by
    ext e; simp [arcsIn, and_assoc]
  rw [inside, h, Finset.sum_filter]

theorem link_eq (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) (v : Fin 8) :
    link T y v = ∑ e, if T.adj e.1 e.2 ∧ (e.1 = v ∨ e.2 = v) then y e else 0 := by
  have h : (arcsIn T univ).filter (fun e => e.1 = v ∨ e.2 = v) =
      univ.filter (fun e : Fin 8 × Fin 8 => T.adj e.1 e.2 ∧ (e.1 = v ∨ e.2 = v)) := by
    ext e; simp [arcsIn]
  rw [link, h, Finset.sum_filter]

theorem sum_rel (σ : Equiv.Perm (Fin 8)) (F : Fin 8 × Fin 8 → ℝ) :
    ∑ e : Fin 8 × Fin 8, F (σ e.1, σ e.2) = ∑ e : Fin 8 × Fin 8, F e :=
  Equiv.sum_comp (σ.prodCongr σ) F

theorem inside_rel (T : Tournament 8) (σ : Equiv.Perm (Fin 8)) (y : Fin 8 × Fin 8 → ℝ)
    (X : Finset (Fin 8)) : inside (rel T σ) (rely y σ) X = inside T y (X.map σ.toEmbedding) := by
  rw [inside_eq, inside_eq]
  refine Eq.trans ?_ (sum_rel σ _)
  apply Finset.sum_congr rfl
  intro e _
  exact if_congr (by simp [rel, Finset.mem_map_equiv]) rfl rfl

theorem link_rel (T : Tournament 8) (σ : Equiv.Perm (Fin 8)) (y : Fin 8 × Fin 8 → ℝ) (u : Fin 8) :
    link (rel T σ) (rely y σ) u = link T y (σ u) := by
  rw [link_eq, link_eq]
  refine Eq.trans ?_ (sum_rel σ _)
  apply Finset.sum_congr rfl
  intro e _
  exact if_congr (by simp [rel]) rfl rfl

theorem erase_map (σ : Equiv.Perm (Fin 8)) (u : Fin 8) :
    (univ.erase u).map σ.toEmbedding = univ.erase (σ u) := by
  ext b; simp [Finset.mem_map_equiv, Equiv.symm_apply_eq]

theorem tt4_rel {T : Tournament 8} {σ : Equiv.Perm (Fin 8)} {Q : Finset (Fin 8)}
    (h : Q ∈ tt4 (rel T σ)) : Q.map σ.toEmbedding ∈ tt4 T := by
  simp only [tt4, Finset.mem_filter, Finset.mem_univ, true_and, IsTT4] at h ⊢
  refine ⟨by rw [Finset.card_map]; exact h.1, ?_⟩
  intro a ha b hb c hc hab hbc
  rw [Finset.mem_map_equiv] at ha hb hc
  have := h.2 _ ha _ hb _ hc (by simpa [rel] using hab) (by simpa [rel] using hbc)
  simpa [rel] using this

theorem cover_rel {T : Tournament 8} {σ : Equiv.Perm (Fin 8)} {y : Fin 8 × Fin 8 → ℝ}
    (h : IsCover T y) : IsCover (rel T σ) (rely y σ) := by
  refine ⟨fun e => h.1 _, fun Q hQ => ?_⟩
  have h2 := h.2 _ (tt4_rel hQ)
  have h3 : (∑ e ∈ arcsIn (rel T σ) Q, rely y σ e) =
      ∑ e ∈ arcsIn T (Q.map σ.toEmbedding), y e := inside_rel T σ y Q
  rw [h3]; exact h2

/-- The local statement at a marked vertex. -/
def Good (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) (v : Fin 8) : Prop :=
  IsCover T y → (∀ u, inside T y (univ.erase v) ≤ inside T y (univ.erase u)) → 3 / 4 ≤ link T y v

theorem good_rel {T : Tournament 8} {y : Fin 8 × Fin 8 → ℝ} {σ : Equiv.Perm (Fin 8)} {v : Fin 8}
    (h : Good (rel T σ) (rely y σ) v) : Good T y (σ v) := by
  intro hc hmin
  have := h (cover_rel hc) (fun u => by
    rw [inside_rel, inside_rel, erase_map σ, erase_map σ]; exact hmin (σ u))
  rwa [link_rel] at this

theorem local8_of_good7 (h : ∀ T y, Good T y 7) : Local8 := by
  intro T y v
  have := good_rel (σ := Equiv.swap v 7) (h (rel T (Equiv.swap v 7)) (rely y (Equiv.swap v 7)))
  rw [Equiv.swap_apply_right] at this
  exact this

theorem swapCoef_comm (u a b : Fin 8) : swapCoef u a b = swapCoef u b a := by
  unfold swapCoef
  by_cases h1 : a = u <;> by_cases h2 : b = u <;> by_cases h3 : a = 7 <;> by_cases h4 : b = 7 <;>
    simp [h1, h2, h3, h4]

/-- **Weak duality** for the local LP at the mark `7`. -/
theorem weakDual (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) (hc : IsCover T y)
    (hmin : ∀ u, inside T y (univ.erase 7) ≤ inside T y (univ.erase u))
    {ι : Type} (I : Finset ι) (Q : ι → Finset (Fin 8)) (w : ι → ℝ) (ν : Fin 8 → ℝ)
    (hQ : ∀ k ∈ I, Q k ∈ tt4 T) (hw : ∀ k ∈ I, 0 ≤ w k) (hν : ∀ u, 0 ≤ ν u)
    (hcoef : ∀ i j : Fin 8, i < j →
      (∑ k ∈ I, if i ∈ Q k ∧ j ∈ Q k then w k else 0) +
        (∑ u ∈ univ.erase (7 : Fin 8), ν u * (swapCoef u i j : ℝ)) ≤ if j = 7 then 1 else 0)
    (hval : 3 / 4 ≤ ∑ k ∈ I, w k) : 3 / 4 ≤ link T y 7 := by
  set E := (univ : Finset (Fin 8)).erase 7 with hE
  let X : Fin 8 × Fin 8 → ℝ := fun e => ∑ k ∈ I, if e.1 ∈ Q k ∧ e.2 ∈ Q k then w k else 0
  let Y : Fin 8 × Fin 8 → ℝ := fun e => ∑ u ∈ E, ν u * (swapCoef u e.1 e.2 : ℝ)
  -- the dual row inequality, arc by arc
  have hEarc : ∀ e : Fin 8 × Fin 8, T.adj e.1 e.2 →
      X e + Y e ≤ if e.1 = 7 ∨ e.2 = 7 then 1 else 0 := by
    rintro ⟨a, b⟩ hab
    have hne : a ≠ b := fun h => T.irrefl a (h ▸ hab)
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hcoef a b h
      have ha7 := ne7_of_lt h
      simp only [X, Y]
      simpa [ha7] using h1
    · have h1 := hcoef b a h
      have hb7 := ne7_of_lt h
      have hX : X (a, b) = ∑ k ∈ I, if b ∈ Q k ∧ a ∈ Q k then w k else 0 := by
        apply Finset.sum_congr rfl; intro k _
        by_cases ha : a ∈ Q k <;> by_cases hb : b ∈ Q k <;> simp [ha, hb]
      have hY : Y (a, b) = ∑ u ∈ E, ν u * (swapCoef u b a : ℝ) := by
        apply Finset.sum_congr rfl; intro u _; rw [swapCoef_comm]
      rw [hX, hY]
      simpa [hb7] using h1
  have hlink : ∑ e, (if T.adj e.1 e.2 then (X e + Y e) * y e else 0) ≤ link T y 7 := by
    rw [link_eq]
    apply Finset.sum_le_sum
    intro e _
    by_cases hadj : T.adj e.1 e.2
    · have h := hEarc e hadj
      have hy := hc.1 e
      rw [if_pos hadj]
      rcases em (e.1 = 7 ∨ e.2 = 7) with h7 | h7
      · rw [if_pos ⟨hadj, h7⟩]; rw [if_pos h7] at h; nlinarith
      · rw [if_neg (fun h' => h7 h'.2)]; rw [if_neg h7] at h; nlinarith
    · simp [hadj]
  have hsplit : ∑ e, (if T.adj e.1 e.2 then (X e + Y e) * y e else 0) =
      (∑ e, if T.adj e.1 e.2 then X e * y e else 0) +
        ∑ e, (if T.adj e.1 e.2 then Y e * y e else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  have hXk : ∀ k ∈ I, w k * inside T y (Q k) =
      ∑ e, (if T.adj e.1 e.2 then (if e.1 ∈ Q k ∧ e.2 ∈ Q k then w k else 0) * y e else 0) := by
    intro k _
    rw [inside_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h1 : e.1 ∈ Q k <;> by_cases h2 : e.2 ∈ Q k <;> by_cases h3 : T.adj e.1 e.2 <;>
      simp [h1, h2, h3]
  have hX : ∑ e, (if T.adj e.1 e.2 then X e * y e else 0) = ∑ k ∈ I, w k * inside T y (Q k) := by
    rw [Finset.sum_congr rfl hXk, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h3 : T.adj e.1 e.2
    · simp [h3, X, Finset.sum_mul]
    · simp [h3]
  have hYu : ∀ u ∈ E, ν u * (inside T y (univ.erase u) - inside T y (univ.erase 7)) =
      ∑ e, (if T.adj e.1 e.2 then ν u * (swapCoef u e.1 e.2 : ℝ) * y e else 0) := by
    intro u _
    rw [inside_eq, inside_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h3 : T.adj e.1 e.2
    · simp only [h3, and_true, if_true, Finset.mem_erase, Finset.mem_univ, swapCoef]
      split_ifs <;> simp <;> ring
    · simp [h3]
  have hY : ∑ e, (if T.adj e.1 e.2 then Y e * y e else 0) =
      ∑ u ∈ E, ν u * (inside T y (univ.erase u) - inside T y (univ.erase 7)) := by
    rw [Finset.sum_congr rfl hYu, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h3 : T.adj e.1 e.2
    · simp [h3, Y, Finset.sum_mul]
    · simp [h3]
  have hXlb : ∑ k ∈ I, w k ≤ ∑ k ∈ I, w k * inside T y (Q k) := by
    apply Finset.sum_le_sum
    intro k hk
    exact le_mul_of_one_le_right (hw k hk) (hc.2 _ (hQ k hk))
  have hYlb : 0 ≤ ∑ u ∈ E, ν u * (inside T y (univ.erase u) - inside T y (univ.erase 7)) := by
    apply Finset.sum_nonneg
    intro u _
    exact mul_nonneg (hν u) (sub_nonneg.2 (hmin u))
  linarith [hlink, hsplit, hX, hY, hXlb, hYlb, hval]

/-! ## Soundness of the certificate check -/

def quadSet (q : Cov) : Finset (Fin 8) := {fin8 q.a, fin8 q.b, fin8 q.c, fin8 q.d}

theorem quadSet_mem (T : Tournament 8) (G : ℕ → ℕ → Bool)
    (hG : ∀ i j : Fin 8, T.adj i j ↔ G i j = true) {q : Cov} (h : quadOK G q = true) :
    quadSet q ∈ tt4 T := by
  simp only [quadOK, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hab⟩, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩ := h
  have e : ∀ {x z : ℕ}, x < 8 → z < 8 → G x z = true → T.adj (fin8 x) (fin8 z) := by
    intro x z hx hz hxz
    rw [hG]
    simpa [fin8, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] using hxz
  exact tt4_chain T (e ha hb hab) (e ha hc hac) (e ha hd had) (e hb hc hbc) (e hb hd hbd)
    (e hc hd hcd)

theorem mem_quadSet_iff {G : ℕ → ℕ → Bool} {q : Cov} (h : quadOK G q = true) (i : Fin 8) :
    i ∈ quadSet q ↔ memQ i q = true := by
  simp only [quadOK, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  simp [quadSet, memQ, fin8, Fin.ext_iff, or_assoc, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]

theorem ite_cast_div (a b : Bool) (w : ℕ) (d : ℝ) :
    (if a = true ∧ b = true then (w : ℝ) / d else 0) =
      ((bif a && b then w else 0 : ℕ) : ℝ) / d := by
  cases a <;> cases b <;> simp

/-- Swap rows on an inside pair `{i, j}` (neither is the mark). -/
theorem swap_inside (ν : Fin 8 → ℝ) {i j : Fin 8} (hij : i ≠ j) (hi : i ≠ 7) (hj : j ≠ 7) :
    ∑ u ∈ (univ : Finset (Fin 8)).erase 7, ν u * (swapCoef u i j : ℝ) = -(ν i + ν j) := by
  have key : ∀ u ∈ (univ : Finset (Fin 8)).erase 7, ν u * (swapCoef u i j : ℝ) =
      -((if u = i then ν u else 0) + (if u = j then ν u else 0)) := by
    intro u _
    unfold swapCoef
    rcases eq_or_ne u i with rfl | h1
    · simp [hi, hj, hij]
    · rcases eq_or_ne u j with rfl | h2
      · simp [hi, hj, h1, Ne.symm h1]
      · simp [hi, hj, h1, h2, Ne.symm h1, Ne.symm h2]
  rw [Finset.sum_congr rfl key, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_erase, hi, hj]

/-- Swap rows on a marked link `{i, 7}`. -/
theorem swap_mark (ν : Fin 8 → ℝ) {i : Fin 8} (hi : i ≠ 7) :
    ∑ u ∈ (univ : Finset (Fin 8)).erase 7, ν u * (swapCoef u i 7 : ℝ) =
      (∑ u ∈ (univ : Finset (Fin 8)).erase 7, ν u) - ν i := by
  have key : ∀ u ∈ (univ : Finset (Fin 8)).erase 7, ν u * (swapCoef u i 7 : ℝ) =
      ν u - (if u = i then ν u else 0) := by
    intro u hu
    have hu7 : u ≠ 7 := (Finset.mem_erase.1 hu).1
    unfold swapCoef
    rcases eq_or_ne u i with rfl | h1
    · simp
    · simp [h1, Ne.symm h1, Ne.symm hu7]
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_erase, hi]

theorem good_of_check (T : Tournament 8) (G : ℕ → ℕ → Bool)
    (hG : ∀ i j : Fin 8, T.adj i j ↔ G i j = true) (c : Cert) (hc : check G c = true)
    (y : Fin 8 × Fin 8 → ℝ) : Good T y 7 := by
  intro hcov hmin
  simp only [check, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
  obtain ⟨⟨⟨hd, hv⟩, hq⟩, hp⟩ := hc
  rw [lall_iff] at hq hp
  have hdR : (0 : ℝ) < c.den := by exact_mod_cast hd
  have hqk : ∀ k ∈ Finset.range c.cv.length, quadOK G (c.cv.getD k Cov.zero) = true :=
    fun k hk => hq _ (getD_mem _ (Finset.mem_range.1 hk))
  set ν : Fin 8 → ℝ := fun u => (lget c.s u.val : ℝ) / c.den with hν
  refine weakDual T y hcov hmin (Finset.range c.cv.length) (fun k => quadSet (c.cv.getD k Cov.zero))
    (fun k => ((c.cv.getD k Cov.zero).w : ℝ) / c.den) ν
    (fun k hk => quadSet_mem T G hG (hqk k hk)) (fun k _ => by positivity) (fun u => by positivity)
    ?_ ?_
  · intro i j hij
    have hi7 := ne7_of_lt hij
    have hpair : pairOK c i j = true := hp _ (mem_pairs i j hij)
    -- the TT4 part is `load / den`
    have hload : (∑ k ∈ Finset.range c.cv.length,
        if i ∈ quadSet (c.cv.getD k Cov.zero) ∧ j ∈ quadSet (c.cv.getD k Cov.zero)
        then ((c.cv.getD k Cov.zero).w : ℝ) / c.den else 0) = (load c.cv i j : ℝ) / c.den := by
      rw [load, lsum_eq, list_sum_getD Cov.zero, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [mem_quadSet_iff (hqk k hk)]
      exact ite_cast_div _ _ _ _
    rw [hload]
    by_cases hj7 : j = 7
    · subst hj7
      have hb : (((7 : Fin 8) : ℕ) == 7) = true := rfl
      rw [pairOK, hb, cond_true, Nat.ble_eq] at hpair
      have hS : ∑ u ∈ (univ : Finset (Fin 8)).erase 7, ν u = (stot c.s : ℝ) / c.den := by
        rw [sum_erase7 (fun n => (lget c.s n : ℝ) / c.den)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, stot]
        push_cast; ring
      rw [swap_mark ν hi7, hS, if_pos rfl]
      have hN : (load c.cv i ((7 : Fin 8) : ℕ) : ℝ) + stot c.s ≤ c.den + lget c.s i := by
        exact_mod_cast hpair
      have e : (load c.cv i ((7 : Fin 8) : ℕ) : ℝ) / c.den + ((stot c.s : ℝ) / c.den - ν i) =
          ((load c.cv i ((7 : Fin 8) : ℕ) : ℝ) + stot c.s - lget c.s i) / c.den := by
        rw [hν]; ring
      rw [e, div_le_one hdR]
      linarith
    · have hb : ((j : ℕ) == 7) = false := by
        have : (j : ℕ) ≠ 7 := fun h => hj7 (Fin.ext h)
        simpa using this
      rw [pairOK, hb, cond_false, Nat.ble_eq] at hpair
      rw [swap_inside ν (ne_of_lt hij) hi7 hj7, if_neg hj7]
      have hN : (load c.cv i j : ℝ) ≤ lget c.s i + lget c.s j := by exact_mod_cast hpair
      have e : (load c.cv i j : ℝ) / c.den + -(ν i + ν j) =
          ((load c.cv i j : ℝ) - lget c.s i - lget c.s j) / c.den := by
        rw [hν]; ring
      rw [e, div_le_iff₀ hdR]
      linarith
  · rw [← Finset.sum_div, ← Nat.cast_sum, ← list_sum_getD Cov.zero Cov.w, ← lsum_eq,
      le_div_iff₀ hdR]
    have : (3 : ℝ) * c.den ≤ 4 * (lsum Cov.w c.cv : ℕ) := by exact_mod_cast hv
    linarith

end Real

/-! ## Soundness of the shard and extension checks -/

theorem rowOK_sound {R : ℕ} {cs : List Cert} (h : rowOK R cs = true) :
    ∀ m < 128, ∃ c, check (extArc 7 R m) c = true := by
  have h' : (allIdx (fun m c => check (extArc 7 R m) c) cs 0 &&
      Nat.beq (lsum (fun _ => 1) cs) 128) = true := h
  rw [Bool.and_eq_true] at h'
  have hlen := Nat.eq_of_beq_eq_true h'.2
  rw [lsum_one] at hlen
  intro m hm
  exact allIdx_sound h'.1 m (Nat.zero_le _) (by omega)

theorem groupsOK_sound {gs : List (Nat × List Cert)} (h : groupsOK gs = true) :
    ∀ R ∈ gs.map Prod.fst, ∀ m < 128, ∃ c, check (extArc 7 R m) c = true := by
  intro R hR
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR
  exact rowOK_sound ((lall_iff.1 h) g hg)

theorem rowsOK_sound {RS' : List Nat} {k : ℕ} {rows : List (Nat × List Ext)}
    (h : rowsOK RS' k rows = true) :
    ∀ R ∈ rows.map Prod.fst, ∀ m < 2 ^ k, ∃ e, extOK RS' k R m e = true := by
  intro R hR m hm
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hR
  have h1 : (Nat.beq (lsum (fun _ => 1) row.2) (2 ^ k) &&
      allIdx (fun m e => extOK RS' k row.1 m e) row.2 0) = true := (lall_iff.1 h) row hrow
  rw [Bool.and_eq_true] at h1
  have hlen := Nat.eq_of_beq_eq_true h1.1
  rw [lsum_one] at hlen
  exact allIdx_sound h1.2 m (Nat.zero_le _) (by omega)

theorem extOK_sound {RS' : List Nat} {k R m : ℕ} {e : Ext} (hk : k + 1 ≤ 7)
    (h : extOK RS' k R m e = true) :
    ∃ R' ∈ RS', ∃ π : Equiv.Perm (Fin 8), π 7 = 7 ∧
      (∀ a : Fin 8, a.val < k + 1 → (π a).val < k + 1) ∧
      ∀ a b : Fin 8, a.val < k + 1 → b.val < k + 1 →
        arcN R' a b = extArc k R m (π a) (π b) := by
  simp only [extOK, permOK, Bool.and_eq_true, lall_iff, lany_iff, beq_iff_eq, Nat.blt_eq,
    Nat.ble_eq, Bool.or_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨x, hx, hxe⟩, hperm'⟩, hagree⟩ := h
  have hperm := fun i (hi : i < 8) => hperm' i (mem_range8 i hi)
  let π : Equiv.Perm (Fin 8) :=
    { toFun := fun a => ⟨lget e.p a, (hperm a a.isLt).1.1.1.1.1⟩
      invFun := fun a => ⟨lget e.q a, (hperm a a.isLt).1.1.1.1.2⟩
      left_inv := fun a => Fin.ext (hperm a a.isLt).1.1.1.2
      right_inv := fun a => Fin.ext (hperm a a.isLt).1.1.2 }
  refine ⟨e.child, hxe ▸ hx, π, ?_, ?_, ?_⟩
  · exact Fin.ext ((hperm 7 (by norm_num)).2.resolve_left (by omega))
  · intro a ha
    exact (hperm a a.isLt).1.2.resolve_left (by omega)
  · intro a b ha hb
    exact hagree a ha b hb

/-- Coverage invariant at level `k`: every Boolean tournament, relabeled by a permutation fixing
`7`, agrees on `{0,…,k-1}` with a census mask. -/
def CovK (RS : List Nat) (k : ℕ) : Prop :=
  ∀ A : Fin 8 → Fin 8 → Bool, IsTourB A → ∃ R ∈ RS, ∃ σ : Equiv.Perm (Fin 8), σ 7 = 7 ∧
    ∀ i j : Fin 8, i.val < k → j.val < k → A (σ i) (σ j) = arcN R i j

theorem cov_base : CovK [0] 1 := by
  intro A hA
  refine ⟨0, by simp, 1, rfl, ?_⟩
  intro i j hi hj
  have hi0 : i = 0 := Fin.ext (show (i : ℕ) = 0 by omega)
  have hj0 : j = 0 := Fin.ext (show (j : ℕ) = 0 by omega)
  subst hi0; subst hj0
  rw [Equiv.Perm.one_apply, hA.1]
  rfl

theorem extArc_ll {k R m i j : ℕ} (hi : i < k) (hj : j < k) : extArc k R m i j = arcN R i j := by
  unfold extArc
  rw [blt_eq_decide i k, blt_eq_decide j k, decide_eq_true hi, decide_eq_true hj]
  rfl

theorem extArc_kl {k R m j : ℕ} (hj : j < k) : extArc k R m k j = m.testBit j := by
  unfold extArc
  have h1 : (k == k) = true := beq_iff_eq.2 rfl
  rw [blt_eq_decide k k, blt_eq_decide j k, decide_eq_false (lt_irrefl k), decide_eq_true hj, h1]
  rfl

theorem extArc_lk {k R m i : ℕ} (hi : i < k) : extArc k R m i k = !(m.testBit i) := by
  unfold extArc
  have h1 : (k == k) = true := beq_iff_eq.2 rfl
  have h2 : (i == k) = false := by simpa using Nat.ne_of_lt hi
  rw [blt_eq_decide k k, blt_eq_decide i k, decide_eq_false (lt_irrefl k), decide_eq_true hi,
    h1, h2]
  rfl

theorem extArc_kk {k R m : ℕ} : extArc k R m k k = false := by
  unfold extArc
  have h1 : (k == k) = true := beq_iff_eq.2 rfl
  rw [blt_eq_decide k k, decide_eq_false (lt_irrefl k), h1]
  rfl

theorem agree_ext {k : ℕ} (hk : k < 8) {B : Fin 8 → Fin 8 → Bool} (hB : IsTourB B) {R m : ℕ}
    (hag : ∀ i j : Fin 8, i.val < k → j.val < k → B i j = arcN R i j)
    (hbits : ∀ i : Fin 8, i.val < k → m.testBit i = B ⟨k, hk⟩ i) :
    ∀ x y : Fin 8, x.val < k + 1 → y.val < k + 1 → B x y = extArc k R m x y := by
  intro x y hx hy
  have hK : ∀ z : Fin 8, z.val < k + 1 → ¬ z.val < k → z = ⟨k, hk⟩ :=
    fun z h1 h2 => Fin.ext (by simp only; omega)
  by_cases hxk : x.val < k <;> by_cases hyk : y.val < k
  · rw [extArc_ll hxk hyk]; exact hag x y hxk hyk
  · have := hK y hy hyk; subst this
    have hne : x ≠ ⟨k, hk⟩ := fun h => by rw [h] at hxk; simp at hxk
    rw [show extArc k R m x ((⟨k, hk⟩ : Fin 8) : ℕ) = !(m.testBit x) from extArc_lk hxk,
      hbits x hxk]
    exact hB.2 x _ hne
  · have := hK x hx hxk; subst this
    rw [show extArc k R m ((⟨k, hk⟩ : Fin 8) : ℕ) y = m.testBit y from extArc_kl hyk,
      hbits y hyk]
  · have h1 := hK x hx hxk; have h2 := hK y hy hyk; subst h1; subst h2
    rw [show extArc k R m ((⟨k, hk⟩ : Fin 8) : ℕ) ((⟨k, hk⟩ : Fin 8) : ℕ) = false from extArc_kk]
    exact hB.1 _

theorem cov_step {RS RS' : List Nat} {k : ℕ}
    (hext : ∀ R ∈ RS, ∀ m < 2 ^ k, ∃ e, extOK RS' k R m e = true) (hk : k + 1 ≤ 7)
    (h : CovK RS k) : CovK RS' (k + 1) := by
  intro A hA
  obtain ⟨R, hR, σ, hσ7, hag⟩ := h A hA
  let B : Fin 8 → Fin 8 → Bool := fun i j => A (σ i) (σ j)
  have hB : IsTourB B := ⟨fun u => hA.1 _, fun u v huv => hA.2 _ _ (σ.injective.ne huv)⟩
  have hk8 : k < 8 := by omega
  obtain ⟨m, hm, hbits⟩ := exists_mask (fun i => B ⟨k, hk8⟩ (fin8 i)) k
  obtain ⟨e, he⟩ := hext R hR m hm
  obtain ⟨R', hR', π, hπ7, hπk, hπag⟩ := extOK_sound hk he
  refine ⟨R', hR', σ * π, by rw [Equiv.Perm.mul_apply, hπ7, hσ7], ?_⟩
  intro a b ha hb
  rw [hπag a b ha hb, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact agree_ext hk8 hB hag (fun i hi => by simpa [fin8_val] using hbits i hi)
    (π a) (π b) (hπk a ha) (hπk b hb)

theorem cov_of_rows {RS RS' : List Nat} {k : ℕ} {rows : List (Nat × List Ext)}
    (h : rowsOK RS' k rows = true) (hkeys : rows.map Prod.fst = RS) :
    ∀ R ∈ RS, ∀ m < 2 ^ k, ∃ e, extOK RS' k R m e = true := by
  intro R hR; rw [← hkeys] at hR; exact rowsOK_sound h R hR

end FracTT4.L8
