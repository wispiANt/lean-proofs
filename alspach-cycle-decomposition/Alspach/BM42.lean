module

public import Alspach.BMTools

@[expose] public section

/-!
# Bryant-Maenhaut 2004, Lemma 4.2 (via Bryant-Chang-Rodger-Wei 2002, Lemma 4.1)

`K_{3s}`, `s` odd, `s ≥ 3`, decomposes into two Hamilton cycles and `s (3s - 5) / 2` triangles.

The vertex set is `TV s = ZMod s × ZMod 3`. The torus `C_s × C_3` (`torus s`) is the graph
`(x, i) ~ (x ± 1, i)`, `(x, i) ~ (x, i ± 1)`.
* `bl s`: the triangles of BCRW 2002 Lemma 4.1 (a 2-BSEC(s, 3, 3, 1)): with `h = (s + 1) / 2`
  (so `2h = 1`), for `x ∈ ZMod s` and `2 ≤ j ≤ (s - 1)/2`:
  `{(x,0), (x+j,0), (x+jh,1)}`, `{(x,1), (x+j,1), (x+(j+1)h,2)}`, `{(x,2), (x+j,2), (x+(j-1)h,0)}`,
  and `{(x,0), (x+h,1), (x+1,2)}`, `{(x+h,0), (x,1), (x+1,2)}`.
  `cover_bl`: every pair of distinct vertices that is not a torus edge lies in one of them.
* `TorusHam s`: the torus decomposes into two Hamilton cycles (BM Lemma 2.2 with `r = 3`). It is
  a hypothesis here; `BM42C` proves it when `3 ∤ s`, and `BMThm.TorusHamNoncyclic` names the
  case `3 ∣ s`.
* `lemma_4_2_tv`: the decomposition on `TV s`.
-/

namespace Alspach
namespace BM42

open Finset

variable {s : ℕ} [NeZero s]

abbrev TV (s : ℕ) := ZMod s × ZMod 3

/-- The torus `C_s × C_3`. -/
def torus (s : ℕ) [NeZero s] : Finset (Sym2 (TV s)) :=
  Finset.univ.image (fun v : TV s => s(v, (v.1 + 1, v.2))) ∪
    Finset.univ.image (fun v : TV s => s(v, (v.1, v.2 + 1)))

/-- BM Lemma 2.2 with `r = 3`: `C_s × C_3` decomposes into two Hamilton cycles. -/
def TorusHam (s : ℕ) [NeZero s] : Prop :=
  ∃ H1 H2 : List (TV s), H1.length = 3 * s ∧ H2.length = 3 * s ∧ IsDecomp (torus s) [H1, H2]

theorem hor_mem (x : ZMod s) (i : ZMod 3) : s((x, i), (x + 1, i)) ∈ torus s :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, i), Finset.mem_univ _, rfl⟩)

theorem ver_mem (x : ZMod s) (i : ZMod 3) : s((x, i), (x, i + 1)) ∈ torus s :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, i), Finset.mem_univ _, rfl⟩)

/-- `h = (s + 1) / 2`. -/
def hf (s : ℕ) : ZMod s := (((s + 1) / 2 : ℕ) : ZMod s)

theorem two_hf (hs : s % 2 = 1) : 2 * hf s = 1 := by
  unfold hf
  have e : 2 * ((s + 1) / 2) = s + 1 := by omega
  have h2 : ((2 * ((s + 1) / 2) : ℕ) : ZMod s) = ((s + 1 : ℕ) : ZMod s) := by rw [e]
  rw [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at h2
  first
  | exact_mod_cast h2
  | (rw [← h2]; norm_num)

/-- The blocks at `x`. -/
def blk (x : ZMod s) : List (List (TV s)) :=
  ((List.range ((s - 1) / 2 - 1)).flatMap fun t =>
    [[(x, 0), (x + ((t + 2 : ℕ) : ZMod s), 0), (x + ((t + 2 : ℕ) : ZMod s) * hf s, 1)],
     [(x, 1), (x + ((t + 2 : ℕ) : ZMod s), 1), (x + (((t + 2 : ℕ) : ZMod s) + 1) * hf s, 2)],
     [(x, 2), (x + ((t + 2 : ℕ) : ZMod s), 2), (x + (((t + 2 : ℕ) : ZMod s) - 1) * hf s, 0)]]) ++
  [[(x, 0), (x + hf s, 1), (x + 1, 2)], [(x + hf s, 0), (x, 1), (x + 1, 2)]]

/-- The triangles of BCRW 2002 Lemma 4.1. -/
def bl (s : ℕ) [NeZero s] : List (List (TV s)) :=
  (List.range s).flatMap fun k => blk ((k : ℕ) : ZMod s)

theorem mem_bl (x : ZMod s) {c : List (TV s)} (hc : c ∈ blk x) : c ∈ bl s :=
  List.mem_flatMap.2 ⟨x.val, List.mem_range.2 (ZMod.val_lt x), by rw [ZMod.natCast_zmod_val]; exact hc⟩

theorem t1_mem (x : ZMod s) {t : ℕ} (ht : t + 2 ≤ (s - 1) / 2) :
    [(x, 0), (x + ((t + 2 : ℕ) : ZMod s), 0), (x + ((t + 2 : ℕ) : ZMod s) * hf s, 1)] ∈ bl s :=
  mem_bl x (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 (by omega), by simp⟩))

theorem t2_mem (x : ZMod s) {t : ℕ} (ht : t + 2 ≤ (s - 1) / 2) :
    [(x, 1), (x + ((t + 2 : ℕ) : ZMod s), 1), (x + (((t + 2 : ℕ) : ZMod s) + 1) * hf s, 2)] ∈
      bl s :=
  mem_bl x (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 (by omega), by simp⟩))

theorem t3_mem (x : ZMod s) {t : ℕ} (ht : t + 2 ≤ (s - 1) / 2) :
    [(x, 2), (x + ((t + 2 : ℕ) : ZMod s), 2), (x + (((t + 2 : ℕ) : ZMod s) - 1) * hf s, 0)] ∈
      bl s :=
  mem_bl x (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 (by omega), by simp⟩))

theorem t4_mem (x : ZMod s) : [(x, 0), (x + hf s, 1), (x + 1, 2)] ∈ bl s :=
  mem_bl x (List.mem_append_right _ (by simp))

theorem t5_mem (x : ZMod s) : [(x + hf s, 0), (x, 1), (x + 1, 2)] ∈ bl s :=
  mem_bl x (List.mem_append_right _ (by simp))

/-- An edge of a listed triangle. -/
theorem in_tri {a b c u v : TV s} (hm : [a, b, c] ∈ bl s)
    (h : s(u, v) = s(a, b) ∨ s(u, v) = s(b, c) ∨ s(u, v) = s(c, a)) :
    ∃ c' ∈ bl s, s(u, v) ∈ cycleEdges c' := by
  refine ⟨[a, b, c], hm, ?_⟩
  show s(u, v) ∈ [s(a, b), s(b, c), s(c, a)]
  rcases h with h | h | h <;> rw [h] <;> simp

theorem pe {a b : ZMod s} {i : ZMod 3} (h : a = b) : ((a, i) : TV s) = (b, i) := by rw [h]

/-- Same orientation. -/
theorem sym_l {u v a b : TV s} (h1 : u = a) (h2 : v = b) : s(u, v) = s(a, b) := by rw [h1, h2]

/-- Reversed orientation. -/
theorem sym_r {u v a b : TV s} (h1 : u = b) (h2 : v = a) : s(u, v) = s(a, b) := by
  rw [h1, h2, Sym2.eq_swap]

/-- `e ≠ 0` is `t` or `-t` with `1 ≤ t ≤ B` resp. `t + B < s`. -/
theorem split_gen {B : ℕ} (hB : B < s) {e : ZMod s} (he : e ≠ 0) :
    (∃ t : ℕ, 1 ≤ t ∧ t ≤ B ∧ e = t) ∨ (∃ t : ℕ, 1 ≤ t ∧ t + B < s ∧ e = -(t : ZMod s)) := by
  have hv : e.val ≠ 0 := fun h => he ((ZMod.val_eq_zero e).1 h)
  have hlt := ZMod.val_lt e
  by_cases hc : e.val ≤ B
  · exact Or.inl ⟨e.val, by omega, hc, (ZMod.natCast_zmod_val e).symm⟩
  · refine Or.inr ⟨s - e.val, by omega, by omega, ?_⟩
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_zmod_val]

theorem two_ne (hs : s % 2 = 1) {d : ZMod s} (hd : d ≠ 0) : 2 * d ≠ 0 := by
  intro h
  apply hd
  linear_combination (hf s) * h + (-d) * two_hf hs

theorem row3 (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

/-- Same row: `(x, i)`, `(x + e, i)` with `e ≠ 0, ±1`. -/
theorem cov_same (hs : s % 2 = 1) (i : ZMod 3) (x e : ZMod s) (h0 : e ≠ 0) (h1 : e ≠ 1)
    (h2 : e ≠ -1) : ∃ c ∈ bl s, s((x, i), (x + e, i)) ∈ cycleEdges c := by
  have hB : (s - 1) / 2 < s := by omega
  have row : ∀ y : ZMod s, ∀ t : ℕ, t + 2 ≤ (s - 1) / 2 →
      ∃ c ∈ bl s, s((y, i), (y + ((t + 2 : ℕ) : ZMod s), i)) ∈ cycleEdges c := by
    intro y t ht
    rcases row3 i with rfl | rfl | rfl
    · exact in_tri (t1_mem y ht) (Or.inl rfl)
    · exact in_tri (t2_mem y ht) (Or.inl rfl)
    · exact in_tri (t3_mem y ht) (Or.inl rfl)
  rcases split_gen hB h0 with ⟨t, ht1, htB, rfl⟩ | ⟨t, ht1, htB, rfl⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by
      rcases Nat.lt_or_ge t 2 with h | h
      · exfalso; exact h1 (by rw [show t = 1 by omega, Nat.cast_one])
      · omega⟩
    exact row x u (by omega)
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by
      rcases Nat.lt_or_ge t 2 with h | h
      · exfalso; exact h2 (by rw [show t = 1 by omega, Nat.cast_one])
      · omega⟩
    obtain ⟨c, hc, he⟩ := row (x + -((u + 2 : ℕ) : ZMod s)) u (by omega)
    refine ⟨c, hc, ?_⟩
    rw [Sym2.eq_swap]
    have e : x + -((u + 2 : ℕ) : ZMod s) + ((u + 2 : ℕ) : ZMod s) = x := by ring
    rw [e] at he
    exact he

/-- Rows 0 and 1: `(x, 0)`, `(x + h e, 1)`, `e ≠ 0`. -/
theorem cov01 (hs : s % 2 = 1) (x e : ZMod s) (h0 : e ≠ 0) :
    ∃ c ∈ bl s, s((x, 0), (x + hf s * e, 1)) ∈ cycleEdges c := by
  have H := two_hf hs
  have hB : (s - 1) / 2 < s := by omega
  rcases split_gen hB h0 with ⟨t, ht1, htB, rfl⟩ | ⟨t, ht1, htB, rfl⟩
  · rcases Nat.lt_or_ge t 2 with h | h
    · obtain rfl : t = 1 := by omega
      exact in_tri (t4_mem x) (Or.inl (sym_l rfl (pe (by push_cast; try ring))))
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
      exact in_tri (t1_mem x (t := u) (by omega))
        (Or.inr (Or.inr (sym_r rfl (pe (by ring)))))
  · rcases Nat.lt_or_ge t 2 with h | h
    · obtain rfl : t = 1 := by omega
      exact in_tri (t5_mem (x - hf s)) (Or.inl (sym_l (pe (by ring)) (pe (by push_cast; try ring))))
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
      exact in_tri (t1_mem (x - ((u + 2 : ℕ) : ZMod s)) (t := u) (by omega))
        (Or.inr (Or.inl (sym_l (pe (by ring))
          (pe (by linear_combination (-((u + 2 : ℕ) : ZMod s)) * H)))))

/-- Rows 1 and 2: `(x, 1)`, `(x + h e, 2)`, `e ≠ 0`. -/
theorem cov12 (hs : s % 2 = 1) (hs3 : 3 ≤ s) (x e : ZMod s) (h0 : e ≠ 0) :
    ∃ c ∈ bl s, s((x, 1), (x + hf s * e, 2)) ∈ cycleEdges c := by
  have H := two_hf hs
  have hB : (s + 1) / 2 < s := by omega
  rcases split_gen hB h0 with ⟨t, ht1, htB, rfl⟩ | ⟨t, ht1, htB, rfl⟩
  · rcases Nat.lt_or_ge t 3 with h | h
    · rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
      · exact in_tri (t4_mem (x - hf s))
          (Or.inr (Or.inl (sym_l (pe (by ring)) (pe (by push_cast; linear_combination H)))))
      · exact in_tri (t5_mem x)
          (Or.inr (Or.inl (sym_l rfl (pe (by push_cast; linear_combination H)))))
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 3 := ⟨t - 3, by omega⟩
      exact in_tri (t2_mem x (t := u) (by omega))
        (Or.inr (Or.inr (sym_r rfl (pe (by push_cast; try ring)))))
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    exact in_tri (t2_mem (x - ((u + 2 : ℕ) : ZMod s)) (t := u) (by omega))
      (Or.inr (Or.inl (sym_l (pe (by ring))
        (pe (by push_cast; linear_combination (-((u : ZMod s) + 2)) * H)))))

/-- Rows 2 and 0: `(x, 2)`, `(x + h e, 0)`, `e ≠ 0`. -/
theorem cov20 (hs : s % 2 = 1) (hs3 : 3 ≤ s) (x e : ZMod s) (h0 : e ≠ 0) :
    ∃ c ∈ bl s, s((x, 2), (x + hf s * e, 0)) ∈ cycleEdges c := by
  have H := two_hf hs
  have hB : (s - 3) / 2 < s := by omega
  rcases split_gen hB h0 with ⟨t, ht1, htB, rfl⟩ | ⟨t, ht1, htB, rfl⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    exact in_tri (t3_mem x (t := u) (by omega))
      (Or.inr (Or.inr (sym_r rfl (pe (by push_cast; try ring)))))
  · rcases Nat.lt_or_ge t 3 with h | h
    · rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
      · exact in_tri (t5_mem (x - 1))
          (Or.inr (Or.inr (sym_l (pe (by ring))
            (pe (by push_cast; linear_combination (-1 : ZMod s) * H)))))
      · exact in_tri (t4_mem (x - 1))
          (Or.inr (Or.inr (sym_l (pe (by ring))
            (pe (by push_cast; linear_combination (-1 : ZMod s) * H)))))
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 3 := ⟨t - 3, by omega⟩
      exact in_tri (t3_mem (x - ((u + 2 : ℕ) : ZMod s)) (t := u) (by omega))
        (Or.inr (Or.inl (sym_l (pe (by ring))
          (pe (by push_cast; linear_combination (-((u : ZMod s) + 2)) * H)))))

/-- `y = x + h (2 (y - x))`, and `2 (y - x) ≠ 0` when `y ≠ x`. -/
theorem via_h (hs : s % 2 = 1) (x y : ZMod s) : y = x + hf s * (2 * (y - x)) := by
  linear_combination (x - y) * two_hf hs

theorem ne_of_ne (hs : s % 2 = 1) {x y : ZMod s} (h : y ≠ x) : 2 * (y - x) ≠ 0 :=
  two_ne hs (sub_ne_zero.2 h)

theorem v01m (x : ZMod s) : s((x, 0), (x, 1)) ∈ torus s := by
  have := ver_mem x (0 : ZMod 3); rwa [show (0 : ZMod 3) + 1 = 1 by decide] at this

theorem v12m (x : ZMod s) : s((x, 1), (x, 2)) ∈ torus s := by
  have := ver_mem x (1 : ZMod 3); rwa [show (1 : ZMod 3) + 1 = 2 by decide] at this

theorem v20m (x : ZMod s) : s((x, 2), (x, 0)) ∈ torus s := by
  have := ver_mem x (2 : ZMod 3); rwa [show (2 : ZMod 3) + 1 = 0 by decide] at this

theorem cov_row (hs : s % 2 = 1) (j : ZMod 3) (x y : ZMod s) (huv : ((x, j) : TV s) ≠ (y, j))
    (ht : s((x, j), (y, j)) ∉ torus s) : ∃ c ∈ bl s, s((x, j), (y, j)) ∈ cycleEdges c := by
  have h0 : y - x ≠ 0 := by
    intro h; apply huv; rw [sub_eq_zero.1 h]
  have h1 : y - x ≠ 1 := by
    intro h; apply ht; rw [show y = x + 1 by linear_combination h]; exact hor_mem x j
  have h2 : y - x ≠ -1 := by
    intro h; apply ht; rw [show x = y + 1 by linear_combination -h, Sym2.eq_swap]
    exact hor_mem y j
  have := cov_same hs j x (y - x) h0 h1 h2
  rwa [show x + (y - x) = y by ring] at this

/-- **Cover**: every pair of distinct vertices off the torus is in a block. -/
theorem cover_bl (hs : s % 2 = 1) (hs3 : 3 ≤ s) (u v : TV s) (huv : u ≠ v)
    (ht : s(u, v) ∉ torus s) : ∃ c ∈ bl s, s(u, v) ∈ cycleEdges c := by
  obtain ⟨x, i⟩ := u
  obtain ⟨y, k⟩ := v
  rcases row3 i with rfl | rfl | rfl <;> rcases row3 k with rfl | rfl | rfl
  · exact cov_row hs 0 x y huv ht
  · have hne : y ≠ x := by rintro rfl; exact ht (v01m _)
    have := cov01 hs x (2 * (y - x)) (ne_of_ne hs hne)
    rwa [← via_h hs x y] at this
  · have hne : x ≠ y := by rintro rfl; apply ht; rw [Sym2.eq_swap]; exact v20m _
    have := cov20 hs hs3 y (2 * (x - y)) (ne_of_ne hs hne)
    rw [← via_h hs y x] at this
    rw [Sym2.eq_swap]; exact this
  · have hne : x ≠ y := by rintro rfl; apply ht; rw [Sym2.eq_swap]; exact v01m _
    have := cov01 hs y (2 * (x - y)) (ne_of_ne hs hne)
    rw [← via_h hs y x] at this
    rw [Sym2.eq_swap]; exact this
  · exact cov_row hs 1 x y huv ht
  · have hne : y ≠ x := by rintro rfl; exact ht (v12m _)
    have := cov12 hs hs3 x (2 * (y - x)) (ne_of_ne hs hne)
    rwa [← via_h hs x y] at this
  · have hne : y ≠ x := by rintro rfl; exact ht (v20m _)
    have := cov20 hs hs3 x (2 * (y - x)) (ne_of_ne hs hne)
    rwa [← via_h hs x y] at this
  · have hne : x ≠ y := by rintro rfl; apply ht; rw [Sym2.eq_swap]; exact v12m _
    have := cov12 hs hs3 y (2 * (x - y)) (ne_of_ne hs hne)
    rw [← via_h hs y x] at this
    rw [Sym2.eq_swap]; exact this
  · exact cov_row hs 2 x y huv ht

/-! ## The triangles are cycles; counting -/

theorem nodup3 {a b c : TV s} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : [a, b, c].Nodup := by
  simp [h1, h2, h3]

theorem ne_snd {a b : ZMod s} {i k : ZMod 3} (h : i ≠ k) : ((a, i) : TV s) ≠ (b, k) :=
  fun e => h (congrArg Prod.snd e)

theorem ne_fst {a : ZMod s} {j : ℕ} {i : ZMod 3} (h1 : 1 ≤ j) (h2 : j < s) :
    ((a, i) : TV s) ≠ (a + (j : ZMod s), i) := by
  intro e
  have e1 : a = a + (j : ZMod s) := congrArg Prod.fst e
  have : (j : ZMod s) = 0 := by linear_combination -e1
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

theorem bl_cycle (hs3 : 3 ≤ s) : ∀ c ∈ bl s, IsCycleList c := by
  intro c hc
  simp only [bl, blk, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  have d01 : (0 : ZMod 3) ≠ 1 := by decide
  have d02 : (0 : ZMod 3) ≠ 2 := by decide
  have d12 : (1 : ZMod 3) ≠ 2 := by decide
  obtain ⟨k, hk, ⟨t, ht, hc | hc | hc⟩ | hc | hc⟩ := hc <;> subst hc <;>
    refine ⟨?_, by simp⟩
  · exact nodup3 (ne_fst (by omega) (by omega)) (ne_snd d01) (ne_snd d01)
  · exact nodup3 (ne_fst (by omega) (by omega)) (ne_snd d12) (ne_snd d12)
  · exact nodup3 (ne_fst (by omega) (by omega)) (ne_snd d02.symm) (ne_snd d02.symm)
  · exact nodup3 (ne_snd d01) (ne_snd d02) (ne_snd d12)
  · exact nodup3 (ne_snd d01) (ne_snd d02) (ne_snd d12)

theorem len_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a, (f a).length = c) : (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; ring

theorem blk_length (x : ZMod s) : (blk x).length = ((s - 1) / 2 - 1) * 3 + 2 := by
  rw [blk, List.length_append, len_flatMap_const _ _ 3 (fun _ => rfl), List.length_range]
  rfl

theorem bl_length : (bl s).length = s * (((s - 1) / 2 - 1) * 3 + 2) := by
  rw [bl, len_flatMap_const _ _ _ (fun k => blk_length _), List.length_range]

theorem bl_len3 : ∀ c ∈ bl s, c.length = 3 := by
  intro c hc
  simp only [bl, blk, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨k, hk, ⟨t, ht, hc | hc | hc⟩ | hc | hc⟩ := hc <;> subst hc <;> rfl

theorem sum_len3 {ts : List (List (TV s))} (h : ∀ c ∈ ts, c.length = 3) :
    (ts.map List.length).sum = 3 * ts.length := by
  induction ts with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, h c (by simp), ih (fun d hd => h d (by simp [hd])),
      List.length_cons]
    ring

/-- **BM Lemma 4.2 on `ZMod s × ZMod 3`**: with `TorusHam s`, `K_{3s}` decomposes into
`s (3 ((s-1)/2 - 1) + 2)` triangles and two Hamilton cycles. -/
theorem lemma_4_2_tv (hs : s % 2 = 1) (hs3 : 3 ≤ s) (hT : TorusHam s) :
    ∃ H1 H2 : List (TV s), H1.length = 3 * s ∧ H2.length = 3 * s ∧
      IsDecomp (completeEdges (TV s)) (bl s ++ [H1, H2]) := by
  obtain ⟨H1, H2, l1, l2, hD⟩ := hT
  refine ⟨H1, H2, l1, l2, ?_⟩
  have hcyc : ∀ c ∈ bl s ++ [H1, H2], IsCycleList c := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact bl_cycle hs3 c hc
    · exact hD.toIsPacking.isCycle c hc
  refine BMT.decomp_of_cover hcyc ?_ ?_ ?_
  · intro e he
    obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 he
    exact mem_completeEdges.2 (not_isDiag_of_mem_cycleEdges (hcyc c hc) hec)
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      have huv : u ≠ v := by
        intro h; apply mem_completeEdges.1 he; rw [h]; exact Sym2.mk_isDiag_iff.2 rfl
      rw [edgesOf_append, List.mem_append]
      by_cases ht : s(u, v) ∈ torus s
      · exact Or.inr (hD.cover _ ht)
      · obtain ⟨c, hc, hec⟩ := cover_bl hs hs3 u v huv ht
        exact Or.inl (mem_edgesOf.2 ⟨c, hc, hec⟩)
  · rw [List.map_append, List.sum_append, sum_len3 bl_len3, bl_length, card_completeEdges]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, l1, l2]
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.choose_two_right]
    obtain ⟨p, rfl⟩ : ∃ p, s = 2 * p + 3 := ⟨(s - 3) / 2, by omega⟩
    have e1 : (2 * p + 3 - 1) / 2 - 1 = p := by omega
    have e2 : (2 * p + 3) * 3 - 1 = 2 * (3 * p + 4) := by omega
    rw [e1, e2, show (2 * p + 3) * 3 * (2 * (3 * p + 4)) = 2 * ((2 * p + 3) * 3 * (3 * p + 4)) by
      ring, Nat.mul_div_cancel_left _ (by norm_num)]
    apply le_of_eq
    ring

end BM42
end Alspach
