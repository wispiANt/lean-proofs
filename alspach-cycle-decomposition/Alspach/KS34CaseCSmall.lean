module

public import Alspach.KS34CaseCCore

@[expose] public section

/-! # KS34: Case C, C1, C2, C3 (t = 1 … 12) (generated from V's tables)

One theorem `caseC_t` per `t`: a certified rows (`rowsC_dec`) when `(n, t, q, h) ∈ rowsC`; otherwise V's
π_t (C1 one quadruple Q; C2 Q and a coprime pair R; C3 t triples and R) read `n`-free
(`FreeOK`, Q as `.quad` when `q ≥ 1`, as `.quadH` when `q = 0`) and an H4 Lemma 93/94 tail.
Below `N0` a `decide +kernel` table shows every instance that is not a row meets the tail
side conditions; above `N0` they hold by `omega`. -/

namespace Alspach
namespace KS34

/-- Case C1, `t = 1`: head `S_1` (form J, `b = 12`), certified rows below `n = 32`. -/
theorem caseC_1 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 1 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 1 q h) := by
  by_cases hm : (n, 1, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 14 < n ∧ (q = 0 → 5 ≤ h ∧ (h = 5 → n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11)) := by
    by_cases hN : n < 32
    · have key : ∀ n' ∈ List.range 32, ∀ q' ∈ List.range 5,
          2 + 3 * 1 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 1, q', (n' - 1) / 2 - 6 - 3 * 1 - 4 * q') ∈ rowsC ∨
          2 * 14 < n' ∧ (q' = 0 → 5 ≤ ((n' - 1) / 2 - 6 - 3 * 1 - 4 * q') ∧ (((n' - 1) / 2 - 6 - 3 * 1 - 4 * q') = 5 → n' % 12 = 1 ∨ n' % 12 = 2 ∨ n' % 12 = 5 ∨ n' % 12 = 6 ∨ n' % 12 = 7 ∨ n' % 12 = 10 ∨ n' % 12 = 11)) := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 1 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by refine ⟨by omega, fun _ => ⟨by omega, fun _ => by omega⟩⟩)
  obtain ⟨hB, hG0⟩ := hG
  rcases q with _ | q
  · obtain ⟨hmin, hone⟩ := hG0 rfl
    exact glueJ_free (b := 12) (ps := [.tri 6 8 14, .quadH 9 10 11 12])
      (q1 := 0) (h1 := 4) (q2 := 0) (h2 := h - 4) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => hone (by omega))
      (by omega) (by omega)
  · exact glueJ_free (b := 12) (ps := [.tri 6 8 14, .quad 9 10 11 12])
      (q1 := 1) (h1 := 0) (q2 := q) (h2 := h - 0) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
      (by omega) (by omega)

/-- Case C2, `t = 2`: head `S_2` (form I, `b = 18`), certified rows below `n = 42`. -/
theorem caseC_2 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 2 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 2 q h) := by
  by_cases hm : (n, 2, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 18 < n ∧ (q = 0 → 6 ≤ h) := by
    by_cases hN : n < 42
    · have key : ∀ n' ∈ List.range 42, ∀ q' ∈ List.range 6,
          2 + 3 * 2 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 2, q', (n' - 1) / 2 - 6 - 3 * 2 - 4 * q') ∈ rowsC ∨
          2 * 18 < n' ∧ (q' = 0 → 6 ≤ ((n' - 1) / 2 - 6 - 3 * 2 - 4 * q')) := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 2 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by refine ⟨by omega, fun _ => by omega⟩)
  obtain ⟨hB, hG0⟩ := hG
  rcases q with _ | q
  · have hmin := hG0 rfl
    exact glueI_free (b := 18) (ps := [.tri 6 12 18, .tri 8 9 17, .quadH 13 14 15 16, .pair 10 11])
      (q1 := 0) (h1 := 6) (q2 := 0) (h2 := h - 6) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · exact glueI_free (b := 18) (ps := [.tri 6 12 18, .tri 8 9 17, .quad 13 14 15 16, .pair 10 11])
      (q1 := 1) (h1 := 2) (q2 := q) (h2 := h - 2) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (by omega)

/-- Case C2, `t = 3`: head `S_3` (form I, `b = 21`), certified rows below `n = 48`. -/
theorem caseC_3 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 3 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 3 q h) := by
  by_cases hm : (n, 3, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 21 < n ∧ (q = 0 → 6 ≤ h) := by
    by_cases hN : n < 48
    · have key : ∀ n' ∈ List.range 48, ∀ q' ∈ List.range 7,
          2 + 3 * 3 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 3, q', (n' - 1) / 2 - 6 - 3 * 3 - 4 * q') ∈ rowsC ∨
          2 * 21 < n' ∧ (q' = 0 → 6 ≤ ((n' - 1) / 2 - 6 - 3 * 3 - 4 * q')) := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 3 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by refine ⟨by omega, fun _ => by omega⟩)
  obtain ⟨hB, hG0⟩ := hG
  rcases q with _ | q
  · have hmin := hG0 rfl
    exact glueI_free (b := 21) (ps := [.tri 6 14 20, .tri 8 13 21, .tri 9 10 19, .quadH 15 16 17 18, .pair 11 12])
      (q1 := 0) (h1 := 6) (q2 := 0) (h2 := h - 6) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · exact glueI_free (b := 21) (ps := [.tri 6 14 20, .tri 8 13 21, .tri 9 10 19, .quad 15 16 17 18, .pair 11 12])
      (q1 := 1) (h1 := 2) (q2 := q) (h2 := h - 2) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (by omega)

/-- Case C2, `t = 4`: head `S_4` (form I, `b = 24`), certified rows below `n = 54`. -/
theorem caseC_4 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 4 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 4 q h) := by
  by_cases hm : (n, 4, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 24 < n ∧ (q = 0 → 6 ≤ h) := by
    by_cases hN : n < 54
    · have key : ∀ n' ∈ List.range 54, ∀ q' ∈ List.range 7,
          2 + 3 * 4 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 4, q', (n' - 1) / 2 - 6 - 3 * 4 - 4 * q') ∈ rowsC ∨
          2 * 24 < n' ∧ (q' = 0 → 6 ≤ ((n' - 1) / 2 - 6 - 3 * 4 - 4 * q')) := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 4 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by refine ⟨by omega, fun _ => by omega⟩)
  obtain ⟨hB, hG0⟩ := hG
  rcases q with _ | q
  · have hmin := hG0 rfl
    exact glueI_free (b := 24) (ps := [.tri 6 11 17, .tri 8 12 20, .tri 9 13 22, .tri 10 14 24, .quadH 15 16 18 19, .pair 21 23])
      (q1 := 0) (h1 := 6) (q2 := 0) (h2 := h - 6) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · exact glueI_free (b := 24) (ps := [.tri 6 11 17, .tri 8 12 20, .tri 9 13 22, .tri 10 14 24, .quad 15 16 18 19, .pair 21 23])
      (q1 := 1) (h1 := 2) (q2 := q) (h2 := h - 2) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (by omega)

/-- Case C1, `t = 5`: head `S_5` (form J, `b = 24`), certified rows below `n = 56`. -/
theorem caseC_5 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 5 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 5 q h) := by
  by_cases hm : (n, 5, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 26 < n ∧ (q = 0 → 5 ≤ h ∧ (h = 5 → n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11)) := by
    by_cases hN : n < 56
    · have key : ∀ n' ∈ List.range 56, ∀ q' ∈ List.range 8,
          2 + 3 * 5 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 5, q', (n' - 1) / 2 - 6 - 3 * 5 - 4 * q') ∈ rowsC ∨
          2 * 26 < n' ∧ (q' = 0 → 5 ≤ ((n' - 1) / 2 - 6 - 3 * 5 - 4 * q') ∧ (((n' - 1) / 2 - 6 - 3 * 5 - 4 * q') = 5 → n' % 12 = 1 ∨ n' % 12 = 2 ∨ n' % 12 = 5 ∨ n' % 12 = 6 ∨ n' % 12 = 7 ∨ n' % 12 = 10 ∨ n' % 12 = 11)) := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 5 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by refine ⟨by omega, fun _ => ⟨by omega, fun _ => by omega⟩⟩)
  obtain ⟨hB, hG0⟩ := hG
  rcases q with _ | q
  · obtain ⟨hmin, hone⟩ := hG0 rfl
    exact glueJ_free (b := 24) (ps := [.tri 6 14 20, .tri 8 15 23, .tri 9 17 26, .tri 10 12 22, .tri 11 13 24, .quadH 16 21 18 19])
      (q1 := 0) (h1 := 4) (q2 := 0) (h2 := h - 4) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => hone (by omega))
      (by omega) (by omega)
  · exact glueJ_free (b := 24) (ps := [.tri 6 14 20, .tri 8 15 23, .tri 9 17 26, .tri 10 12 22, .tri 11 13 24, .quad 16 18 19 21])
      (q1 := 1) (h1 := 0) (q2 := q) (h2 := h - 0) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
      (by omega) (by omega)

/-- Case C1, `t = 6`: head `S_6` (form I, `b = 28`), certified rows below `n = 62`. -/
theorem caseC_6 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 6 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 6 q h) := by
  by_cases hm : (n, 6, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 28 < n ∧ (q = 0 → 4 ≤ h) := by
    by_cases hN : n < 62
    · have key : ∀ n' ∈ List.range 62, ∀ q' ∈ List.range 8,
          2 + 3 * 6 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 6, q', (n' - 1) / 2 - 6 - 3 * 6 - 4 * q') ∈ rowsC ∨
          2 * 28 < n' ∧ (q' = 0 → 4 ≤ ((n' - 1) / 2 - 6 - 3 * 6 - 4 * q')) := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 6 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by refine ⟨by omega, fun _ => by omega⟩)
  obtain ⟨hB, hG0⟩ := hG
  rcases q with _ | q
  · have hmin := hG0 rfl
    exact glueI_free (b := 28) (ps := [.tri 6 13 19, .tri 8 16 24, .tri 9 17 26, .tri 10 18 28, .tri 11 14 25, .tri 12 15 27, .quadH 20 21 22 23])
      (q1 := 0) (h1 := 4) (q2 := 0) (h2 := h - 4) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · exact glueI_free (b := 28) (ps := [.tri 6 13 19, .tri 8 16 24, .tri 9 17 26, .tri 10 18 28, .tri 11 14 25, .tri 12 15 27, .quad 20 21 22 23])
      (q1 := 1) (h1 := 0) (q2 := q) (h2 := h - 0) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (by omega)

/-- Case C1, `t = 7`: head `S_7` (form I, `b = 31`), certified rows below `n = 68`. -/
theorem caseC_7 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 7 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 7 q h) := by
  by_cases hm : (n, 7, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 31 < n ∧ (q = 0 → 4 ≤ h) := by
    by_cases hN : n < 68
    · have key : ∀ n' ∈ List.range 68, ∀ q' ∈ List.range 9,
          2 + 3 * 7 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 7, q', (n' - 1) / 2 - 6 - 3 * 7 - 4 * q') ∈ rowsC ∨
          2 * 31 < n' ∧ (q' = 0 → 4 ≤ ((n' - 1) / 2 - 6 - 3 * 7 - 4 * q')) := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 7 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by refine ⟨by omega, fun _ => by omega⟩)
  obtain ⟨hB, hG0⟩ := hG
  rcases q with _ | q
  · have hmin := hG0 rfl
    exact glueI_free (b := 31) (ps := [.tri 6 24 30, .tri 8 23 31, .tri 9 16 25, .tri 10 17 27, .tri 11 18 29, .tri 12 14 26, .tri 13 15 28, .quadH 19 20 21 22])
      (q1 := 0) (h1 := 4) (q2 := 0) (h2 := h - 4) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · exact glueI_free (b := 31) (ps := [.tri 6 24 30, .tri 8 23 31, .tri 9 16 25, .tri 10 17 27, .tri 11 18 29, .tri 12 14 26, .tri 13 15 28, .quad 19 20 21 22])
      (q1 := 1) (h1 := 0) (q2 := q) (h2 := h - 0) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (by omega)

/-- Case C1, `t = 8`: head `S_8` (form J, `b = 33`), certified rows below `n = 74`. -/
theorem caseC_8 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 8 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 8 q h) := by
  by_cases hm : (n, 8, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 35 < n ∧ (q = 0 → 5 ≤ h ∧ (h = 5 → n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11)) := by
    by_cases hN : n < 74
    · have key : ∀ n' ∈ List.range 74, ∀ q' ∈ List.range 10,
          2 + 3 * 8 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 8, q', (n' - 1) / 2 - 6 - 3 * 8 - 4 * q') ∈ rowsC ∨
          2 * 35 < n' ∧ (q' = 0 → 5 ≤ ((n' - 1) / 2 - 6 - 3 * 8 - 4 * q') ∧ (((n' - 1) / 2 - 6 - 3 * 8 - 4 * q') = 5 → n' % 12 = 1 ∨ n' % 12 = 2 ∨ n' % 12 = 5 ∨ n' % 12 = 6 ∨ n' % 12 = 7 ∨ n' % 12 = 10 ∨ n' % 12 = 11)) := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 8 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by refine ⟨by omega, fun _ => ⟨by omega, fun _ => by omega⟩⟩)
  obtain ⟨hB, hG0⟩ := hG
  rcases q with _ | q
  · obtain ⟨hmin, hone⟩ := hG0 rfl
    exact glueJ_free (b := 33) (ps := [.tri 6 17 23, .tri 8 16 24, .tri 9 19 28, .tri 10 15 25, .tri 11 20 31, .tri 12 21 33, .tri 13 22 35, .tri 14 18 32, .quadH 26 27 29 30])
      (q1 := 0) (h1 := 4) (q2 := 0) (h2 := h - 4) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => hone (by omega))
      (by omega) (by omega)
  · exact glueJ_free (b := 33) (ps := [.tri 6 17 23, .tri 8 16 24, .tri 9 19 28, .tri 10 15 25, .tri 11 20 31, .tri 12 21 33, .tri 13 22 35, .tri 14 18 32, .quad 26 27 29 30])
      (q1 := 1) (h1 := 0) (q2 := q) (h2 := h - 0) (by decide +kernel) (by omega)
      (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
      (by omega) (by omega)

/-- Case C3, `t = 9`: head `S_9` (form I, `b = 35`), certified rows below `n = 72`. -/
theorem caseC_9 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 9 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 9 q h) := by
  by_cases hm : (n, 9, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 35 < n := by
    by_cases hN : n < 72
    · have key : ∀ n' ∈ List.range 72, ∀ q' ∈ List.range 10,
          2 + 3 * 9 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 9, q', (n' - 1) / 2 - 6 - 3 * 9 - 4 * q') ∈ rowsC ∨
          2 * 35 < n' := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 9 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by omega)
  exact glueI_free (b := 35) (ps := [.tri 6 20 26, .tri 8 21 29, .tri 9 22 31, .tri 10 23 33, .tri 11 24 35, .tri 12 16 28, .tri 13 17 30, .tri 14 18 32, .tri 15 19 34, .pair 25 27])
    (q1 := 0) (h1 := 2) (q2 := q) (h2 := h - 2) (by decide +kernel) (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- Case C3, `t = 10`: head `S_10` (form I, `b = 38`), certified rows below `n = 78`. -/
theorem caseC_10 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 10 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 10 q h) := by
  by_cases hm : (n, 10, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 38 < n := by
    by_cases hN : n < 78
    · have key : ∀ n' ∈ List.range 78, ∀ q' ∈ List.range 10,
          2 + 3 * 10 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 10, q', (n' - 1) / 2 - 6 - 3 * 10 - 4 * q') ∈ rowsC ∨
          2 * 38 < n' := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 10 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by omega)
  exact glueI_free (b := 38) (ps := [.tri 6 23 29, .tri 8 20 28, .tri 9 18 27, .tri 10 22 32, .tri 11 25 36, .tri 12 26 38, .tri 13 24 37, .tri 14 21 35, .tri 15 19 34, .tri 16 17 33, .pair 30 31])
    (q1 := 0) (h1 := 2) (q2 := q) (h2 := h - 2) (by decide +kernel) (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- Case C3, `t = 11`: head `S_11` (form I, `b = 41`), certified rows below `n = 84`. -/
theorem caseC_11 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 11 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 11 q h) := by
  by_cases hm : (n, 11, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 41 < n := by
    by_cases hN : n < 84
    · have key : ∀ n' ∈ List.range 84, ∀ q' ∈ List.range 11,
          2 + 3 * 11 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 11, q', (n' - 1) / 2 - 6 - 3 * 11 - 4 * q') ∈ rowsC ∨
          2 * 41 < n' := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 11 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by omega)
  exact glueI_free (b := 41) (ps := [.tri 6 25 31, .tri 8 24 32, .tri 9 21 30, .tri 10 19 29, .tri 11 26 37, .tri 12 27 39, .tri 13 28 41, .tri 14 20 34, .tri 15 18 33, .tri 16 22 38, .tri 17 23 40, .pair 35 36])
    (q1 := 0) (h1 := 2) (q2 := q) (h2 := h - 2) (by decide +kernel) (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- Case C3, `t = 12`: head `S_12` (form I, `b = 44`), certified rows below `n = 90`. -/
theorem caseC_12 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 12 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 12 q h) := by
  by_cases hm : (n, 12, q, h) ∈ rowsC
  · exact rowsC_dec hm
  have hG : 2 * 44 < n := by
    by_cases hN : n < 90
    · have key : ∀ n' ∈ List.range 90, ∀ q' ∈ List.range 12,
          2 + 3 * 12 + 4 * q' + 6 ≤ (n' - 1) / 2 →
          (n', 12, q', (n' - 1) / 2 - 6 - 3 * 12 - 4 * q') ∈ rowsC ∨
          2 * 44 < n' := by
        decide +kernel
      have k := key n (List.mem_range.2 hN) q (List.mem_range.2 (by omega)) (by omega)
      rw [show (n - 1) / 2 - 6 - 3 * 12 - 4 * q = h by omega] at k
      exact k.resolve_left hm
    · exact (by omega)
  exact glueI_free (b := 44) (ps := [.tri 6 27 33, .tri 8 23 31, .tri 9 25 34, .tri 10 22 32, .tri 11 24 35, .tri 12 28 40, .tri 13 29 42, .tri 14 30 44, .tri 15 26 41, .tri 16 21 37, .tri 17 19 36, .tri 18 20 38, .pair 39 43])
    (q1 := 0) (h1 := 2) (q2 := q) (h2 := h - 2) (by decide +kernel) (by omega)
    (by omega) (by omega) (by omega) (by omega)

end KS34
end Alspach
