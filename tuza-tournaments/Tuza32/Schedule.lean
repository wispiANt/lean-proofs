module

public import Tuza32.Masters
public import Tuza32.DesignSpec

@[expose] public section

/-!
# The even design schedule: `12^t s^1` for every `(t, s)` the even route uses

Paper: tuza32-w11-opus-lower/RESULT.md §4 (schedule) with tuza32-w12-sol-read/REVIEW.md
("Lemma R and the unbounded design schedule"). Only lean7's `hasGDD12_lemmaW` (Lemma W,
`u ≡ 3 mod 6`, `h ≤ 8u`), `hasGDD12_masters` (15 masters, Lemma R, `h ≤ 28`) and `holeTrick`
are used; the `s = 0` family `12^t` comes from the same three (`h = 0`), so no separate Bose or
STS inflation is needed.

* `t ≡ 3 (mod 6)`: Lemma W directly.
* `t` a master size: Lemma R.
* `t ∈ {19, 20, 22, 25, 26, 28, 29}`: hole trick `W(u, 12r+s) ← R(M_r, s)` with
  `(u, r) = (15,4), (15,5), (15,7), (21,4), (21,5), (21,7), (21,8)`.
* `t ≥ 30`: `r = 9, 4, 5, 7, 8` for `t ≡ 0, 1, 2, 4, 5 (mod 6)`, `u = t − r ≡ 3`, `u ≥ 21`.
-/

namespace Tuza32.Designs

/-- Lemma W around an inner design. -/
theorem viaHole {u r s : ℕ} (hu : u % 6 = 3) (hs : Even s) (hle : 12 * r + s ≤ 8 * u)
    (hin : HasGDD12 r s) : HasGDD12 (u + r) s :=
  holeTrick (hasGDD12_lemmaW u (12 * r + s) hu (by
    obtain ⟨k, hk⟩ := hs; exact ⟨6 * r + k, by omega⟩) hle) hin

theorem master_of {t s : ℕ} (ht : t ∈ ([4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 23, 24] :
    List ℕ)) (hs : Even s) (h28 : s ≤ 28) : HasGDD12 t s :=
  hasGDD12_masters t s ht hs h28

theorem w_of {t s : ℕ} (ht : t % 6 = 3) (hs : Even s) (hle : s ≤ 8 * t) : HasGDD12 t s :=
  hasGDD12_lemmaW t s ht hs hle

/-- **The schedule.** A 3-GDD of type `12^t s^1` for every `t ≥ 3` and even `s ≤ 28`, except
`(t, s) = (3, 26), (3, 28)` (order 64 uses `n64.json` instead). Includes `s = 0`. -/
theorem hasGDD12_sched (t s : ℕ) (ht : 3 ≤ t) (hs : Even s) (h28 : s ≤ 28)
    (h3 : t = 3 → s ≤ 24) : HasGDD12 t s := by
  by_cases hbig : 30 ≤ t
  · have h4 : HasGDD12 4 s := master_of (by decide) hs h28
    have h5 : HasGDD12 5 s := master_of (by decide) hs h28
    have h7 : HasGDD12 7 s := master_of (by decide) hs h28
    have h8 : HasGDD12 8 s := master_of (by decide) hs h28
    have h9 : HasGDD12 9 s := w_of (by decide) hs (by omega)
    have hm : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
    rcases hm with hm | hm | hm | hm | hm | hm
    · have e : t = (t - 9) + 9 := by omega
      rw [e]; exact viaHole (by omega) hs (by omega) h9
    · have e : t = (t - 4) + 4 := by omega
      rw [e]; exact viaHole (by omega) hs (by omega) h4
    · have e : t = (t - 5) + 5 := by omega
      rw [e]; exact viaHole (by omega) hs (by omega) h5
    · exact w_of hm hs (by omega)
    · have e : t = (t - 7) + 7 := by omega
      rw [e]; exact viaHole (by omega) hs (by omega) h7
    · have e : t = (t - 8) + 8 := by omega
      rw [e]; exact viaHole (by omega) hs (by omega) h8
  · have hM : ∀ m, m ∈ ([4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 23, 24] : List ℕ) →
        HasGDD12 m s := fun m hm => master_of hm hs h28
    interval_cases t
    · exact w_of (by decide) hs (by omega)
    · exact hM 4 (by decide)
    · exact hM 5 (by decide)
    · exact hM 6 (by decide)
    · exact hM 7 (by decide)
    · exact hM 8 (by decide)
    · exact w_of (by decide) hs (by omega)
    · exact hM 10 (by decide)
    · exact hM 11 (by decide)
    · exact hM 12 (by decide)
    · exact hM 13 (by decide)
    · exact hM 14 (by decide)
    · exact w_of (by decide) hs (by omega)
    · exact hM 16 (by decide)
    · exact hM 17 (by decide)
    · exact hM 18 (by decide)
    · exact viaHole (u := 15) (r := 4) (by decide) hs (by omega) (hM 4 (by decide))
    · exact viaHole (u := 15) (r := 5) (by decide) hs (by omega) (hM 5 (by decide))
    · exact w_of (by decide) hs (by omega)
    · exact viaHole (u := 15) (r := 7) (by decide) hs (by omega) (hM 7 (by decide))
    · exact hM 23 (by decide)
    · exact hM 24 (by decide)
    · exact viaHole (u := 21) (r := 4) (by decide) hs (by omega) (hM 4 (by decide))
    · exact viaHole (u := 21) (r := 5) (by decide) hs (by omega) (hM 5 (by decide))
    · exact w_of (by decide) hs (by omega)
    · exact viaHole (u := 21) (r := 7) (by decide) hs (by omega) (hM 7 (by decide))
    · exact viaHole (u := 21) (r := 8) (by decide) hs (by omega) (hM 8 (by decide))

/-- The `12^t` family (`s = 0`) for every `t ≥ 3`. -/
theorem hasGDD12_zero (t : ℕ) (ht : 3 ≤ t) : HasGDD12 t 0 :=
  hasGDD12_sched t 0 ht ⟨0, rfl⟩ (by omega) (fun _ => by omega)

open Tuza32.Spec in
/-- **Every even order the route uses.** For even `n ≥ classStart (n % 12)`, `n ≠ 64`, the GDD
`12^t s^1` with `t = tOf n`, `s = schS (n % 12)` exists, and `n = 12 t + s + 2`, `t ≥ 3`. -/
theorem hasGDD12_even (n : ℕ) (hn : n % 2 = 0) (hstart : classStart (n % 12) ≤ n)
    (h64 : n ≠ 64) :
    n = 12 * tOf n + schS (n % 12) + 2 ∧ 3 ≤ tOf n ∧ HasGDD12 (tOf n) (schS (n % 12)) := by
  have hr : n % 12 = 0 ∨ n % 12 = 2 ∨ n % 12 = 4 ∨ n % 12 = 6 ∨ n % 12 = 8 ∨ n % 12 = 10 := by
    omega
  have key : n = 12 * tOf n + schS (n % 12) + 2 ∧ 3 ≤ tOf n ∧ schS (n % 12) ≤ 28 ∧
      Even (schS (n % 12)) ∧ (tOf n = 3 → schS (n % 12) ≤ 24) := by
    rcases hr with hr | hr | hr | hr | hr | hr <;>
      simp only [tOf, hr, schS, classStart] at hstart ⊢ <;>
      refine ⟨by omega, by omega, by omega, by decide, fun h => by omega⟩
  exact ⟨key.1, key.2.1, hasGDD12_sched _ _ key.2.1 key.2.2.2.1 key.2.2.1 key.2.2.2.2⟩

end Tuza32.Designs
