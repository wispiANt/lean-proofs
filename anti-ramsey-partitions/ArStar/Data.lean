module

public import ArStar.Small

@[expose] public section

/-! The bound for `r = 11, 13, 15`. -/

namespace ArStar


/-- Data for `r = 11`, at most 9 arcs. -/
def sd11a : SD where
  D := 3000
  wk := 1029798
  g := 743/1000
  pd := [(2, 3, 4950), (2, 4, 51975), (2, 5, 41250), (3, 3, 71775), (3, 4, 71775), (3, 5, 165000)]
  pn := [(2, 5, 41250)]
  z0 := [0, 0, 0, 1/42, 29/2800, 87/5600, 1/400]
  z1 := [0, 0, 0, 1/84]

/-- Data for `r = 11`, at most 8 arcs. -/
def sd11b : SD where
  D := 3000
  wk := 1002078
  g := 723/1000
  pd := [(2, 4, 51975), (2, 5, 41250), (3, 3, 71775), (3, 4, 71775), (3, 5, 165000)]
  pn := [(2, 5, 41250)]
  z0 := [0, 0, 0, 1/42, 29/2800, 87/5600]
  z1 := [0, 0, 0, 1/84]

/-- Data for `r = 13`. -/
def sd13 : SD where
  D := 3000
  wk := 3562416
  g := 173/250
  pd := [(2, 4, 30420), (2, 5, 109980), (2, 6, 67860), (3, 3, 38610), (3, 4, 184470), (3, 5, 137280), (3, 6, 398970), (4, 4, 171600), (4, 5, 600600)]
  pn := [(2, 5, 44460), (2, 6, 46800), (3, 6, 214500)]
  z0 := [0, 0, 0, 1/120, 1/90, 2/525, 43/6000, 13/4125]
  z1 := [0, 0, 0, 1/120, 1/330]

/-- Data for `r = 15`. -/
def sd15 : SD where
  D := 3000
  wk := 16216200
  g := 21/25
  pd := [(2, 7, 52500), (3, 7, 273000), (4, 6, 552825), (4, 7, 1023750), (5, 5, 450450)]
  pn := [(2, 7, 52500), (3, 7, 273000)]
  z0 := [0, 0, 0, 0, 1/264, 27/15400, 7/10296]
  z1 := [0, 0, 0, 0, 1/495, 1/1287]

theorem odd5 : Bound (2 * 5 + 1) :=
  odd_small (d := sd11a) (d' := sd11b) (tot := 9) (tot' := 8) (fuel := 400) (fuel' := 400) (bmin := 12)
    (b2 := 60) (b3 := 60) (b4 := 100) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem odd6 : Bound (2 * 6 + 1) :=
  odd_small (d := sd13) (d' := sd13) (tot := 12) (tot' := 12) (fuel := 400) (fuel' := 400) (bmin := 28)
    (b2 := 110) (b3 := 110) (b4 := 210) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem odd7 : Bound (2 * 7 + 1) :=
  odd_small (d := sd15) (d' := sd15) (tot := 14) (tot' := 14) (fuel := 400) (fuel' := 400) (bmin := 90)
    (b2 := 90) (b3 := 90) (b4 := 792) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The bound for all `r ≥ 11`. -/
theorem bound_ge_11 {r : ℕ} (hr : 11 ≤ r) : Bound r := by
  rcases Nat.lt_or_ge r 17 with h | h
  · have h11 : Bound 11 := odd5
    have h13 : Bound 13 := odd6
    have h15 : Bound 15 := odd7
    interval_cases r
    · exact h11
    · exact even_step (m := 6) (by norm_num) h11
    · exact h13
    · exact even_step (m := 7) (by norm_num) h13
    · exact h15
    · exact even_step (m := 8) (by norm_num) h15
  · exact bound_ge_17 h

end ArStar
