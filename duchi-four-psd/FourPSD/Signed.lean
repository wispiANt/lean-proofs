module

public import FourPSD.Values
public import Mathlib.Tactic.IntervalCases
public import FourPSD.Identity
public import FourPSD.Letters

@[expose] public section

namespace Four.Cert
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (P : Path E)

private theorem hraw (k : ℕ) (hk : k < 14) (i j : Idx)
    (h : ⟪v P i, v P j⟫ = 1) : raw P k i j = raw P k 0 0 := by
  have h0 : ⟪v P 0, v P 0⟫ = 1 := P.xx
  interval_cases k <;> simp only [raw, h, h0]

private theorem h0 (k : ℕ) (hk : k < 14) :
    ev (env P) (e k 1 35 - e k 0 0) = 0 := by
  rw [ev_sub, ev_e, ev_e, hraw P k hk 1 35 P.ur,
    hraw P.rev k hk 1 35 P.rev.ur, sub_self]

private theorem h1 (k : ℕ) (hk : k < 14) :
    ev (env P) (e k 2 34 - e k 0 0) = 0 := by
  rw [ev_sub, ev_e, ev_e, hraw P k hk 2 34 P.pq,
    hraw P.rev k hk 2 34 P.rev.pq, sub_self]

private theorem h2 (k : ℕ) (hk : k < 14) :
    ev (env P) (e k 3 33 - e k 0 0) = 0 := by
  rw [ev_sub, ev_e, ev_e, hraw P k hk 3 33 P.sv,
    hraw P.rev k hk 3 33 P.rev.sv, sub_self]

private theorem h3 (k : ℕ) (hk : k < 14) :
    ev (env P) (e k 32 32 - e k 0 0) = 0 := by
  rw [ev_sub, ev_e, ev_e, hraw P k hk 32 32 P.yy,
    hraw P.rev k hk 32 32 P.rev.yy, sub_self]

private theorem combine {a b : Expr} (ha : ev (env P) a = 0) (hb : ev (env P) b = 0) :
    ev (env P) (a + b) = 0 := by rw [ev_add, ha, hb, add_zero]

private theorem scaleZero (k : ℤ) {a : Expr} (h : ev (env P) a = 0) :
    ev (env P) (k • a) = 0 := by rw [ev_mul, h, mul_zero]

set_option maxHeartbeats 4000000 in
theorem signed_zero : ev (env P) signed = 0 := by
  exact (combine P (combine P (combine P (combine P (combine P (combine P (combine P (scaleZero P (11471688) (h0 P 1 (by decide)))
     (scaleZero P (47401392) (h1 P 1 (by decide)))
    ) (combine P (scaleZero P (17138472) (h2 P 1 (by decide)))
     (scaleZero P (-3483732) (h3 P 1 (by decide)))
    )) (combine P (combine P (scaleZero P (10160808) (h0 P 2 (by decide)))
     (scaleZero P (42586032) (h1 P 2 (by decide)))
    ) (combine P (scaleZero P (17376648) (h2 P 2 (by decide)))
     (scaleZero P (-21884196) (h3 P 2 (by decide)))
    ))) (combine P (combine P (combine P (scaleZero P (154894464) (h0 P 3 (by decide)))
     (scaleZero P (224002944) (h1 P 3 (by decide)))
    ) (combine P (scaleZero P (235576704) (h2 P 3 (by decide)))
     (scaleZero P (117118080) (h3 P 3 (by decide)))
    )) (combine P (combine P (scaleZero P (181574016) (h0 P 4 (by decide)))
     (scaleZero P (727835136) (h1 P 4 (by decide)))
    ) (combine P (scaleZero P (280396416) (h2 P 4 (by decide)))
     (scaleZero P (-301946304) (h3 P 4 (by decide)))
    )))) (combine P (combine P (combine P (combine P (scaleZero P (-33685632) (h0 P 5 (by decide)))
     (scaleZero P (98967552) (h1 P 5 (by decide)))
    ) (combine P (scaleZero P (118128384) (h2 P 5 (by decide)))
     (scaleZero P (54642624) (h3 P 5 (by decide)))
    )) (combine P (combine P (scaleZero P (177952896) (h0 P 6 (by decide)))
     (scaleZero P (360121728) (h1 P 6 (by decide)))
    ) (combine P (scaleZero P (114614016) (h2 P 6 (by decide)))
     (scaleZero P (60017280) (h3 P 6 (by decide)))
    ))) (combine P (combine P (combine P (scaleZero P (31379712) (h0 P 7 (by decide)))
     (scaleZero P (109347840) (h1 P 7 (by decide)))
    ) (combine P (scaleZero P (115927680) (h2 P 7 (by decide)))
     (scaleZero P (57936384) (h3 P 7 (by decide)))
    )) (combine P (combine P (scaleZero P (429658336) (h0 P 8 (by decide)))
     (scaleZero P (415011792) (h1 P 8 (by decide)))
    ) (combine P (scaleZero P (181998720) (h2 P 8 (by decide)))
     (combine P (scaleZero P (-113792592) (h3 P 8 (by decide)))
     (scaleZero P (132440384) (h0 P 9 (by decide)))
    )))))) (combine P (combine P (combine P (combine P (combine P (scaleZero P (480079680) (h1 P 9 (by decide)))
     (scaleZero P (157785600) (h2 P 9 (by decide)))
    ) (combine P (scaleZero P (-397838592) (h3 P 9 (by decide)))
     (scaleZero P (266111616) (h0 P 10 (by decide)))
    )) (combine P (combine P (scaleZero P (31824960) (h1 P 10 (by decide)))
     (scaleZero P (145572480) (h2 P 10 (by decide)))
    ) (combine P (scaleZero P (66777408) (h3 P 10 (by decide)))
     (scaleZero P (114439296) (h0 P 11 (by decide)))
    ))) (combine P (combine P (combine P (scaleZero P (240108288) (h1 P 11 (by decide)))
     (scaleZero P (103688832) (h2 P 11 (by decide)))
    ) (combine P (scaleZero P (-223744128) (h3 P 11 (by decide)))
     (scaleZero P (276835200) (h0 P 12 (by decide)))
    )) (combine P (combine P (scaleZero P (230068992) (h1 P 12 (by decide)))
     (scaleZero P (301972608) (h2 P 12 (by decide)))
    ) (combine P (scaleZero P (-449313984) (h3 P 12 (by decide)))
     (scaleZero P (268553088) (h0 P 13 (by decide)))
    )))) (combine P (combine P (combine P (combine P (scaleZero P (719945856) (h1 P 13 (by decide)))
     (scaleZero P (228622848) (h2 P 13 (by decide)))
    ) (combine P (scaleZero P (119955840) (h3 P 13 (by decide)))
     (scaleZero P (-1007319600) (symA P 0 1))
    )) (combine P (combine P (scaleZero P (4799324352) (symA P 0 2))
     (scaleZero P (1040782320) (symA P 1 2))
    ) (combine P (scaleZero P (-633958256) (symA P 0 3))
     (scaleZero P (481762176) (symA P 1 3))
    ))) (combine P (combine P (combine P (scaleZero P (460668672) (symA P 2 3))
     (scaleZero P (1380438336) (symA P 0 4))
    ) (combine P (scaleZero P (105695808) (symA P 1 4))
     (scaleZero P (265998720) (symA P 2 4))
    )) (combine P (combine P (scaleZero P (-30314496) (symA P 3 4))
     (scaleZero P (844136448) (symA P 0 5))
    ) (combine P (scaleZero P (-119503872) (symA P 1 5))
     (combine P (scaleZero P (-267356160) (symA P 2 5))
     (scaleZero P (343883904) (symA P 3 5))
    ))))))) (combine P (combine P (combine P (combine P (combine P (combine P (scaleZero P (111628032) (symA P 4 5))
     (scaleZero P (1202968560) (symB P 0 1))
    ) (combine P (scaleZero P (2540536320) (symB P 0 2))
     (scaleZero P (-305957568) (symB P 1 2))
    )) (combine P (combine P (scaleZero P (-788412864) (symB P 0 3))
     (scaleZero P (1185624112) (symB P 1 3))
    ) (combine P (scaleZero P (219085712) (symB P 2 3))
     (scaleZero P (366219264) (symB P 0 4))
    ))) (combine P (combine P (combine P (scaleZero P (194588176) (symB P 1 4))
     (scaleZero P (201630320) (symB P 2 4))
    ) (combine P (scaleZero P (-3734016) (symB P 3 4))
     (scaleZero P (131376384) (symB P 0 5))
    )) (combine P (combine P (scaleZero P (388088416) (symB P 1 5))
     (scaleZero P (-571463584) (symB P 2 5))
    ) (combine P (scaleZero P (199444224) (symB P 3 5))
     (scaleZero P (193591872) (symB P 4 5))
    )))) (combine P (combine P (combine P (combine P (scaleZero P (514032576) (symB P 0 6))
     (scaleZero P (1984346800) (symB P 1 6))
    ) (combine P (scaleZero P (-1098610944) (symB P 2 6))
     (scaleZero P (-97389600) (symB P 3 6))
    )) (combine P (combine P (scaleZero P (83693952) (symB P 4 6))
     (scaleZero P (69153216) (symB P 5 6))
    ) (combine P (scaleZero P (1239497088) (symB P 0 7))
     (scaleZero P (-180717696) (symB P 1 7))
    ))) (combine P (combine P (combine P (scaleZero P (292650144) (symB P 2 7))
     (scaleZero P (3247872) (symB P 3 7))
    ) (combine P (scaleZero P (42102144) (symB P 4 7))
     (scaleZero P (179417088) (symB P 5 7))
    )) (combine P (combine P (scaleZero P (208964832) (symB P 6 7))
     (scaleZero P (888744192) (symB P 0 8))
    ) (combine P (scaleZero P (-384027648) (symB P 1 8))
     (combine P (scaleZero P (62411520) (symB P 2 8))
     (scaleZero P (73049472) (symB P 3 8))
    )))))) (combine P (combine P (combine P (combine P (combine P (scaleZero P (77491968) (symB P 4 8))
     (scaleZero P (129180864) (symB P 5 8))
    ) (combine P (scaleZero P (581531904) (symB P 6 8))
     (scaleZero P (-48650496) (symB P 7 8))
    )) (combine P (combine P (scaleZero P (346122048) (symB P 0 9))
     (scaleZero P (1193290944) (symB P 1 9))
    ) (combine P (scaleZero P (-5323200) (symB P 2 9))
     (scaleZero P (-23023680) (symB P 3 9))
    ))) (combine P (combine P (combine P (scaleZero P (135530496) (symB P 4 9))
     (scaleZero P (253132800) (symB P 5 9))
    ) (combine P (scaleZero P (1167054144) (symB P 6 9))
     (scaleZero P (-31056000) (symB P 7 9))
    )) (combine P (combine P (scaleZero P (40490112) (symB P 8 9))
     (scaleZero P (253251264) (symB P 0 10))
    ) (combine P (scaleZero P (205888896) (symB P 1 10))
     (combine P (scaleZero P (135475552) (symB P 2 10))
     (scaleZero P (110876160) (symB P 3 10))
    ))))) (combine P (combine P (combine P (combine P (scaleZero P (-15072576) (symB P 4 10))
     (scaleZero P (-135666624) (symB P 5 10))
    ) (combine P (scaleZero P (-357420864) (symB P 6 10))
     (scaleZero P (21832320) (symB P 7 10))
    )) (combine P (combine P (scaleZero P (-61414848) (symB P 8 10))
     (scaleZero P (-16721664) (symB P 9 10))
    ) (combine P (scaleZero P (274966080) (symB P 0 11))
     (scaleZero P (-270815232) (symB P 1 11))
    ))) (combine P (combine P (combine P (scaleZero P (102662784) (symB P 2 11))
     (scaleZero P (-9524928) (symB P 3 11))
    ) (combine P (scaleZero P (-39031296) (symB P 4 11))
     (scaleZero P (-87872064) (symB P 5 11))
    )) (combine P (combine P (scaleZero P (-243594240) (symB P 6 11))
     (scaleZero P (17720640) (symB P 7 11))
    ) (combine P (scaleZero P (-1156992) (symB P 8 11))
     (combine P (scaleZero P (-15417024) (symB P 9 11))
     (scaleZero P (4892736) (symB P 10 11))
    ))))))))
end Four.Cert
