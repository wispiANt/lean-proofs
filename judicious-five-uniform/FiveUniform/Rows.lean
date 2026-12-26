module

public import FiveUniform.Hubs

@[expose] public section

section

/-! Univariate signs for the prefix lemma. Each identity is in homogeneous
powers of the distances to the two endpoints. The ring and positivity
tactics check the coefficients and the implied inequality inside Lean. -/

set_option maxRecDepth 8000

namespace RankFive.Prefix

set_option maxHeartbeats 6000000 in
theorem rowI1 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -(1 - x)^4*(2*(x + 1)^4 - 1) + (x + 1)^4 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : -(1 - x)^4*(2*(x + 1)^4 - 1) + (x + 1)^4 =
      ((((((((0 * v +
      0 * u^1) * v +
      20 * u^2) * v +
      120 * u^3) * v +
      290 * u^4) * v +
      360 * u^5) * v +
      248 * u^6) * v +
      96 * u^7) * v +
      16 * u^8) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowI2 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -(1 - x)^3*(2*(x + 1)^4 - 1) + 2029*(x + 1)^4/2000 := by
  rcases le_total x (61/2000) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 61/2000 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -(1 - x)^3*(2*(x + 1)^4 - 1) + 2029*(x + 1)^4/2000 =
        (((((((1856000000000000000000/3142742836021 * v +
        9314432000000000000000/3142742836021 * u^1) * v +
        18707031264000000000000/3142742836021 * u^2) * v +
        18811572222368000000000/3142742836021 * u^3) * v +
        9504064021949556000000/3142742836021 * u^4) * v +
        1972571101329444000000/3142742836021 * u^5) * v +
        38674912363717444000/3142742836021 * u^6) * v +
        7194880901315116042/3142742836021 * u^7) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 61/2000
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -(1 - x)^3*(2*(x + 1)^4 - 1) + 2029*(x + 1)^4/2000 =
        (((((((7194880901315116042/103049209247533214217979 * v +
        60275591440663936000/14721315606790459173997 * u^1) * v +
        39054671108232540000000/2103045086684351310571 * u^2) * v +
        1505934405875430508000000/14721315606790459173997 * u^3) * v +
        3196241361949248000000000/14721315606790459173997 * u^4) * v +
        3198433531008000000000000/14721315606790459173997 * u^5) * v +
        1502174208000000000000000/14721315606790459173997 * u^6) * v +
        2077696000000000000000000/103049209247533214217979 * u^7) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowI3 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -(1 - x)^2*(2*(x + 1)^4 - 1) + 43*(x + 1)^4/40 := by
  rcases le_total x (9/100) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 9/100 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -(1 - x)^2*(2*(x + 1)^4 - 1) + 43*(x + 1)^4/40 =
        ((((((25000000000/177147 * v +
        11000000000/19683 * u^1) * v +
        48505000000/59049 * u^2) * v +
        95048900000/177147 * u^3) * v +
        1004590750/6561 * u^4) * v +
        2051109100/59049 * u^5) * v +
        2562922756/177147 * u^6) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 9/100
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -(1 - x)^2*(2*(x + 1)^4 - 1) + 43*(x + 1)^4/40 =
        ((((((7688768268/567869252041 * v +
        325933623100/567869252041 * u^1) * v +
        12187979750750/567869252041 * u^2) * v +
        55483353400000/567869252041 * u^3) * v +
        97173880000000/567869252041 * u^4) * v +
        71896000000000/567869252041 * u^5) * v +
        17200000000000/567869252041 * u^6) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowI4 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -(1 - x)*(2*(x + 1)^4 - 1) + 39*(x + 1)^4/32 := by
  rcases le_total x (7/40) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 7/40 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -(1 - x)*(2*(x + 1)^4 - 1) + 39*(x + 1)^4/32 =
        (((((3200000/2401 * v +
        10560000/2401 * u^1) * v +
        11724000/2401 * u^2) * v +
        4507800/2401 * u^3) * v +
        730565/9604 * u^4) * v +
        24939/1372 * u^5) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 7/40
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -(1 - x)*(2*(x + 1)^4 - 1) + 39*(x + 1)^4/32 =
        (((((135779/17393508 * v +
        3601985/52180524 * u^1) * v +
        221092400/13045131 * u^2) * v +
        104176000/1449459 * u^3) * v +
        1356800000/13045131 * u^4) * v +
        665600000/13045131 * u^5) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowIstar (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -7*(1 - x)^5*(2*(x + 1)^4 - 1)/32 - (1 - x)*(2*(x + 1)^4 - 1) - 7*(x + 1)^5/32 + 643*(x + 1)^4/400 := by
  rcases le_total x (3/20) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 3/20 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -7*(1 - x)^5*(2*(x + 1)^4 - 1)/32 - (1 - x)*(2*(x + 1)^4 - 1) - 7*(x + 1)^5/32 + 643*(x + 1)^4/400 =
        (((((((((87040000000/19683 * v +
        201728000000/6561 * u^1) * v +
        597740800000/6561 * u^2) * v +
        108377920000/729 * u^3) * v +
        941369368000/6561 * u^4) * v +
        531529910000/6561 * u^5) * v +
        159174962000/6561 * u^6) * v +
        19672195700/6561 * u^7) * v +
        8073465055/26244 * u^8) * v +
        47301444841/314928 * u^9) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 3/20
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -7*(1 - x)^5*(2*(x + 1)^4 - 1)/32 - (1 - x)*(2*(x + 1)^4 - 1) - 7*(x + 1)^5/32 + 643*(x + 1)^4/400 =
        (((((((((47301444841/1897406023952 * v +
        143068191670/118587876497 * u^1) * v +
        4795247257400/118587876497 * u^2) * v +
        32425971208000/118587876497 * u^3) * v +
        103765580230000/118587876497 * u^4) * v +
        191738528704000/118587876497 * u^5) * v +
        217701399680000/118587876497 * u^6) * v +
        150424729600000/118587876497 * u^7) * v +
        57999872000000/118587876497 * u^8) * v +
        9584640000000/118587876497 * u^9) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowII1 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 647*x^2/500 - (1 - x)^2*(x + 1)^4 + 647/500 := by
  rcases le_total x (13/50) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 13/50 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : 647*x^2/500 - (1 - x)^2*(x + 1)^4 + 647/500 =
        ((((((4593750000/4826809 * v +
        19437500000/4826809 * u^1) * v +
        30704287500/4826809 * u^2) * v +
        21415650000/4826809 * u^3) * v +
        5561377500/4826809 * u^4) * v +
        30825700/4826809 * u^5) * v +
        19733891/4826809 * u^6) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 13/50
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : 647*x^2/500 - (1 - x)^2*(x + 1)^4 + 647/500 =
        ((((((19733891/2565726409 * v +
        367662800/2565726409 * u^1) * v +
        47742065000/2565726409 * u^2) * v +
        208811650000/2565726409 * u^3) * v +
        331115537500/2565726409 * u^4) * v +
        212701250000/2565726409 * u^5) * v +
        40437500000/2565726409 * u^6) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowII2 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 11*x^2/10 - (1 - x)^2*(x + 1)^3 + 11/10 := by
  rcases le_total x (1/5) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 1/5 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : 11*x^2/10 - (1 - x)^2*(x + 1)^3 + 11/10 =
        (((((625/2 * v +
        1875/2 * u^1) * v +
        2025/2 * u^2) * v +
        1175/2 * u^3) * v +
        320 * u^4) * v +
        119 * u^5) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 1/5
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : 11*x^2/10 - (1 - x)^2*(x + 1)^3 + 11/10 =
        (((((119/1024 * v +
        1695/1024 * u^1) * v +
        6775/512 * u^2) * v +
        16475/512 * u^3) * v +
        28875/1024 * u^4) * v +
        6875/1024 * u^5) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowII3 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ x^2 - (1 - x)^2*(x + 1)^2 + 1 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : x^2 - (1 - x)^2*(x + 1)^2 + 1 =
      ((((0 * v +
      0 * u^1) * v +
      3 * u^2) * v +
      6 * u^3) * v +
      2 * u^4) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowII4 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 111*x^2/100 - (1 - x)*(x + 1)^2 + 111/100 := by
  rcases le_total x (21/100) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 21/100 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : 111*x^2/100 - (1 - x)*(x + 1)^2 + 111/100 =
        (((110000/9261 * v +
        40000/3087 * u^1) * v +
        113/343 * u^2) * v +
        2312/9261 * u^3) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 21/100
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : 111*x^2/100 - (1 - x)*(x + 1)^2 + 111/100 =
        (((2312/493039 * v +
        21551/493039 * u^1) * v +
        1746200/493039 * u^2) * v +
        2220000/493039 * u^3) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowIII11 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -2*(1 - x)^4*(x + 1)^4 + 1019*(1 - x)^4/1000 + 1019*(x + 1)^4/1000 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : -2*(1 - x)^4*(x + 1)^4 + 1019*(1 - x)^4/1000 + 1019*(x + 1)^4/1000 =
      ((((((((19/500 * v +
      38/125 * u^1) * v +
      5323/250 * u^2) * v +
      15437/125 * u^3) * v +
      148059/500 * u^4) * v +
      9171/25 * u^5) * v +
      31589/125 * u^6) * v +
      12228/125 * u^7) * v +
      2038/125 * u^8) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowIII12 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -2*(1 - x)^4*(x + 1)^3 + 1401*(1 - x)^4/1400 + 1019*(x + 1)^3/1000 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : -2*(1 - x)^4*(x + 1)^3 + 1401*(1 - x)^4/1400 + 1019*(x + 1)^3/1000 =
      (((((((69/3500 * v +
      1669/1400 * u^1) * v +
      152601/7000 * u^2) * v +
      579773/7000 * u^3) * v +
      131451/1000 * u^4) * v +
      51969/500 * u^5) * v +
      11209/250 * u^6) * v +
      1019/125 * u^7) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowIII13 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -2*(1 - x)^4*(x + 1)^2 + 849*(1 - x)^4/800 + 1019*(x + 1)^2/1000 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : -2*(1 - x)^4*(x + 1)^2 + 849*(1 - x)^4/800 + 1019*(x + 1)^2/1000 =
      ((((((321/4000 * v +
      4549/2000 * u^1) * v +
      78221/4000 * u^2) * v +
      11209/250 * u^3) * v +
      41779/1000 * u^4) * v +
      1019/50 * u^5) * v +
      1019/250 * u^6) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowIII14 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 1019*x/1000 - 2*(1 - x)^4*(x + 1) + 2483*(1 - x)^4/2000 + 1019/1000 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : 1019*x/1000 - 2*(1 - x)^4*(x + 1) + 2483*(1 - x)^4/2000 + 1019/1000 =
      (((((521/2000 * v +
      6711/2000 * u^1) * v +
      7133/500 * u^2) * v +
      2038/125 * u^3) * v +
      9171/1000 * u^4) * v +
      1019/500 * u^5) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowIII21 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -2*(1 - x)^3*(x + 1)^4 + 1019*(1 - x)^3/1000 + 1401*(x + 1)^4/1400 := by
  rcases le_total x (1/20) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 1/20 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -2*(1 - x)^3*(x + 1)^4 + 1019*(1 - x)^3/1000 + 1401*(x + 1)^4/1400 =
        (((((((176640000/7 * v +
        764224000/7 * u^1) * v +
        1213276800/7 * u^2) * v +
        795485920/7 * u^3) * v +
        21567960 * u^4) * v +
        8406120 * u^5) * v +
        18454640 * u^6) * v +
        7360322 * u^7) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 1/20
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -2*(1 - x)^3*(x + 1)^4 + 1019*(1 - x)^3/1000 + 1401*(x + 1)^4/1400 =
        (((((((7360322/893871739 * v +
        679806920/893871739 * u^1) * v +
        22784734920/893871739 * u^2) * v +
        112587494360/893871739 * u^3) * v +
        1604067661920/6257102173 * u^4) * v +
        1571451264000/6257102173 * u^5) * v +
        731658240000/6257102173 * u^6) * v +
        143462400000/6257102173 * u^7) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowIII22 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -2*(1 - x)^3*(x + 1)^3 + 1401*(1 - x)^3/1400 + 1401*(x + 1)^3/1400 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : -2*(1 - x)^3*(x + 1)^3 + 1401*(1 - x)^3/1400 + 1401*(x + 1)^3/1400 =
      ((((((1/700 * v +
      3/350 * u^1) * v +
      4209/350 * u^2) * v +
      8408/175 * u^3) * v +
      46233/700 * u^4) * v +
      12609/350 * u^5) * v +
      1401/175 * u^6) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowIII23 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -2*(1 - x)^3*(x + 1)^2 + 849*(1 - x)^3/800 + 1401*(x + 1)^2/1400 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : -2*(1 - x)^3*(x + 1)^2 + 849*(1 - x)^3/800 + 1401*(x + 1)^2/1400 =
      (((((347/5600 * v +
      451/400 * u^1) * v +
      67619/5600 * u^2) * v +
      1401/56 * u^3) * v +
      2802/175 * u^4) * v +
      1401/350 * u^5) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowIII24 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 1401*x/1400 - 2*(1 - x)^3*(x + 1) + 2483*(1 - x)^3/2000 + 1401/1400 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : 1401*x/1400 - 2*(1 - x)^3*(x + 1) + 2483*(1 - x)^3/2000 + 1401/1400 =
      ((((3391/14000 * v +
      31431/14000 * u^1) * v +
      12609/1400 * u^2) * v +
      1401/200 * u^3) * v +
      1401/700 * u^4) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowIII31 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -2*(1 - x)^2*(x + 1)^4 + 1019*(1 - x)^2/1000 + 849*(x + 1)^4/800 := by
  rcases le_total x (9/100) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 9/100 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -2*(1 - x)^2*(x + 1)^4 + 1019*(1 - x)^2/1000 + 849*(x + 1)^4/800 =
        ((((((26750000000/177147 * v +
        35570000000/59049 * u^1) * v +
        5838650000/6561 * u^2) * v +
        101449735000/177147 * u^3) * v +
        16269903025/118098 * u^4) * v +
        219647875/19683 * u^5) * v +
        2675614087/354294 * u^6) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 9/100
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -2*(1 - x)^2*(x + 1)^4 + 1019*(1 - x)^2/1000 + 849*(x + 1)^4/800 =
        ((((((8026842261/1135738504082 * v +
        207597538825/567869252041 * u^1) * v +
        23171989047225/1135738504082 * u^2) * v +
        54140089810000/567869252041 * u^3) * v +
        95618340900000/567869252041 * u^4) * v +
        70976400000000/567869252041 * u^5) * v +
        16980000000000/567869252041 * u^6) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowIII32 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -2*(1 - x)^2*(x + 1)^3 + 1401*(1 - x)^2/1400 + 849*(x + 1)^3/800 := by
  rcases le_total x (1/10) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 1/10 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -2*(1 - x)^2*(x + 1)^3 + 1401*(1 - x)^2/1400 + 849*(x + 1)^3/800 =
        (((((43375/7 * v +
        319275/14 * u^1) * v +
        1048365/28 * u^2) * v +
        2125933/56 * u^3) * v +
        333489/14 * u^4) * v +
        374541/56 * u^5) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 1/10
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -2*(1 - x)^2*(x + 1)^3 + 1401*(1 - x)^2/1400 + 849*(x + 1)^3/800 =
        (((((124847/1102248 * v +
        1120241/551124 * u^1) * v +
        22172471/1102248 * u^2) * v +
        14962385/275562 * u^3) * v +
        1032950/19683 * u^4) * v +
        283000/19683 * u^5) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowIII33 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -2*(1 - x)^2*(x + 1)^2 + 849*(1 - x)^2/800 + 849*(x + 1)^2/800 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : -2*(1 - x)^2*(x + 1)^2 + 849*(1 - x)^2/800 + 849*(x + 1)^2/800 =
      ((((49/400 * v +
      49/100 * u^1) * v +
      2743/400 * u^2) * v +
      2547/200 * u^3) * v +
      849/200 * u^4) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowIII34 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 849*x/800 - 2*(1 - x)^2*(x + 1) + 2483*(1 - x)^2/2000 + 849/800 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : 849*x/800 - 2*(1 - x)^2*(x + 1) + 2483*(1 - x)^2/2000 + 849/800 =
      (((1211/4000 * v +
      2973/2000 * u^1) * v +
      849/160 * u^2) * v +
      849/400 * u^3) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowIII41 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -1019*x/1000 - (2 - 2*x)*(x + 1)^4 + 2483*(x + 1)^4/2000 + 1019/1000 := by
  rcases le_total x (1/5) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 1/5 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -1019*x/1000 - (2 - 2*x)*(x + 1)^4 + 2483*(x + 1)^4/2000 + 1019/1000 =
        (((((13025/16 * v +
        44595/16 * u^1) * v +
        13757/4 * u^2) * v +
        9797/5 * u^3) * v +
        143139/200 * u^4) * v +
        11221/50 * u^5) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 1/5
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -1019*x/1000 - (2 - 2*x)*(x + 1)^4 + 2483*(x + 1)^4/2000 + 1019/1000 =
        (((((11221/51200 * v +
        68693/25600 * u^1) * v +
        150999/5120 * u^2) * v +
        25313/256 * u^3) * v +
        267205/2048 * u^4) * v +
        62075/1024 * u^5) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowIII42 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -1401*x/1400 - (2 - 2*x)*(x + 1)^3 + 2483*(x + 1)^3/2000 + 1401/1400 := by
  rcases le_total x (1/5) with h | h
  · let u : ℝ := x - 0
    let v : ℝ := 1/5 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -1401*x/1400 - (2 - 2*x)*(x + 1)^3 + 2483*(x + 1)^3/2000 + 1401/1400 =
        ((((16955/112 * v +
        49953/112 * u^1) * v +
        73197/140 * u^2) * v +
        475143/1400 * u^3) * v +
        19806/175 * u^4) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity
  · let u : ℝ := x - 1/5
    let v : ℝ := 1 - x
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have eq : -1401*x/1400 - (2 - 2*x)*(x + 1)^3 + 2483*(x + 1)^3/2000 + 1401/1400 =
        ((((9903/22400 * v +
        317097/89600 * u^1) * v +
        348507/17920 * u^2) * v +
        138339/3584 * u^3) * v +
        12415/512 * u^4) := by
      dsimp [u, v]
      ring
    rw [eq]
    positivity

set_option maxHeartbeats 6000000 in
theorem rowIII43 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -849*x/800 - (2 - 2*x)*(x + 1)^2 + 2483*(x + 1)^2/2000 + 849/800 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : -849*x/800 - (2 - 2*x)*(x + 1)^2 + 2483*(x + 1)^2/2000 + 849/800 =
      (((1211/4000 * v +
      33/100 * u^1) * v +
      11973/4000 * u^2) * v +
      2483/500 * u^3) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 6000000 in
theorem rowIII44 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ -(2 - 2*x)*(x + 1) + 2483/1000 := by
  let u : ℝ := x - 0
  let v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have eq : -(2 - 2*x)*(x + 1) + 2483/1000 =
      ((483/1000 * v +
      483/500 * u^1) * v +
      2483/1000 * u^2) := by
    dsimp [u, v]
    ring
  rw [eq]
  positivity

end RankFive.Prefix

end
