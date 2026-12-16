module

public import Std

@[expose] public section


/-! Scalar certificates for the finite parameter ranges. All arithmetic is rational. -/
namespace EK.Finite

def n (k : Rat) := 4*k+1
def E (k : Rat) := (3*k+1)/k
def A (k : Rat) := (7*k+1)/(4*n k)
def Cstar (k : Rat) := (k-1)*(k-2)/(4*k*n k)
def alpha (k : Rat) := k/(3*k+2)
def xi (k : Rat) := 3*k*(3*k+1)/((k+1)*(k+2))
def beta (k h : Rat) := (3*k+1)/(k+1)-h*alpha k*(k-1)/(2*k+4)
def gap (k : Rat) := 1/2-A k-alpha k*Cstar k
def cap (k h : Rat) := gap k/(beta k h-1)
def height (k : Nat) : Rat := if k ≤ 8 then 0 else 67/100
def lam (k : Rat) := k/(k-2)
def H (k : Rat) := lam k*(3*k+2)*E k/(2*k+2)
def gamma (k : Rat) := E k*(E k-1)
def slope (k : Nat) (p j : Rat) :=
  (beta k (height k)-alpha k*p/j)/(1-1/(3*j))
def F (k : Nat) (p : Rat) := min (slope k p 1) (slope k p (lam k))
def s₀ (k : Nat) := F k (2*H k/3)
def s₁ (k : Nat) := F k (3*gamma k/5-2*E k/3)

def bmax (k : Nat) : Rat :=
  if k = 4 then 43/1000 else if k = 5 then 38/1000 else
  if k ≤ 8 then 35/1000 else if k ≤ 15 then 33/1000 else 30/1000

def delta (k : Nat) (y : Rat) : Rat :=
  if k = 4 then (if y < 4/5 then 6/5 else 12/5)
  else if k = 5 then 7/4 else if k ≤ 15 then 2 else 6/5

def g (k : Nat) (y : Rat) : Rat :=
  if k = 4 then (if y < 4/5 then 480/1000 else 450/1000)
  else if k ≤ 8 then 470/1000 else if k ≤ 15 then 490/1000 else 515/1000

abbrev Checks (k : Nat) : Prop :=
  2 < beta k 3 ∧ 6*alpha k < xi k ∧
  gap k/(1-alpha k) < ((k : Rat)-1)/n k ∧
  cap k 3 < 1/20 ∧
  (if k ≤ 8 then True else (2/9/(1/3-7/6*cap k 3))^2 < height k) ∧
  cap k (height k) ≤ bmax k ∧
  2*alpha k*H k ≤ xi k ∧
  A k+E k*(1-4*A k)/6 = lam k*Cstar k ∧
  1-2*E k/3 = -1/(3*alpha k) ∧
  delta k 0 ≤ s₀ k ∧ s₀ k ≤ s₁ k ∧
  delta k (4/5) ≤ s₀ k+(s₁ k-s₀ k)*(4/5)

set_option maxHeartbeats 2000000 in
theorem all_checks : ∀ i : Fin 60, Checks (i.val+4) := by decide +kernel

/-- The ten parameters and the two endpoints are in thousandths. -/
structure Row where
  lo : Rat
  hi : Rat
  M : Rat
  B : Rat
  J : Rat
  l : Rat
  tau : Rat
  W : Rat
  C : Rat
  r : Rat
  U : Rat
  F : Rat

def row (lo hi M B J l tau W C r U F : Rat) : Row :=
  ⟨lo/1000,hi/1000,M/1000,B/1000,J/1000,l/1000,tau/1000,
   W/1000,C/1000,r/1000,U/1000,F/1000⟩

def group0 : List Row := [
  row 0 8 367 696 1112 (-281) 1291 603 (-1712) 1854 (-356) (-213),
  row 8 16 360 702 1117 (-332) 1378 608 (-1996) 1710 (-375) (-209),
  row 16 24 380 780 1173 (-426) 1578 596 (-3086) 1558 (-399) (-203),
  row 24 32 614 1498 1236 (-1005) 2180 260 (-13484) 1447 (-416) (-197),
  row 32 43 700 1861 1714 (-919) 2075 309 (-15723) 1355 (-457) (-195)]

def group1 : List Row := [
  row 0 6 362 684 1094 (-270) 1192 596 (-1390) 1900 (-340) (-212),
  row 6 10 304 607 1022 (-362) 1249 613 (-1256) 1663 (-369) (-204),
  row 10 13 269 566 994 (-396) 1311 636 (-1238) 1554 (-387) (-199),
  row 13 16 249 541 987 (-412) 1388 662 (-1313) 1478 (-401) (-195),
  row 16 19 245 537 992 (-415) 1432 674 (-1393) 1449 (-408) (-194),
  row 19 22 245 537 1005 (-416) 1499 691 (-1552) 1415 (-416) (-192),
  row 22 26 263 562 1052 (-419) 1641 712 (-2064) 1368 (-429) (-189),
  row 26 31 324 702 1176 (-502) 1909 685 (-3929) 1319 (-446) (-187),
  row 31 43 447 1208 1320 (-900) 2313 431 (-11359) 1297 (-456) (-183)]

def group2 : List Row := [
  row 0 5 338 633 1068 (-219) 1169 603 (-1166) 1935 (-350) (-207),
  row 5 9 287 566 1008 (-301) 1237 625 (-1085) 1662 (-381) (-200),
  row 9 13 264 537 997 (-327) 1320 653 (-1159) 1535 (-400) (-195),
  row 13 17 261 533 1003 (-332) 1371 668 (-1254) 1489 (-409) (-193),
  row 17 22 270 544 1039 (-334) 1494 695 (-1602) 1418 (-424) (-190),
  row 22 27 335 704 1184 (-432) 1798 671 (-3506) 1338 (-446) (-186),
  row 27 38 546 1268 1359 (-845) 2236 403 (-11685) 1321 (-448) (-182)]

def group3 : List Row := [
  row 0 6 313 586 1044 (-203) 1175 618 (-1029) 1815 (-368) (-200),
  row 6 10 281 542 1014 (-255) 1261 648 (-1063) 1601 (-394) (-194),
  row 10 15 277 536 1020 (-265) 1319 665 (-1168) 1534 (-405) (-192),
  row 15 21 285 545 1055 (-265) 1444 697 (-1497) 1445 (-421) (-188),
  row 21 26 372 793 1249 (-441) 1828 635 (-4270) 1340 (-450) (-185),
  row 26 35 470 1209 1437 (-682) 2353 478 (-11905) 1328 (-447) (-181)]

def group4 : List Row := [
  row 0 5 302 549 1029 (-140) 1143 620 (-861) 1848 (-382) (-195),
  row 5 9 279 520 1011 (-190) 1231 648 (-941) 1619 (-409) (-192),
  row 9 13 272 504 1008 (-194) 1277 669 (-977) 1547 (-418) (-190),
  row 13 18 269 476 1009 (-169) 1355 713 (-1032) 1456 (-431) (-185),
  row 18 24 309 498 1096 (-105) 1597 792 (-1702) 1344 (-454) (-181),
  row 24 33 482 1128 1417 (-606) 2151 501 (-9303) 1312 (-458) (-177)]

def group5 : List Row := [
  row 0 5 299 524 1019 (-108) 1147 628 (-803) 1809 (-401) (-192),
  row 5 10 289 499 1014 (-115) 1214 660 (-855) 1626 (-421) (-188),
  row 10 14 286 470 1012 (-89) 1280 703 (-885) 1514 (-435) (-185),
  row 14 20 306 429 1030 8 1428 798 (-1024) 1382 (-453) (-179),
  row 20 30 430 1032 1337 (-578) 1892 502 (-6345) 1295 (-477) (-177)]

def rows (k : Nat) (y : Rat) :=
  if k = 4 then (if y < 4/5 then group0 else group1)
  else if k = 5 then group2 else if k ≤ 8 then group3
  else if k ≤ 15 then group4 else group5

def adjacent (top : Rat) : Rat → List Row → Bool
  | low, [] => decide (low = top)
  | low, v :: vs => decide (low = v.lo ∧ v.lo < v.hi) && adjacent top v.hi vs

def moment (N j : Rat) : Rat × Rat × Rat :=
  let a := j/N
  let b := a*(j-1)/(N-1)
  let c := b*(j-2)/(N-2)
  let d := c*(j-3)/(N-3)
  (a-3*b+2*c, a-7*b+12*c-6*d, 3*(b-2*c+d))

/-- Sign checks, preceding polynomial expansion. -/
def signs (k G : Rat) (v : Row) : Bool :=
  let N := n k
  let (h3,h4,h22) := moment N k
  let (s3,s4,s22) := moment N (k+1)
  let q := -2*v.M/(1+v.M*v.M)
  let sig := (1-v.M*v.M)/(1+v.M*v.M)
  let R := (1-q)*(v.l+2*v.B*v.tau)+sig*v.J
  let A2 := 3/5*(1-q)*v.B
  let A1 := R*k/(k+1)-2*v.tau*A2
  let z2 := A2*(1/9-2*k/(9*k-3)*(1/(k+1)+1/(3*k)))
  let z1 := -A1/3
  let poly := v.r^2-v.U*v.r+v.F
  let h := (z1-2*v.r*z2)/(2*poly*(v.U-2*v.r))
  let L := z2*v.r^2-z1*v.r-h*poly^2
  let quartic := v.B^2*h4+2*gamma k*h*s4
  let cubic := 2*v.B*(1+(k-1)/(3*k)+v.l)*h3+4*gamma k*h*v.U*s3+
    2*(G-1/(N*G))*quartic
  decide (0 < R ∧ 0 < A2 ∧ 0 < h ∧ h*v.F^2+L > h*v.r^2*(v.U-v.r)^2 ∧
    quartic < 0 ∧ 0 < cubic ∧ 0 < 2*gamma k*h*s22+v.B^2*h22)

def verified (k : Nat) (y : Rat) : Bool :=
  adjacent (bmax k) 0 (rows k y) && (rows k y).all (signs k (g k y))

set_option maxHeartbeats 10000000 in
theorem all_rows : ∀ i : Fin 60, verified (i.val+4) 0 = true := by decide +kernel

theorem second_row : verified 4 (4/5) = true := by decide +kernel

end EK.Finite
