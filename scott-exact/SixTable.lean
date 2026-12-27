module

public import SixRun
public import SixPrice0
public import SixPrice1
public import SixPrice2
public import SixPrice3
public import SixPrice4
public import SixPrice5
public import SixPrice6

@[expose] public section

-- Proposed by six.py. A cut records v, eta and the suffix bound.
namespace TwoColours.Six
open Reduced
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private def mesh0 : Mesh :=
  (.split (node 750000 219386317 9385620875)
    (.split (node 375000 219386317 10162042762)
    (.split (node 125000 219386317 10696796910)
    .leaf (.split (node 250000 219386317 10427705880)
    .leaf .leaf)) (.split (node 500000 219386317 9899807555)
    .leaf (.split (node 625000 219386317 9641000259)
    .leaf .leaf))) (.split (node 1080000 219386317 8727889727)
    (.split (node 875000 219386317 9133669401)
    .leaf (.split (node 1000000 219386317 8885145839)
    .leaf .leaf)) (.split (node 1160000 219386317 8572037687)
    .leaf (.split (node 1240000 219386317 8417589720)
    .leaf .leaf))))

private theorem part0 : Part (node 0 219386317 10969315850) (node 1320000 219386317 779595310) := by
  apply Mesh.sound (R := (Fr.frac 5 1)) (tree := mesh0) (by decide +kernel)
  intro v hv hv0
  have hw := hv.2
  norm_num [node,Fr.frac] at hw ⊢
  exact outer ⟨hv0,by linarith⟩ (by linarith)

private def mesh1 : Mesh :=
  (.split (node 2133333 219386317 640340987)
    (.split (node 1866667 219386317 684489634)
    (.split (node 1640000 219386317 723173199)
    (.split (node 1480000 219386317 751119362)
    (.split (node 1400000 219386317 765291113)
    .leaf .leaf) (.split (node 1560000 219386317 737080057)
    .leaf .leaf)) (.split (node 1800000 219386317 695756821)
    (.split (node 1720000 219386317 709398787)
    .leaf .leaf) (.split (node 1833333 219386317 690111814)
    .leaf .leaf))) (.split (node 2000000 219386317 662231358)
    (.split (node 1933333 219386317 673314591)
    (.split (node 1900000 219386317 678890616)
    .leaf .leaf) (.split (node 1966667 219386317 667761394)
    .leaf .leaf)) (.split (node 2066667 219386317 651240102)
    (.split (node 2033333 219386317 656724315)
    .leaf .leaf) (.split (node 2100000 219386317 645779048)
    .leaf .leaf)))) (.split (node 2380769 218116103 597214360)
    (.split (node 2266667 219386317 618818360)
    (.split (node 2200000 219386317 629533685)
    (.split (node 2166667 219386317 634925758)
    .leaf .leaf) (.split (node 2233333 219386317 624164606)
    .leaf .leaf)) (.split (node 2326923 218985225 608098815)
    (.split (node 2300000 219386317 613495269)
    .leaf .leaf) (.split (node 2353846 218561781 602671331)
    .leaf .leaf))) (.split (node 2488462 216113095 575120768)
    (.split (node 2434615 217158474 586217906)
    (.split (node 2407692 217648300 591729397)
    .leaf .leaf) (.split (node 2461538 216646717 580681303)
    .leaf .leaf)) (.split (node 2542308 214980659 563934295)
    (.split (node 2515385 215557725 569538062)
    .leaf .leaf) (.split (node 2569231 214381959 558310746)
    .leaf .leaf)))))

private theorem part1 : Part (node 1320000 219386317 779595310) (node 2596154 213761683 440141860) := by
  apply Mesh.sound (R := (Fr.frac 1012861575 2147483648)) (tree := mesh1) (by decide +kernel)
  exact band_ok (a := (Fr.frac 621 4096)) (b := (Fr.frac 1437 4096)) (f := (Fr.frac 115051 524288))
    (K := (Fr.frac 2475 4096)) (by decide +kernel) price0

private def mesh2 : Mesh :=
  (.split (node 2838462 207214224 399190526)
    (.split (node 2703846 211065699 422040088)
    (.split (node 2650000 212456591 431114815)
    (.split (node 2623077 213119879 435634756)
    .leaf .leaf) (.split (node 2676923 211771854 426582957)
    .leaf .leaf)) (.split (node 2757692 209589221 412924817)
    (.split (node 2730769 210338149 417487088)
    .leaf .leaf) (.split (node 2784615 208818927 408354117)
    .leaf (.split (node 2811538 208027272 403775810)
    .leaf .leaf)))) (.split (node 2946154 203748328 380797477)
    (.split (node 2892308 205524074 390003012)
    (.split (node 2865385 206379839 394599395)
    .leaf .leaf) (.split (node 2919231 204646911 385402127)
    .leaf .leaf)) (.split (node 3000000 201886778 371579732)
    (.split (node 2973077 202828295 376189777)
    .leaf .leaf) (.split (node 3020000 201173433 368154008)
    .leaf (.split (node 3040000 200448193 364727647)
    .leaf .leaf)))))

private theorem part2 : Part (node 2596154 213761683 440141860) (node 3060000 199711037 339964839) := by
  apply Mesh.sound (R := (Fr.frac 1613273207 4294967296)) (tree := mesh2) (by decide +kernel)
  exact band_ok (a := (Fr.frac 1435 4096)) (b := (Fr.frac 1807 4096)) (f := (Fr.frac 91891 524288))
    (K := (Fr.frac 3731 8192)) (by decide +kernel) price1

private def mesh3 : Mesh :=
  (.split (node 3180000 195036577 320625316)
    (.split (node 3120000 197427857 330292188)
    (.split (node 3080000 198961945 336740383)
    .leaf (.split (node 3100000 198200893 333516084)
    .leaf .leaf)) (.split (node 3140000 196642812 327068939)
    .leaf (.split (node 3160000 195845728 323846569)
    .leaf .leaf))) (.split (node 3240000 192536405 310970538)
    (.split (node 3200000 194215328 317405409)
    .leaf (.split (node 3220000 193381949 314187075)
    .leaf .leaf)) (.split (node 3260000 191678662 307756020)
    .leaf (.split (node 3280000 190808681 304543735)
    .leaf .leaf))))

private theorem part3 : Part (node 3060000 199711037 339964839) (node 3300000 189926425 299627086) := by
  apply Mesh.sound (R := (Fr.frac 379500947 1073741824)) (tree := mesh3) (by decide +kernel)
  exact band_ok (a := (Fr.frac 1805 4096)) (b := (Fr.frac 1009 2048)) (f := (Fr.frac 159815 1048576))
    (K := (Fr.frac 427 1024)) (by decide +kernel) price2

private def mesh4 : Mesh :=
  (.split (node 3400000 185329545 283712586)
    (.split (node 3340000 188124923 293251920)
    (.split (node 3320000 189031853 296438077)
    .leaf .leaf) (.split (node 3360000 187205592 290068819)
    .leaf (.split (node 3380000 186273815 286888975)
    .leaf .leaf))) (.split (node 3440000 183403335 277370953)
    (.split (node 3420000 184372735 280539848)
    .leaf .leaf) (.split (node 3460000 182421294 274206093)
    .leaf (.split (node 3480000 181426559 271045453)
    .leaf .leaf))))

private theorem part4 : Part (node 3300000 189926425 299627086) (node 3500000 180419075 270441286) := by
  apply Mesh.sound (R := (Fr.frac 1509405513 4294967296)) (tree := mesh4) (by decide +kernel)
  exact band_ok (a := (Fr.frac 63 128)) (b := (Fr.frac 1103 2048)) (f := (Fr.frac 139843 1048576))
    (K := (Fr.frac 1661 4096)) (by decide +kernel) price3

private def mesh5 : Mesh :=
  (.split (node 3560000 177319568 260910903)
    (.split (node 3520000 179398788 267259619)
    .leaf (.split (node 3540000 178365638 264082763)
    .leaf .leaf)) (.split (node 3580000 176260516 258546752)
    .leaf (.split (node 3600000 175188420 258546752)
    .leaf .leaf)))

private theorem part5 : Part (node 3500000 180419075 270441286) (node 3620000 174103217 258546752) := by
  apply Mesh.sound (R := (Fr.frac 380946245 1073741824)) (tree := mesh5) (by decide +kernel)
  exact band_ok (a := (Fr.frac 551 1024)) (b := (Fr.frac 2325 4096)) (f := (Fr.frac 31965 262144))
    (K := (Fr.frac 1655 4096)) (by decide +kernel) price4

private def mesh6 : Mesh :=
  (.split (node 3680000 170768295 250737308)
    (.split (node 3640000 173004840 255307408)
    .leaf (.split (node 3660000 171893222 252074086)
    .leaf .leaf)) (.split (node 3700000 169629987 250737308)
    .leaf (.split (node 3720000 168478228 250737308)
    .leaf .leaf)))

private theorem part6 : Part (node 3620000 174103217 258546752) (node 3740000 167312941 250737308) := by
  apply Mesh.sound (R := (Fr.frac 97933395 268435456)) (tree := mesh6) (by decide +kernel)
  exact band_ok (a := (Fr.frac 2323 4096)) (b := (Fr.frac 153 256)) (f := (Fr.frac 115877 1048576))
    (K := (Fr.frac 105 256)) (by decide +kernel) price5

private def mesh7 : Mesh :=
  (.split (node 3810000 163126813 249004142)
    (.split (node 3780000 164941486 249004142)
    (.split (node 3760000 166134053 249004142)
    .leaf .leaf) (.split (node 3800000 163735160 249004142)
    .leaf .leaf)) (.split (node 3830000 161899698 249004142)
    (.split (node 3820000 162514995 249004142)
    .leaf .leaf) (.split (node 3840000 161280909 249004142)
    .leaf .leaf)))

private theorem part7 : Part (node 3740000 167312941 250737308) (node 3850000 160658619 249004142) := by
  apply Mesh.sound (R := (Fr.frac 821241001 2147483648)) (tree := mesh7) (by decide +kernel)
  exact band_ok (a := (Fr.frac 1223 2048)) (b := (Fr.frac 2565 4096)) (f := (Fr.frac 26223 262144))
    (K := (Fr.frac 3481 8192)) (by decide +kernel) price6

private def mesh8 : Mesh :=
  (.split (node 3900000 157494266 243458730)
    (.split (node 3870000 159403491 245454550)
    (.split (node 3860000 160032816 247228253)
    .leaf .leaf) (.split (node 3880000 158770631 243683052)
    .leaf (.split (node 3890000 158134227 243458730)
    .leaf .leaf))) (.split (node 3920000 156203632 243458730)
    (.split (node 3910000 156850738 243458730)
    .leaf .leaf) (.split (node 3930000 155552934 243458730)
    .leaf (.split (node 3940000 154898635 243458730)
    .leaf .leaf))))

private theorem part8 : Part (node 3850000 160658619 249004142) (node 3950000 154240722 243458730) := by
  apply Mesh.sound (R := (Fr.frac 1759997985 4294967296)) (tree := mesh8) (by decide +kernel)
  exact band_ok (a := (Fr.frac 2563 4096)) (b := (Fr.frac 2675 4096)) (f := (Fr.frac 47453 524288))
    (K := (Fr.frac 3691 8192)) (by decide +kernel) price7

private def mesh9 : Mesh :=
  (.split (node 4000000 150896533 234259556)
    (.split (node 3970000 152914008 239771438)
    (.split (node 3960000 153579184 241613828)
    .leaf .leaf) (.split (node 3980000 152245182 237931582)
    .leaf (.split (node 3990000 151572695 236094282)
    .leaf .leaf))) (.split (node 4020000 149533137 233316195)
    (.split (node 4010000 150216685 233316195)
    .leaf .leaf) (.split (node 4030000 148845877 233316195)
    .leaf (.split (node 4040000 148154893 233316195)
    .leaf .leaf))))

private theorem part9 : Part (node 3950000 154240722 243458730) (node 4050000 147460171 233316195) := by
  apply Mesh.sound (R := (Fr.frac 115759177 268435456)) (tree := mesh9) (by decide +kernel)
  exact band_ok (a := (Fr.frac 2673 4096)) (b := (Fr.frac 2789 4096)) (f := (Fr.frac 10615 131072))
    (K := (Fr.frac 961 2048)) (by decide +kernel) price8

private def mesh10 : Mesh :=
  (.split (node 4100000 143930034 229921701)
    (.split (node 4070000 146059462 229921701)
    (.split (node 4060000 146761698 231431163)
    .leaf .leaf) (.split (node 4080000 145353448 229921701)
    .leaf (.split (node 4090000 144643643 229921701)
    .leaf .leaf))) (.split (node 4120000 142491348 229921701)
    (.split (node 4110000 143212607 229921701)
    .leaf .leaf) (.split (node 4130000 141766243 229921701)
    .leaf (.split (node 4140000 141037279 229921701)
    .leaf .leaf))))

private theorem part10 : Part (node 4050000 147460171 233316195) (node 4150000 140304440 229921701) := by
  apply Mesh.sound (R := (Fr.frac 1919535203 4294967296)) (tree := mesh10) (by decide +kernel)
  exact band_ok (a := (Fr.frac 2787 4096)) (b := (Fr.frac 1453 2048)) (f := (Fr.frac 37467 524288))
    (K := (Fr.frac 3943 8192)) (by decide +kernel) price9

private def mesh11 : Mesh :=
  (.split (node 4190000 137334055 229921701)
    (.split (node 4170000 138827083 229921701)
    (.split (node 4160000 139567713 229921701)
    .leaf .leaf) (.split (node 4180000 138082535 229921701)
    .leaf .leaf)) (.split (node 4210000 135825238 229921701)
    (.split (node 4200000 136581627 229921701)
    .leaf .leaf) (.split (node 4220000 135064871 229921701)
    .leaf .leaf)))

private theorem part11 : Part (node 4150000 140304440 229921701) (node 4230000 134300511 229921701) := by
  apply Mesh.sound (R := (Fr.frac 4033521779 8589934592)) (tree := mesh11) (by decide +kernel)
  exact band_ok (a := (Fr.frac 363 512)) (b := (Fr.frac 3003 4096)) (f := (Fr.frac 66945 1048576))
    (K := (Fr.frac 4109 8192)) (by decide +kernel) price10

private def mesh12 : Mesh :=
  (.split (node 4270000 131202835 229921701)
    (.split (node 4250000 132759752 229921701)
    (.split (node 4240000 133532144 229921701)
    .leaf .leaf) (.split (node 4260000 131983321 229921701)
    .leaf .leaf)) (.split (node 4290000 129629632 229921701)
    (.split (node 4280000 130418277 229921701)
    .leaf .leaf) (.split (node 4300000 128836883 229921701)
    .leaf .leaf)))

private theorem part12 : Part (node 4230000 134300511 229921701) (node 4310000 128040014 229921701) := by
  apply Mesh.sound (R := (Fr.frac 1060130425 2147483648)) (tree := mesh12) (by decide +kernel)
  exact band_ok (a := (Fr.frac 3001 4096)) (b := (Fr.frac 3103 4096)) (f := (Fr.frac 14739 262144))
    (K := (Fr.frac 4285 8192)) (by decide +kernel) price11

private def mesh13 : Mesh :=
  (.split (node 4360000 123993279 229921701)
    (.split (node 4330000 126433848 229921701)
    (.split (node 4320000 127239008 229921701)
    .leaf .leaf) (.split (node 4340000 125624519 229921701)
    .leaf (.split (node 4350000 124811001 229921701)
    .leaf .leaf))) (.split (node 4380000 122345152 229921701)
    (.split (node 4370000 123171335 229921701)
    .leaf .leaf) (.split (node 4390000 121514711 229921701)
    .leaf (.split (node 4400000 120679996 229921701)
    .leaf .leaf))))

private theorem part13 : Part (node 4310000 128040014 229921701) (node 4406667 120121107 229921701) := by
  apply Mesh.sound (R := (Fr.frac 4503723411 8589934592)) (tree := mesh13) (by decide +kernel)
  exact band_ok (a := (Fr.frac 3101 4096)) (b := (Fr.frac 807 1024)) (f := (Fr.frac 49303 1048576))
    (K := (Fr.frac 4507 8192)) (by decide +kernel) price12

private def mesh14 : Mesh :=
  (.split (node 4446667 116727572 229921701)
    (.split (node 4426667 118433023 229921701)
    (.split (node 4413333 119560389 229921701)
    .leaf (.split (node 4420000 118997668 229921701)
    .leaf .leaf)) (.split (node 4433333 117866533 229921701)
    .leaf (.split (node 4440000 117298023 229921701)
    .leaf .leaf))) (.split (node 4466667 115004607 229921701)
    (.split (node 4453333 116155261 229921701)
    .leaf (.split (node 4460000 115580913 229921701)
    .leaf .leaf)) (.split (node 4473333 114426424 229921701)
    .leaf (.split (node 4480000 113846186 229921701)
    .leaf .leaf))))

private theorem part14 : Part (node 4406667 120121107 229921701) (node 4486667 113263974 229921701) := by
  apply Mesh.sound (R := (Fr.frac 1232385057 2147483648)) (tree := mesh14) (by decide +kernel)
  exact band_ok (a := (Fr.frac 1613 2048)) (b := (Fr.frac 1667 2048)) (f := (Fr.frac 20657 524288))
    (K := (Fr.frac 2447 4096)) (by decide +kernel) price13

private def mesh15 : Mesh :=
  (.split (node 4526667 109729088 229921701)
    (.split (node 4506667 111505520 229921701)
    (.split (node 4493333 112679869 229921701)
    .leaf (.split (node 4500000 112093690 229921701)
    .leaf .leaf)) (.split (node 4513333 110915440 229921701)
    .leaf (.split (node 4520000 110323269 229921701)
    .leaf .leaf))) (.split (node 4546667 107934518 229921701)
    (.split (node 4533333 109132981 229921701)
    .leaf (.split (node 4540000 108534763 229921701)
    .leaf .leaf)) (.split (node 4553333 107332329 229921701)
    .leaf (.split (node 4560000 106728011 229921701)
    .leaf .leaf))))

private theorem part15 : Part (node 4486667 113263974 229921701) (node 4566667 106121647 229921701) := by
  apply Mesh.sound (R := (Fr.frac 2689399899 4294967296)) (tree := mesh15) (by decide +kernel)
  exact band_ok (a := (Fr.frac 833 1024)) (b := (Fr.frac 3443 4096)) (f := (Fr.frac 33325 1048576))
    (K := (Fr.frac 2649 4096)) (by decide +kernel) price14

private def mesh16 : Mesh :=
  (.split (node 4606667 102440341 229921701)
    (.split (node 4586667 104290311 229921701)
    (.split (node 4573333 105513323 229921701)
    .leaf (.split (node 4580000 104902849 229921701)
    .leaf .leaf)) (.split (node 4593333 103675795 229921701)
    .leaf (.split (node 4600000 103059109 229921701)
    .leaf .leaf))) (.split (node 4626667 100571566 229921701)
    (.split (node 4613333 101819576 229921701)
    .leaf (.split (node 4620000 101196622 229921701)
    .leaf .leaf)) (.split (node 4633333 99944495 229921701)
    .leaf (.split (node 4640000 99315214 229921701)
    .leaf .leaf))))

private theorem part16 : Part (node 4566667 106121647 229921701) (node 4646667 98683811 229921701) := by
  apply Mesh.sound (R := (Fr.frac 5958320697 8589934592)) (tree := mesh16) (by decide +kernel)
  exact band_ok (a := (Fr.frac 3441 4096)) (b := (Fr.frac 889 1024)) (f := (Fr.frac 25337 1048576))
    (K := (Fr.frac 5823 8192)) (by decide +kernel) price15

private def mesh17 : Mesh :=
  (.split (node 4686667 94850654 229921701)
    (.split (node 4666667 96776901 229921701)
    (.split (node 4653333 98050375 229921701)
    .leaf (.split (node 4660000 97414709 229921701)
    .leaf .leaf)) (.split (node 4673333 96137040 229921701)
    .leaf (.split (node 4680000 95494928 229921701)
    .leaf .leaf))) (.split (node 4706667 92904887 229921701)
    (.split (node 4693333 94204308 229921701)
    .leaf (.split (node 4700000 93555689 229921701)
    .leaf .leaf)) (.split (node 4713333 92251994 229921701)
    .leaf (.split (node 4720000 91596806 229921701)
    .leaf .leaf))))

private theorem part17 : Part (node 4646667 98683811 229921701) (node 4726667 90939414 229921701) := by
  apply Mesh.sound (R := (Fr.frac 1678581377 2147483648)) (tree := mesh17) (by decide +kernel)
  exact band_ok (a := (Fr.frac 1777 2048)) (b := (Fr.frac 459 512)) (f := (Fr.frac 4337 262144))
    (K := (Fr.frac 6511 8192)) (by decide +kernel) price16

private def mesh18 : Mesh :=
  (.split (node 4766667 86948587 229921701)
    (.split (node 4746667 88954045 229921701)
    (.split (node 4733333 90279910 229921701)
    .leaf (.split (node 4740000 89618090 229921701)
    .leaf .leaf)) (.split (node 4753333 88287867 229921701)
    .leaf (.split (node 4760000 87619350 229921701)
    .leaf .leaf))) (.split (node 4786667 84922843 229921701)
    (.split (node 4773333 86275670 229921701)
    .leaf (.split (node 4780000 85600391 229921701)
    .leaf .leaf)) (.split (node 4793333 84243121 229921701)
    .leaf (.split (node 4800000 83561014 229921701)
    .leaf .leaf))))

private theorem part18 : Part (node 4726667 90939414 229921701) (node 4806667 82878735 229921701) := by
  apply Mesh.sound (R := (Fr.frac 3861169893 4294967296)) (tree := mesh18) (by decide +kernel)
  exact band_ok (a := (Fr.frac 1835 2048)) (b := (Fr.frac 237 256)) (f := (Fr.frac 4685 524288))
    (K := (Fr.frac 7431 8192)) (by decide +kernel) price17

private def mesh19 : Mesh :=
  (.split (node 4840000 79497159 229921701)
    (.split (node 4820000 81520160 229921701)
    (.split (node 4813333 82198514 229921701)
    .leaf .leaf) (.split (node 4826667 80843790 229921701)
    .leaf (.split (node 4833333 80169519 229921701)
    .leaf .leaf))) (.split (node 4853333 78158634 229921701)
    (.split (node 4846667 78826826 229921701)
    .leaf .leaf) (.split (node 4860000 77492398 229921701)
    .leaf (.split (node 4866667 76828233 229921701)
    .leaf .leaf))))

private theorem part19 : Part (node 4806667 82878735 229921701) (node 4873333 76166254 229921701) := by
  apply Mesh.sound (R := (Fr.frac 2208692517 2147483648)) (tree := mesh19) (by decide +kernel)
  exact band_ok (a := (Fr.frac 1895 2048)) (b := (Fr.frac 1947 2048)) (f := (Fr.frac 2015 524288))
    (K := (Fr.frac 4229 4096)) (by decide +kernel) price18

private def mesh20 : Mesh :=
  (.split (node 4900000 73539207 222160070)
    (.split (node 4886667 74848416 224769778)
    (.split (node 4880000 75506276 227336999)
    .leaf .leaf) (.split (node 4893333 74192787 222220394)
    .leaf .leaf)) (.split (node 4913333 72238655 222160070)
    (.split (node 4906667 72887793 222160070)
    .leaf .leaf) (.split (node 4920000 71591617 222160070)
    .leaf .leaf)))

private theorem part20 : Part (node 4873333 76166254 229921701) (node 4926667 70946793 222160070) := by
  apply Mesh.sound (R := (Fr.frac 9865906725 8589934592)) (tree := mesh20) (by decide +kernel)
  exact band_ok (a := (Fr.frac 973 1024)) (b := (Fr.frac 1989 2048)) (f := (Fr.frac 1351 1048576))
    (K := (Fr.frac 9421 8192)) (by decide +kernel) price19

private def mesh21 : Mesh :=
  (.split (node 4946667 69025862 215851126)
    (.split (node 4933333 70304294 219570036)
    .leaf (.split (node 4940000 69663946 216997935)
    .leaf .leaf)) (.split (node 4953333 68390153 215851126)
    .leaf (.split (node 4960000 67756648 215851126)
    .leaf .leaf)))

private theorem part21 : Part (node 4926667 70946793 222160070) (node 4966667 67125458 215851126) := by
  apply Mesh.sound (R := (Fr.frac 5225241381 4294967296)) (tree := mesh21) (by decide +kernel)
  exact band_ok (a := (Fr.frac 497 512)) (b := (Fr.frac 2021 2048)) (f := (Fr.frac 139 524288))
    (K := (Fr.frac 9969 8192)) (by decide +kernel) price20

private def mesh22 : Mesh :=
  (.split (node 4980000 65870190 211803927)
    (.split (node 4973333 66496696 213263252)
    .leaf .leaf) (.split (node 4986667 65246054 211803927)
    .leaf .leaf))

private theorem part22 : Part (node 4966667 67125458 215851126) (node 4993333 64624399 211803927) := by
  apply Mesh.sound (R := (Fr.frac 2725747317 2147483648)) (tree := mesh22) (by decide +kernel)
  exact band_ok (a := (Fr.frac 505 512)) (b := (Fr.frac 2043 2048)) (f := (Fr.frac 5 524288))
    (K := (Fr.frac 5199 4096)) (by decide +kernel) price21

private def mesh23 : Mesh :=
  (.split (node 5013333 62873426 206221311)
    (.split (node 5000000 64005057 209215749)
    .leaf (.split (node 5006667 63438596 206811507)
    .leaf .leaf)) (.split (node 5020000 62309388 206221311)
    .leaf (.split (node 5026667 61746580 206221311)
    .leaf .leaf)))

private theorem part23 : Part (node 4993333 64624399 211803927) (node 5033333 61185099 206221311) := by
  apply Mesh.sound (R := (Fr.frac 10711 8192)) (tree := mesh23) (by decide +kernel)
  exact band_ok (a := (Fr.frac 1021 1024)) (b := (Fr.frac 4151 4096)) (f := (Fr.frac 0 1))
    (K := (Fr.frac 10711 8192)) (by decide +kernel) price22

private def mesh24 : Mesh :=
  (.split (node 5073333 57842651 195657961)
    (.split (node 5053333 59508060 198956867)
    (.split (node 5040000 60624787 203784604)
    .leaf (.split (node 5046667 60065742 201363007)
    .leaf .leaf)) (.split (node 5060000 58951587 196565452)
    .leaf (.split (node 5066667 58396418 195657961)
    .leaf .leaf))) (.split (node 5093333 56189220 195657961)
    (.split (node 5080000 57290131 195657961)
    .leaf (.split (node 5086667 56738956 195657961)
    .leaf .leaf)) (.split (node 5100000 55640773 195657961)
    .leaf (.split (node 5106667 55093711 195657961)
    .leaf .leaf))))

private theorem part24 : Part (node 5033333 61185099 206221311) (node 5113333 54548128 195657961) := by
  apply Mesh.sound (R := (Fr.frac 1467093051 1073741824)) (tree := mesh24) (by decide +kernel)
  exact band_ok (a := (Fr.frac 4149 4096)) (b := (Fr.frac 2143 2048)) (f := (Fr.frac 139 524288))
    (K := (Fr.frac 2799 2048)) (by decide +kernel) price23

private def mesh25 : Mesh :=
  (.split (node 5326667 37915364 149644605)
    (.split (node 5220000 46019791 157940176)
    (.split (node 5166667 50235006 176275549)
    (.split (node 5140000 52379815 185835500)
    (.split (node 5126667 53461050 190713678)
    (.split (node 5120000 54003876 193177596)
    .leaf .leaf) (.split (node 5133333 52919746 188266563)
    .leaf .leaf)) (.split (node 5153333 51304454 181022940)
    (.split (node 5146667 51841353 183420845)
    .leaf .leaf) (.split (node 5160000 50768974 178641062)
    .leaf .leaf))) (.split (node 5193333 48114725 166977618)
    (.split (node 5180000 49171749 171593927)
    (.split (node 5173333 49702646 173926743)
    .leaf .leaf) (.split (node 5186667 48642411 169277443)
    .leaf .leaf)) (.split (node 5206667 47063977 162426171)
    (.split (node 5200000 47588549 164693750)
    .leaf .leaf) (.split (node 5213333 46541105 160175210)
    .leaf .leaf)))) (.split (node 5273333 41910395 149644605)
    (.split (node 5246667 43951303 149644605)
    (.split (node 5233333 44982215 153519181)
    (.split (node 5226667 45500130 155721395)
    .leaf .leaf) (.split (node 5240000 44465908 151332864)
    .leaf .leaf)) (.split (node 5260000 42927344 149644605)
    (.split (node 5253333 43438494 149644605)
    .leaf .leaf) (.split (node 5266667 42417946 149644605)
    .leaf .leaf))) (.split (node 5300000 39898009 149644605)
    (.split (node 5286667 40900519 149644605)
    (.split (node 5280000 41404554 149644605)
    .leaf .leaf) (.split (node 5293333 40398381 149644605)
    .leaf .leaf)) (.split (node 5313333 38902933 149644605)
    (.split (node 5306667 39399496 149644605)
    .leaf .leaf) (.split (node 5320000 38408192 149644605)
    .leaf .leaf))))) (.split (node 5433333 30306706 149644605)
    (.split (node 5380000 34044150 149644605)
    (.split (node 5353333 35963717 149644605)
    (.split (node 5340000 36935600 149644605)
    (.split (node 5333333 37424543 149644605)
    .leaf .leaf) (.split (node 5346667 36448627 149644605)
    .leaf .leaf)) (.split (node 5366667 34999800 149644605)
    (.split (node 5360000 35480744 149644605)
    .leaf .leaf) (.split (node 5373333 34520976 149644605)
    .leaf .leaf))) (.split (node 5406667 32158015 149644605)
    (.split (node 5393333 33096857 149644605)
    (.split (node 5386667 33569413 149644605)
    .leaf .leaf) (.split (node 5400000 32626360 149644605)
    .leaf .leaf)) (.split (node 5420000 31227931 149644605)
    (.split (node 5413333 31691911 149644605)
    .leaf .leaf) (.split (node 5426667 30766166 149644605)
    .leaf .leaf)))) (.split (node 5486667 26713784 149644605)
    (.split (node 5460000 28491462 149644605)
    (.split (node 5446667 29394445 149644605)
    (.split (node 5440000 29849435 149644605)
    .leaf .leaf) (.split (node 5453333 28941825 149644605)
    .leaf .leaf)) (.split (node 5473333 27597869 149644605)
    (.split (node 5466667 28043447 149644605)
    .leaf .leaf) (.split (node 5480000 27154618 149644605)
    .leaf .leaf))) (.split (node 5513333 24975223 149644605)
    (.split (node 5500000 25839527 149644605)
    (.split (node 5493333 26275456 149644605)
    .leaf .leaf) (.split (node 5506667 25406086 149644605)
    .leaf .leaf)) (.split (node 5526667 24121002 149644605)
    (.split (node 5520000 24546831 149644605)
    .leaf .leaf) (.split (node 5533333 23697822 149644605)
    .leaf (.split (node 5540000 23277191 149644605)
    .leaf .leaf)))))))

private theorem part25 : Part (node 5113333 54548128 195657961) (node 5546667 22859197 149644605) := by
  apply Mesh.sound (R := (Fr.frac 12902742707 8589934592)) (tree := mesh25) (by decide +kernel)
  exact band_ok (a := (Fr.frac 1071 1024)) (b := (Fr.frac 2551 2048)) (f := (Fr.frac 3227 1048576))
    (K := (Fr.frac 12343 8192)) (by decide +kernel) price24

private def mesh26 : Mesh :=
  (.split (node 5706667 13689493 89708693)
    (.split (node 5626667 18058799 114010201)
    (.split (node 5586667 20408191 131210219)
    (.split (node 5566667 21621358 140272788)
    (.split (node 5553333 22443928 146486578)
    .leaf (.split (node 5560000 22031285 143362486)
    .leaf .leaf)) (.split (node 5573333 21214233 137217908)
    .leaf (.split (node 5580000 20809814 134196902)
    .leaf .leaf))) (.split (node 5606667 19220422 122456239)
    (.split (node 5593333 20009449 128258262)
    .leaf (.split (node 5600000 19613497 125340130)
    .leaf .leaf)) (.split (node 5613333 18830310 119606989)
    .leaf (.split (node 5620000 18443074 116791513)
    .leaf .leaf)))) (.split (node 5666667 15817090 98039360)
    (.split (node 5646667 16924091 105871455)
    (.split (node 5633333 17677572 111263449)
    .leaf (.split (node 5640000 17299307 108550403)
    .leaf .leaf)) (.split (node 5653333 16552009 103226977)
    .leaf (.split (node 5660000 16182980 100616153)
    .leaf .leaf))) (.split (node 5686667 14738611 90513277)
    (.split (node 5673333 15454423 95496948)
    .leaf (.split (node 5680000 15094902 92988137)
    .leaf .leaf)) (.split (node 5693333 14385636 89708693)
    .leaf (.split (node 5700000 14035901 89708693)
    .leaf .leaf))))) (.split (node 5786667 9804275 89708693)
    (.split (node 5746667 11682816 89708693)
    (.split (node 5726667 12670598 89708693)
    (.split (node 5713333 13346494 89708693)
    .leaf (.split (node 5720000 13006834 89708693)
    .leaf .leaf)) (.split (node 5733333 12337869 89708693)
    .leaf (.split (node 5740000 12008580 89708693)
    .leaf .leaf))) (.split (node 5766667 10727061 89708693)
    (.split (node 5753333 11360658 89708693)
    .leaf (.split (node 5760000 11042045 89708693)
    .leaf .leaf)) (.split (node 5773333 10415786 89708693)
    .leaf (.split (node 5780000 10108163 89708693)
    .leaf .leaf)))) (.split (node 5826667 8061516 89708693)
    (.split (node 5806667 8915427 89708693)
    (.split (node 5793333 9504202 89708693)
    .leaf (.split (node 5800000 9207892 89708693)
    .leaf .leaf)) (.split (node 5813333 8626887 89708693)
    .leaf (.split (node 5820000 8342223 89708693)
    .leaf .leaf))) (.split (node 5846667 7243570 89708693)
    (.split (node 5833333 7784847 89708693)
    .leaf (.split (node 5840000 7512171 89708693)
    .leaf .leaf)) (.split (node 5853333 6979121 89708693)
    .leaf (.split (node 5860000 6718787 89708693)
    .leaf .leaf))))))

private theorem part26 : Part (node 5546667 22859197 149644605) (node 5866667 6462646 89708693) := by
  apply Mesh.sound (R := (Fr.frac 3544293039 1073741824)) (tree := mesh26) (by decide +kernel)
  exact band_ok (a := (Fr.frac 1275 1024)) (b := (Fr.frac 2907 2048)) (f := (Fr.frac 72993 1048576))
    (K := (Fr.frac 3633 1024)) (by decide +kernel) price25

private def mesh27 : Mesh :=
  (.split (node 6025253 1715711 22023508)
    (.split (node 5943839 3816798 51021464)
    (.split (node 5906263 5030076 68491676)
    (.split (node 5886667 5719835 78631147)
    (.split (node 5873333 6210778 85934633)
    .leaf (.split (node 5880000 5963148 82241949)
    .leaf .leaf)) (.split (node 5893333 5480918 75102718)
    .leaf (.split (node 5900000 5246366 71655523)
    .leaf .leaf))) (.split (node 5925051 4405133 59432877)
    (.split (node 5912525 4817778 65400396)
    .leaf (.split (node 5918788 4609440 62380643)
    .leaf .leaf)) (.split (node 5931313 4204925 56557498)
    .leaf (.split (node 5937576 4008790 53753553)
    .leaf .leaf)))) (.split (node 5981415 2754037 36135949)
    (.split (node 5962627 3266085 43256224)
    (.split (node 5950101 3629016 48361598)
    .leaf (.split (node 5956364 3445422 45773056)
    .leaf .leaf)) (.split (node 5968889 3091073 40811462)
    .leaf (.split (node 5975152 2920367 38437911)
    .leaf .leaf))) (.split (node 6000203 2281725 29659415)
    (.split (node 5987677 2592148 33905874)
    .leaf (.split (node 5993940 2434688 31746920)
    .leaf .leaf)) (.split (node 6012728 1989477 25698870)
    (.split (node 6006465 2133323 27643624)
    .leaf .leaf) (.split (node 6018991 1850251 23825408)
    .leaf .leaf))))) (.split (node 6100405 480776 5940256)
    (.split (node 6062829 1008735 12704835)
    (.split (node 6044041 1340456 17044313)
    (.split (node 6031516 1585856 20292539)
    .leaf (.split (node 6037779 1460750 18632738)
    .leaf .leaf)) (.split (node 6050304 1224980 15526720)
    .leaf (.split (node 6056567 1114386 14080172)
    .leaf .leaf))) (.split (node 6081617 721760 9003886)
    (.split (node 6069092 908039 11400231)
    .leaf (.split (node 6075355 812361 10166541)
    .leaf .leaf)) (.split (node 6087880 636255 7911866)
    .leaf (.split (node 6094143 555907 6890619)
    .leaf .leaf)))) (.split (node 6137981 141945 1720174)
    (.split (node 6119193 287065 3512754)
    (.split (node 6106668 410885 5060420)
    .leaf (.split (node 6112931 346295 4251225)
    .leaf .leaf)) (.split (node 6125456 233223 2844697)
    .leaf (.split (node 6131719 184831 2247162)
    .leaf .leaf))) (.split (node 6156769 46775 561346)
    (.split (node 6144244 104602 1263521)
    .leaf (.split (node 6150507 72860 877243)
    .leaf .leaf)) (.split (node 6169295 11764 140261)
    (.split (node 6163032 26391 315687)
    .leaf .leaf) (.split (node 6175557 2951 35070)
    .leaf .leaf))))))

private theorem part27 : Part (node 5866667 6462646 89708693) (node 6181820 0 0) := by
  apply Mesh.sound (R := (Fr.frac 65 8)) (tree := mesh27) (by decide +kernel)
  intro v hv hv0
  have hw := hv.2
  norm_num [node,Fr.frac] at hw ⊢
  exact outerRight ⟨hv0,by linarith⟩ (by linarith)

theorem weighted : Weighted 6 := by
  have cover := (Part.join (Part.join (Part.join (Part.join part0 (Part.join part1 part2)) (Part.join (Part.join part3 part4) (Part.join part5 part6))) (Part.join (Part.join part7 (Part.join part8 part9)) (Part.join (Part.join part10 part11) (Part.join part12 part13)))) (Part.join (Part.join (Part.join part14 (Part.join part15 part16)) (Part.join (Part.join part17 part18) (Part.join part19 part20))) (Part.join (Part.join part21 (Part.join part22 part23)) (Part.join (Part.join part24 part25) (Part.join part26 part27)))))
  apply complete (p := cover) <;> norm_num [Node.h,node,Fr.frac,early]

end TwoColours.Six
