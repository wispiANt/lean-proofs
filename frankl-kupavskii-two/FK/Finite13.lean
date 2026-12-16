module
public import FK.FiniteData13
public import FK.FiniteCheck
@[expose] public section
namespace FK.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Row13

private def y0 : ℕ := bit x13
private def o0 : ℕ := padding (Nat.choose 13 4) ||| remove 13 4 P13 mask13 (bit x13) [496083861966, 397296599425]
private def y1 : ℕ := y0 ||| bit 457
private def o1 : ℕ := o0 ||| remove 13 4 P13 mask13 (y0 ||| bit 457) [344681644489, 741968216521, 137453928905]
private def c1 : Charges := (.join (.join (.join (.join (.join (.join (.pair 661445148680) (.join (.pair 699027259401) (.pair 709765005329))) (.join (.pair 731240497170) (.join (.pair 601313771545) (.pair 734461820954)))) (.join (.join (.pair 740904468512) (.join (.pair 751642214433) (.pair 585207152678))) (.join (.pair 645338529831) (.join (.pair 712986329131) (.pair 719428976684))))) (.join (.join (.join (.pair 581985828909) (.join (.pair 642117206062) (.pair 580912054319))) (.join (.pair 641043431472) (.join (.pair 658223824945) (.pair 657150050354)))) (.join (.join (.pair 694732161075) (.join (.pair 579838279732) (.pair 639969656885))) (.join (.pair 656076275766) (.join (.pair 702248583230) (.pair 672182894655)))))) (.join (.join (.join (.join (.pair 675404218438) (.join (.pair 681846865991) (.pair 664666472525))) (.join (.pair 612051517518) (.join (.pair 648559853651) (.pair 615272841300)))) (.join (.join (.pair 621715488856) (.join (.pair 604535095385) (.pair 695805935706))) (.join (.pair 696879710299) (.join (.pair 659297599580) (.pair 643190980701))))) (.join (.join (.join (.pair 598092447838) (.join (.pair 597018673247) (.pair 599166222432))) (.join (.pair 693658386529) (.join (.pair 697953484898) (.pair 708691230819)))) (.join (.join (.pair 511116705898) (.join (.pair 521854451819) (.pair 525075775601))) (.join (.join (.pair 531518423154) (.pair 495010087031)) (.join (.pair 588428476536) (.pair 514338029692))))))) (.join (.join (.join (.join (.join (.pair 498231410813) (.join (.pair 491788763262) (.pair 583059603583))) (.join (.pair 507895382146) (.join (.pair 490711646349) (.pair 490715578510)))) (.join (.join (.pair 490709549203) (.join (.pair 490713481364) (.pair 490714398872))) (.join (.pair 490717151385) (.join (.pair 508969156762) (.pair 492862537883))))) (.join (.join (.join (.pair 490709319838) (.join (.pair 472460820648) (.pair 562657886377))) (.join (.pair 565879210157) (.join (.pair 475682144430) (.pair 469239496879)))) (.join (.join (.pair 559436562608) (.join (.pair 560510337203) (.pair 413402890428))) (.join (.pair 490717839549) (.join (.pair 470313271486) (.pair 490708893887)))))) (.join (.join (.join (.join (.pair 490712826050) (.join (.pair 463870623944) (.pair 554067689673))) (.join (.pair 576616956108) (.join (.pair 636748333266) (.pair 490720166115)))) (.join (.join (.pair 490722296036) (.join (.pair 490718331115) (.pair 490720493804))) (.join (.pair 490718658802) (.join (.pair 490719674616) (.pair 490719478015))))) (.join (.join (.join (.pair 490717643008) (.join (.pair 490716856577) (.pair 490717544706))) (.join (.pair 490716954883) (.join (.pair 490716823812) (.pair 490717511941)))) (.join (.join (.pair 595944898822) (.join (.pair 490719346951) (.pair 490719510792))) (.join (.join (.pair 490715906320) (.pair 490711974166)) (.join (.pair 490712006935) (.pair 490710466845))))))))
private theorem p1 : Result 13 4 P13 x13 mask13 365 y1 o1 :=
  leaf c1 (by decide +kernel)

private def y2 : ℕ := y0
private def o2 : ℕ := o0 ||| cone P13 mask13 457 13
private def y3 : ℕ := y2 ||| bit 166
private def o3 : ℕ := o2 ||| remove 13 4 P13 mask13 (y2 ||| bit 166) [473534595238, 754853118118]
private def y4 : ℕ := y3 ||| bit 435
private def o4 : ℕ := o3 ||| remove 13 4 P13 mask13 (y3 ||| bit 435) [367230910899, 744115700147, 319980503475, 195435266483]
private def y5 : ℕ := y4 ||| bit 284
private def o5 : ℕ := o4 ||| remove 13 4 P13 mask13 (y4 ||| bit 284) [495010087196, 751631892764, 521843966236, 188992815388, 671097946396]
private def c5 : Charges := (.join (.join (.join (.join (.join (.pair 467095289902) (.join (.pair 467095257135) (.pair 467097092144))) (.join (.join (.pair 467097124913) (.pair 467097157682)) (.join (.pair 467095322675) (.pair 579838279732)))) (.join (.join (.pair 639969656885) (.join (.pair 656076275766) (.pair 304962338903))) (.join (.join (.pair 304962830424) (.pair 304963977305)) (.join (.pair 304963846235) (.pair 304962175070))))) (.join (.join (.join (.pair 304962666591) (.join (.pair 304963813472) (.pair 595944898657))) (.join (.join (.pair 600239997026) (.pair 610977742947)) (.join (.pair 467088605311) (.pair 467088572544)))) (.join (.join (.pair 467092504705) (.join (.pair 467092537474) (.pair 467092570243))) (.join (.join (.pair 467088736388) (.pair 489641214085)) (.join (.pair 584133378182) (.pair 505747832967)))))) (.join (.join (.join (.join (.pair 304958570636) (.join (.pair 304957751447) (.pair 304958242968))) (.join (.join (.pair 467088769179) (.pair 467089227932)) (.join (.pair 467089260701) (.pair 467089293470)))) (.join (.join (.pair 467088801951) (.join (.pair 467088638112) (.pair 467088507041))) (.join (.join (.pair 467092439202) (.pair 467095191715)) (.join (.pair 467087294631) (.pair 472460820648))))) (.join (.join (.join (.pair 562657886377) (.join (.pair 304957194410) (.pair 304959946923))) (.join (.join (.pair 467091226796) (.pair 467087261869)) (.join (.pair 467091194030) (.pair 469239496879)))) (.join (.join (.pair 467091325115) (.join (.pair 467091292348) (.pair 467091357885))) (.join (.join (.pair 559436562622) (.pair 463870623944)) (.join (.pair 178258247936) (.pair 178258182401)))))))
private theorem p5 : Result 13 4 P13 x13 mask13 365 y5 o5 :=
  leaf c5 (by decide +kernel)

private def y6 : ℕ := y4
private def o6 : ℕ := o4 ||| cone P13 mask13 284 13
private def c6 : Charges := (.join (.join (.join (.join (.join (.pair 467095257135) (.pair 467097092144)) (.join (.pair 579838279732) (.join (.pair 639969656885) (.pair 656076275766)))) (.join (.join (.pair 693658386529) (.pair 697953484898)) (.join (.pair 708691230819) (.join (.pair 467089358961) (.pair 467089686642))))) (.join (.join (.join (.pair 467088867447) (.pair 467089784952)) (.join (.pair 467089981564) (.join (.pair 467089457277) (.pair 467088572544)))) (.join (.join (.pair 467092504705) (.join (.pair 467088736387) (.pair 467089227908))) (.join (.pair 489641214085) (.join (.pair 730166722694) (.pair 660371374215)))))) (.join (.join (.join (.join (.pair 467088965779) (.pair 671109120161)) (.join (.pair 644264755362) (.join (.pair 595944898723) (.pair 472460820648)))) (.join (.join (.pair 562657886377) (.join (.pair 565879210157) (.pair 475682144430))) (.join (.pair 468165722289) (.join (.pair 558362788018) (.pair 467086966964))))) (.join (.join (.join (.pair 467090899125) (.pair 467087261884)) (.join (.pair 467091194045) (.join (.pair 467086803135) (.pair 467086770368)))) (.join (.join (.pair 467090702529) (.join (.pair 467090735298) (.pair 467091620035))) (.join (.pair 467094372548) (.join (.pair 467091652809) (.pair 462796849354)))))))
private theorem p6 : Result 13 4 P13 x13 mask13 365 y6 o6 :=
  leaf c6 (by decide +kernel)

private theorem p4 : Result 13 4 P13 x13 mask13 365 y4 o4 :=
  cut 284 [495010087196, 751631892764, 521843966236, 188992815388, 671097946396] (by decide +kernel) p5 p6

private def y7 : ℕ := y3
private def o7 : ℕ := o3 ||| cone P13 mask13 435 13
private def y8 : ℕ := y7 ||| bit 320
private def o8 : ℕ := o7 ||| remove 13 4 P13 mask13 (y7 ||| bit 320) [491788763456, 735525765440, 439165845824, 486415532352]
private def y9 : ℕ := y8 ||| bit 180
private def o9 : ℕ := o8 ||| remove 13 4 P13 mask13 (y8 ||| bit 180) [468165722292, 731230798004, 429507215540]
private def y10 : ℕ := y9 ||| bit 394
private def o10 : ℕ := o9 ||| remove 13 4 P13 mask13 (y9 ||| bit 394) [386558853514, 405879849354, 209390141834, 382257987978, 762369606026]
private def c10 : Charges := (.join (.pair 423065911457) (.pair 423066239138))
private theorem p10 : Result 13 4 P13 x13 mask13 365 y10 o10 :=
  leaf c10 (by decide +kernel)

private def y11 : ℕ := y9
private def o11 : ℕ := o9 ||| cone P13 mask13 394 13
private def c11 : Charges := (.join (.join (.join (.join (.pair 413402890428) (.pair 413402693824)) (.join (.pair 413402628290) (.pair 413402595523))) (.join (.join (.pair 413402661060) (.pair 413402562757)) (.join (.pair 413402464456) (.pair 413402398921)))) (.join (.join (.join (.pair 413402366154) (.pair 413402497227)) (.join (.pair 413402300620) (.pair 413402267853))) (.join (.join (.pair 413402529998) (.pair 413402235087)) (.join (.pair 413402431696) (.join (.pair 413402333393) (.pair 413402169554))))))
private theorem p11 : Result 13 4 P13 x13 mask13 365 y11 o11 :=
  leaf c11 (by decide +kernel)

private theorem p9 : Result 13 4 P13 x13 mask13 365 y9 o9 :=
  cut 394 [386558853514, 405879849354, 209390141834, 382257987978, 762369606026] (by decide +kernel) p10 p11

private def y12 : ℕ := y8
private def o12 : ℕ := o8 ||| cone P13 mask13 180 13
private def c12 : Charges := (.join (.join (.join (.join (.join (.pair 343614914648) (.pair 343616749657)) (.join (.pair 343616782428) (.join (.pair 343614947421) (.pair 343614849119)))) (.join (.join (.pair 343616684128) (.join (.pair 343616716897) (.pair 343616880738))) (.join (.pair 343617372259) (.join (.pair 343612162172) (.pair 343612194941))))) (.join (.join (.join (.pair 343612096643) (.join (.pair 343618519172) (.pair 343614881925))) (.join (.pair 343615045766) (.join (.pair 343615537287) (.pair 343612129439)))) (.join (.join (.pair 343612293280) (.join (.pair 343612784801) (.pair 343610720424))) (.join (.pair 343610851497) (.join (.pair 343610622123) (.pair 343611539628)))))) (.join (.join (.join (.join (.pair 343610556589) (.pair 343611474094)) (.join (.pair 343614292143) (.join (.pair 343614324912) (.pair 343614226609)))) (.join (.join (.pair 343614259378) (.join (.pair 343611572403) (.pair 343610425530))) (.join (.pair 343611343035) (.join (.pair 413402890428) (.pair 343610359997))))) (.join (.join (.join (.pair 343614095550) (.join (.pair 343614128319) (.pair 413402693824))) (.join (.pair 343611277505) (.join (.pair 413402628290) (.pair 343611375816)))) (.join (.join (.pair 343610654921) (.join (.pair 462796849354) (.pair 413402366155))) (.join (.pair 413402300620) (.join (.pair 413402169554) (.pair 178258116870)))))))
private theorem p12 : Result 13 4 P13 x13 mask13 365 y12 o12 :=
  leaf c12 (by decide +kernel)

private theorem p8 : Result 13 4 P13 x13 mask13 365 y8 o8 :=
  cut 180 [468165722292, 731230798004, 429507215540] (by decide +kernel) p9 p12

private def y13 : ℕ := y7
private def o13 : ℕ := o7 ||| cone P13 mask13 320 13
private def y14 : ℕ := y13 ||| bit 431
private def o14 : ℕ := o13 ||| remove 13 4 P13 mask13 (y13 ||| bit 431) [367230910895, 752705634735, 394068689327, 216909971887]
private def c14 : Charges := (.join (.join (.join (.join (.join (.pair 462800388146) (.pair 462802223155)) (.join (.pair 462802714676) (.join (.pair 462803861557) (.pair 462800879670)))) (.join (.join (.pair 462794686577) (.join (.pair 462793867388) (.pair 462794358909))) (.join (.pair 462793801854) (.join (.pair 462794293375) (.pair 462793736320))))) (.join (.join (.join (.pair 462794227841) (.join (.pair 462794326146) (.pair 462793703555))) (.join (.pair 462797635716) (.join (.pair 462798127237) (.pair 462794195078)))) (.join (.join (.pair 462794260615) (.join (.pair 462793834650) (.pair 462793769116))) (.join (.pair 462792425642) (.join (.pair 462792327339) (.pair 462796259500)))))) (.join (.join (.join (.join (.pair 462792261805) (.join (.pair 462796193966) (.pair 462792196271))) (.join (.pair 462796128432) (.join (.pair 462792130737) (.pair 462796062898)))) (.join (.join (.pair 462796357811) (.join (.pair 462792097972) (.pair 462796030133))) (.join (.pair 462796947638) (.join (.pair 462799700151) (.pair 462796226744))))) (.join (.join (.join (.pair 462796423353) (.join (.pair 462796456122) (.pair 462796488891))) (.join (.pair 462796325052) (.join (.pair 462796390589) (.pair 462796292286)))) (.join (.join (.pair 462796161215) (.join (.pair 462796095680) (.pair 462793048257))) (.join (.pair 462793113794) (.join (.pair 462793015491) (.pair 462793179332)))))))
private theorem p14 : Result 13 4 P13 x13 mask13 365 y14 o14 :=
  leaf c14 (by decide +kernel)

private def y15 : ℕ := y13
private def o15 : ℕ := o13 ||| cone P13 mask13 431 13
private def y16 : ℕ := y15 ||| bit 314
private def o16 : ℕ := o15 ||| remove 13 4 P13 mask13 (y15 ||| bit 314) [499305185594, 747336925498, 448829522234, 537954943290]
private def c16 : Charges := (.join (.join (.join (.join (.join (.pair 337172463713) (.pair 337174298722)) (.join (.pair 337169711237) (.join (.pair 337168564391) (.pair 337168531624)))) (.join (.join (.pair 337168597161) (.join (.pair 337168171187) (.pair 337168138420))) (.join (.pair 337168302261) (.join (.pair 337168105654) (.pair 337169023159))))) (.join (.join (.join (.pair 337171775672) (.pair 337167974594)) (.join (.pair 337167941827) (.join (.pair 337168859332) (.pair 413402562757)))) (.join (.join (.pair 337167909062) (.join (.pair 337168826567) (.pair 337168892108))) (.join (.pair 337171611853) (.join (.pair 337171644622) (.pair 413402235087)))))) (.join (.join (.join (.join (.pair 337171579088) (.pair 337171677393)) (.join (.pair 413402169554) (.join (.pair 413402136787) (.pair 413402202324)))) (.join (.join (.pair 413402104021) (.join (.pair 337168924886) (.pair 337168269527))) (.join (.pair 460649300184) (.join (.pair 550846365913) (.pair 573395632346))))) (.join (.join (.join (.pair 633527009499) (.join (.pair 178258116870) (.pair 178258804999))) (.join (.pair 178260640008) (.join (.pair 317846880552) (.pair 318921310505)))) (.join (.join (.pair 319996199210) (.join (.pair 178255364395) (.pair 178259296556))) (.join (.pair 178254676284) (.join (.pair 178254643517) (.pair 178254709054)))))))
private theorem p16 : Result 13 4 P13 x13 mask13 365 y16 o16 :=
  leaf c16 (by decide +kernel)

private def y17 : ℕ := y15
private def o17 : ℕ := o15 ||| cone P13 mask13 314 13
private def y18 : ℕ := y17 ||| bit 128
private def o18 : ℕ := o17 ||| remove 13 4 P13 mask13 (y17 ||| bit 128) [490714988672, 734452023424]
private def y19 : ℕ := y18 ||| bit 252
private def o19 : ℕ := o18 ||| remove 13 4 P13 mask13 (y18 ||| bit 252) [586280927484, 741968216316, 563719897340, 634585612540]
private def c19 : Charges := (.join (.join (.join (.join (.pair 270602272899) (.pair 270600470684)) (.join (.pair 270600437919) (.pair 270599782577))) (.join (.join (.pair 270599749812) (.pair 270599651518)) (.join (.pair 270599684287) (.join (.pair 270599585984) (.pair 270599618753))))) (.join (.join (.join (.pair 270599553219) (.pair 461723074767)) (.join (.pair 484272341200) (.join (.pair 270599487699) (.pair 270599520468)))) (.join (.join (.pair 270599717077) (.pair 270600405206)) (.join (.pair 270602240215) (.join (.pair 460649300184) (.pair 483198566617))))))
private theorem p19 : Result 13 4 P13 x13 mask13 365 y19 o19 :=
  leaf c19 (by decide +kernel)

private def y20 : ℕ := y18
private def o20 : ℕ := o18 ||| cone P13 mask13 252 13
private def c20 : Charges := .nil
private theorem p20 : Result 13 4 P13 x13 mask13 365 y20 o20 :=
  leaf c20 (by decide +kernel)

private theorem p18 : Result 13 4 P13 x13 mask13 365 y18 o18 :=
  cut 252 [586280927484, 741968216316, 563719897340, 634585612540] (by decide +kernel) p19 p20

private def y21 : ℕ := y17
private def o21 : ℕ := o17 ||| cone P13 mask13 128 13
private def c21 : Charges := .nil
private theorem p21 : Result 13 4 P13 x13 mask13 365 y21 o21 :=
  leaf c21 (by decide +kernel)

private theorem p17 : Result 13 4 P13 x13 mask13 365 y17 o17 :=
  cut 128 [490714988672, 734452023424] (by decide +kernel) p18 p21

private theorem p15 : Result 13 4 P13 x13 mask13 365 y15 o15 :=
  cut 314 [499305185594, 747336925498, 448829522234, 537954943290] (by decide +kernel) p16 p17

private theorem p13 : Result 13 4 P13 x13 mask13 365 y13 o13 :=
  cut 431 [367230910895, 752705634735, 394068689327, 216909971887] (by decide +kernel) p14 p15

private theorem p7 : Result 13 4 P13 x13 mask13 365 y7 o7 :=
  cut 320 [491788763456, 735525765440, 439165845824, 486415532352] (by decide +kernel) p8 p13

private theorem p3 : Result 13 4 P13 x13 mask13 365 y3 o3 :=
  cut 435 [367230910899, 744115700147, 319980503475, 195435266483] (by decide +kernel) p4 p7

private def y22 : ℕ := y2
private def o22 : ℕ := o2 ||| cone P13 mask13 166 13
private def y23 : ℕ := y22 ||| bit 324
private def o23 : ℕ := o22 ||| remove 13 4 P13 mask13 (y22 ||| bit 324) [490714988868, 731230798148, 482120696132]
private def c23 : Charges := (.join (.join (.join (.pair 476755919012) (.pair 566952984741)) (.join (.pair 569100533930) (.pair 570174308537))) (.join (.join (.pair 571248083273) (.pair 568026759498)) (.join (.pair 478903468367) (.pair 479977242974))))
private theorem p23 : Result 13 4 P13 x13 mask13 365 y23 o23 :=
  leaf c23 (by decide +kernel)

private def y24 : ℕ := y22
private def o24 : ℕ := o22 ||| cone P13 mask13 324 13
private def y25 : ℕ := y24 ||| bit 75
private def o25 : ℕ := o24 ||| remove 13 4 P13 mask13 (y24 ||| bit 75) [602387546187]
private def y26 : ℕ := y25 ||| bit 283
private def o26 : ℕ := o25 ||| remove 13 4 P13 mask13 (y25 ||| bit 283) [496083861787, 752705634587, 673238581531, 673245397275]
private def c26 : Charges := (.join (.join (.pair 303888433247) (.join (.pair 303888924768) (.pair 303890071649))) (.join (.pair 303883845791) (.join (.pair 303886598304) (.pair 303887089825))))
private theorem p26 : Result 13 4 P13 x13 mask13 365 y26 o26 :=
  leaf c26 (by decide +kernel)

private def y27 : ℕ := y25
private def o27 : ℕ := o25 ||| cone P13 mask13 283 13
private def c27 : Charges := .nil
private theorem p27 : Result 13 4 P13 x13 mask13 365 y27 o27 :=
  leaf c27 (by decide +kernel)

private theorem p25 : Result 13 4 P13 x13 mask13 365 y25 o25 :=
  cut 283 [496083861787, 752705634587, 673238581531, 673245397275] (by decide +kernel) p26 p27

private def y28 : ℕ := y24
private def o28 : ℕ := o24 ||| cone P13 mask13 75 13
private def c28 : Charges := .nil
private theorem p28 : Result 13 4 P13 x13 mask13 365 y28 o28 :=
  leaf c28 (by decide +kernel)

private theorem p24 : Result 13 4 P13 x13 mask13 365 y24 o24 :=
  cut 75 [602387546187] (by decide +kernel) p25 p28

private theorem p22 : Result 13 4 P13 x13 mask13 365 y22 o22 :=
  cut 324 [490714988868, 731230798148, 482120696132] (by decide +kernel) p23 p24

private theorem p2 : Result 13 4 P13 x13 mask13 365 y2 o2 :=
  cut 166 [473534595238, 754853118118] (by decide +kernel) p3 p22

private theorem p0 : Result 13 4 P13 x13 mask13 365 y0 o0 :=
  cut 457 [344681644489, 741968216521, 137453928905] (by decide +kernel) p1 p2

end Row13

theorem bound13 {F : Finset ℕ} (h : Context 13 4 P13 x13 mask13 F) : F.card ≤ 365 :=
  start [496083861966, 397296599425] (by decide) (by decide) (by decide +kernel) Row13.p0 h

end FK.Finite
