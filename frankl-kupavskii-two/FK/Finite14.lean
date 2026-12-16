module
public import FK.FiniteData14
public import FK.FiniteCheck
@[expose] public section
namespace FK.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Row14

private def y0 : ℕ := bit x14
private def o0 : ℕ := padding (Nat.choose 14 4) ||| remove 14 4 P14 mask14 (bit x14) [646412304986, 512190480890]
private def y1 : ℕ := y0 ||| bit 153
private def o1 : ℕ := o0 ||| remove 14 4 P14 mask14 (y0 ||| bit 153) [639969656985, 1005038928025]
private def y2 : ℕ := y1 ||| bit 561
private def o2 : ℕ := o1 ||| remove 14 4 P14 mask14 (y1 ||| bit 561) [469239497265, 1041546150449, 462787740209, 279191257649]
private def y3 : ℕ := y2 ||| bit 367
private def o3 : ℕ := o2 ||| remove 14 4 P14 mask14 (y2 ||| bit 367) [646412304751, 1016850088303, 851482280303, 233020359023, 865447936367]
private def c3 : Charges := (.join (.join (.join (.join (.join (.join (.pair 767748833340) (.pair 790298099773)) (.join (.pair 795666972734) (.pair 811773591615))) (.join (.join (.pair 773117706304) (.pair 602392559681)) (.join (.pair 394089201776) (.join (.pair 394089398385) (.pair 394090086514))))) (.join (.join (.join (.pair 602397835379) (.pair 602393247860)) (.join (.pair 638895882400) (.join (.pair 661445148833) (.pair 666814021794)))) (.join (.join (.pair 682920640675) (.pair 644264755364)) (.join (.pair 602383220901) (.join (.pair 394082615483) (.pair 394086547644)))))) (.join (.join (.join (.join (.pair 394082549949) (.pair 394086482110)) (.join (.pair 394086514879) (.pair 394086580416))) (.join (.join (.pair 394082517185) (.pair 394086449346)) (.join (.pair 394086613187) (.join (.pair 602388627652) (.pair 602389315781))))) (.join (.join (.join (.pair 602383909062) (.pair 602383941831)) (.join (.pair 602384105672) (.join (.pair 602384597193) (.pair 620641714378)))) (.join (.join (.pair 749494665419) (.pair 616346616012)) (.join (.pair 745199567053) (.join (.pair 615272841422) (.pair 744125792463))))))) (.join (.join (.join (.join (.join (.pair 748420890832) (.pair 752715989201)) (.join (.pair 753789763794) (.pair 755937312979))) (.join (.join (.pair 757011087572) (.pair 758084862165)) (.join (.pair 754863538390) (.join (.pair 610977743063) (.pair 739830694104))))) (.join (.join (.join (.pair 750568440028) (.pair 751642214630)) (.join (.pair 746273341671) (.join (.pair 747347116264) (.pair 619567939817)))) (.join (.join (.pair 623863038186) (.pair 624936812779)) (.join (.pair 740904468716) (.join (.pair 741978243309) (.pair 627084361969)))))) (.join (.join (.join (.join (.pair 604535095547) (.pair 733388046588)) (.join (.pair 734461821184) (.pair 735535595786))) (.join (.join (.pair 164308418891) (.pair 602383253884)) (.join (.pair 602383417725) (.join (.pair 164301832594) (.pair 164301898131))))) (.join (.join (.join (.pair 164301930900) (.pair 164301734300)) (.join (.pair 443478540701) (.join (.pair 628158136742) (.pair 629231911335)))) (.join (.join (.pair 626010587560) (.pair 621715489193)) (.join (.pair 622789263786) (.join (.pair 617420390827) (.pair 618494165420))))))))
private theorem p3 : Result 14 4 P14 x14 mask14 455 y3 o3 :=
  leaf c3 (by decide +kernel)

private def y4 : ℕ := y2
private def o4 : ℕ := o2 ||| cone P14 mask14 367 14
private def c4 : Charges := (.join (.join (.join (.join (.join (.pair 767748833340) (.pair 857945899069)) (.join (.pair 880495165502) (.pair 940626542655))) (.join (.join (.pair 945995415616) (.pair 962102034497)) (.join (.pair 999684145267) (.pair 885864038516)))) (.join (.join (.join (.pair 901970657397) (.pair 863314772086)) (.join (.pair 790298099831) (.pair 795666972792))) (.join (.join (.pair 638895882400) (.pair 811773591713)) (.join (.pair 773117706402) (.pair 661445148835))))) (.join (.join (.join (.join (.pair 666814021796) (.pair 682920640677)) (.join (.pair 644264755396) (.pair 602383220933))) (.join (.join (.pair 602388627654) (.pair 602392559815)) (.join (.pair 602395312328) (.pair 602396000457)))) (.join (.join (.join (.pair 608830193888) (.pair 737683144929)) (.join (.pair 743052017890) (.pair 614199066851))) (.join (.join (.pair 602381123812) (.pair 602386530533)) (.join (.pair 543328796917) (.join (.pair 602387710198) (.pair 602391642359)))))))
private theorem p4 : Result 14 4 P14 x14 mask14 455 y4 o4 :=
  leaf c4 (by decide +kernel)

private theorem p2 : Result 14 4 P14 x14 mask14 455 y2 o2 :=
  cut 367 [646412304751, 1016850088303, 851482280303, 233020359023, 865447936367] (by decide +kernel) p3 p4

private def y5 : ℕ := y1
private def o5 : ℕ := o1 ||| cone P14 mask14 561 14
private def y6 : ℕ := y5 ||| bit 457
private def o6 : ℕ := o5 ||| remove 14 4 P14 mask14 (y5 ||| bit 457) [610977743305, 275968229833, 594857984457, 549770789321]
private def c6 : Charges := (.join (.join (.join (.join (.join (.pair 490722033776) (.pair 490722263153)) (.join (.pair 490723180658) (.join (.pair 490725933171) (.pair 490725965940)))) (.join (.join (.pair 490726162549) (.pair 490726850678)) (.join (.pair 490728685687) (.join (.pair 490723213432) (.pair 490718101661))))) (.join (.join (.join (.pair 490723410078) (.pair 490724098207)) (.join (.pair 490722295968) (.join (.pair 490722492577) (.pair 490722066594)))) (.join (.join (.pair 490718331043) (.pair 490719248548)) (.join (.pair 490719281317) (.join (.pair 490717413547) (.pair 490717577388)))))) (.join (.join (.join (.join (.pair 490717610157) (.pair 490717741234)) (.join (.pair 490717446323) (.join (.pair 490716987576) (.pair 490717216953)))) (.join (.join (.pair 490717249722) (.pair 490717020349)) (.join (.pair 490716922049) (.join (.pair 490719477954) (.pair 490720166083))))) (.join (.join (.join (.pair 490718363844) (.pair 490718560453)) (.join (.pair 490718134470) (.join (.pair 490717151431) (.pair 490717184200)))) (.join (.join (.pair 490717380809) (.join (.pair 490716725460) (.pair 490716758229))) (.join (.pair 490716659933) (.join (.pair 490716954846) (.pair 490716692703)))))))
private theorem p6 : Result 14 4 P14 x14 mask14 455 y6 o6 :=
  leaf c6 (by decide +kernel)

private def y7 : ℕ := y5
private def o7 : ℕ := o5 ||| cone P14 mask14 457 14
private def y8 : ℕ := y7 ||| bit 523
private def o8 : ℕ := o7 ||| remove 14 4 P14 mask14 (y7 ||| bit 523) [473534595595, 1058726019595, 868662149643, 1058726576651]
private def y9 : ℕ := y8 ||| bit 389
private def o9 : ℕ := o8 ||| remove 14 4 P14 mask14 (y8 ||| bit 389) [668961571205, 662503719301, 289927430533, 1009330061701]
private def c9 : Charges := (.join (.join (.join (.join (.join (.pair 417709654131) (.join (.pair 417712406644) (.pair 417714241653))) (.join (.join (.pair 417705722016) (.pair 561581392061)) (.join (.pair 561581293760) (.pair 561581260993)))) (.join (.join (.pair 561581326530) (.join (.pair 561581359299) (.pair 561581228228))) (.join (.join (.pair 561581916357) (.pair 561582407878)) (.join (.pair 561580605655) (.pair 561580507352))))) (.join (.join (.join (.pair 561580474585) (.join (.pair 561580638426) (.pair 561580703963))) (.join (.join (.pair 561580376284) (.pair 561580343517)) (.join (.pair 561580736734) (.pair 561580769503)))) (.join (.join (.join (.pair 561580310752) (.pair 561580671201)) (.join (.pair 561580540130) (.pair 561580572899))) (.join (.join (.pair 561580409060) (.pair 561580441829)) (.join (.pair 417703428326) (.pair 417703461095)))))) (.join (.join (.join (.join (.pair 417703198952) (.join (.pair 417703166185) (.pair 417703297258))) (.join (.join (.pair 417703330027) (.pair 417703526636)) (.join (.pair 417703035117) (.pair 417703002350)))) (.join (.join (.pair 417703559407) (.join (.pair 417703592176) (.pair 417703493873))) (.join (.join (.pair 417703362802) (.pair 417703395571)) (.join (.pair 417703231732) (.pair 417702936821))))) (.join (.join (.join (.pair 417704116470) (.join (.pair 417708048631) (.pair 417708966136))) (.join (.join (.pair 417711718649) (.pair 417705033978)) (.join (.pair 417702838524) (.pair 417702805757)))) (.join (.join (.join (.pair 417703264510) (.pair 417703067903)) (.join (.pair 417703100672) (.pair 417702871297))) (.join (.join (.pair 417702904066) (.pair 417702740228)) (.join (.pair 417703919877) (.pair 417707852038)))))))
private theorem p9 : Result 14 4 P14 x14 mask14 455 y9 o9 :=
  leaf c9 (by decide +kernel)

private def y10 : ℕ := y8
private def o10 : ℕ := o8 ||| cone P14 mask14 389 14
private def c10 : Charges := (.join (.join (.join (.pair 601313771796) (.pair 730166722837)) (.join (.pair 760232411414) (.join (.pair 850429477143) (.pair 856872124696)))) (.join (.join (.pair 879421391129) (.join (.pair 939552768282) (.pair 766675058971))) (.join (.pair 789224325404) (.join (.pair 736609370397) (.pair 164308418891)))))
private theorem p10 : Result 14 4 P14 x14 mask14 455 y10 o10 :=
  leaf c10 (by decide +kernel)

private theorem p8 : Result 14 4 P14 x14 mask14 455 y8 o8 :=
  cut 389 [668961571205, 662503719301, 289927430533, 1009330061701] (by decide +kernel) p9 p10

private def y11 : ℕ := y7
private def o11 : ℕ := o7 ||| cone P14 mask14 523 14
private def y12 : ℕ := y11 ||| bit 271
private def o12 : ℕ := o11 ||| remove 14 4 P14 mask14 (y11 ||| bit 271) [602387546383, 484274143503]
private def c12 : Charges := (.join (.join (.join (.join (.pair 543328108820) (.join (.pair 291006120249) (.pair 291006153018))) (.join (.join (.pair 291006054715) (.pair 291006087484)) (.join (.pair 291006185789) (.pair 291006218558)))) (.join (.join (.pair 291006251327) (.join (.pair 291006021953) (.pair 291002188134))) (.join (.join (.pair 291002220903) (.pair 291002122600)) (.join (.pair 291002155369) (.pair 291002253674))))) (.join (.join (.join (.pair 291002286443) (.join (.pair 291002319212) (.pair 291002089838))) (.join (.join (.pair 291001008522) (.pair 291001041291)) (.join (.pair 291000942988) (.pair 291000975757)))) (.join (.join (.join (.pair 291001074062) (.pair 291001106831)) (.join (.pair 291001139600) (.pair 291000910226))) (.join (.join (.pair 291000746406) (.pair 291000779175)) (.join (.pair 291000680872) (.pair 291000713641))))))
private theorem p12 : Result 14 4 P14 x14 mask14 455 y12 o12 :=
  leaf c12 (by decide +kernel)

private def y13 : ℕ := y11
private def o13 : ℕ := o11 ||| cone P14 mask14 271 14
private def y14 : ℕ := y13 ||| bit 403
private def o14 : ℕ := o13 ||| remove 14 4 P14 mask14 (y13 ||| bit 403) [646412304787, 1016850088339, 632438948243, 646405783955]
private def c14 : Charges := (.join (.join (.join (.join (.pair 432734994668) (.pair 432736174317)) (.join (.pair 432734929134) (.join (.pair 432736108783) (.pair 432740040944)))) (.join (.join (.pair 432740106481) (.join (.pair 432734896370) (.pair 432736076019))) (.join (.pair 432740008180) (.join (.pair 543328796917) (.pair 432740073718))))) (.join (.join (.join (.pair 432740139255) (.pair 432740172024)) (.join (.pair 432736141561) (.join (.pair 432736207098) (.pair 432736239867)))) (.join (.join (.pair 432735027452) (.join (.pair 432734961917) (.pair 432735060222))) (.join (.pair 543328305412) (.join (.pair 543328207114) (.pair 543328174347))))))
private theorem p14 : Result 14 4 P14 x14 mask14 455 y14 o14 :=
  leaf c14 (by decide +kernel)

private def y15 : ℕ := y13
private def o15 : ℕ := o13 ||| cone P14 mask14 403 14
private def c15 : Charges := .nil
private theorem p15 : Result 14 4 P14 x14 mask14 455 y15 o15 :=
  leaf c15 (by decide +kernel)

private theorem p13 : Result 14 4 P14 x14 mask14 455 y13 o13 :=
  cut 403 [646412304787, 1016850088339, 632438948243, 646405783955] (by decide +kernel) p14 p15

private theorem p11 : Result 14 4 P14 x14 mask14 455 y11 o11 :=
  cut 271 [602387546383, 484274143503] (by decide +kernel) p12 p13

private theorem p7 : Result 14 4 P14 x14 mask14 455 y7 o7 :=
  cut 523 [473534595595, 1058726019595, 868662149643, 1058726576651] (by decide +kernel) p8 p11

private theorem p5 : Result 14 4 P14 x14 mask14 455 y5 o5 :=
  cut 457 [610977743305, 275968229833, 594857984457, 549770789321] (by decide +kernel) p6 p7

private theorem p1 : Result 14 4 P14 x14 mask14 455 y1 o1 :=
  cut 561 [469239497265, 1041546150449, 462787740209, 279191257649] (by decide +kernel) p2 p5

private def y16 : ℕ := y0
private def o16 : ℕ := o0 ||| cone P14 mask14 153 14
private def c16 : Charges := (.join (.join (.join (.join (.join (.join (.pair 886937813000) (.pair 947069190153)) (.join (.pair 963175809034) (.pair 1000757919762))) (.join (.join (.pair 1005053018131) (.pair 1015790764052)) (.join (.pair 796740747291) (.join (.pair 1037266255900) (.pair 967470907421))))) (.join (.join (.join (.pair 978208653347) (.pair 951364288548)) (.join (.pair 903044431909) (.join (.pair 774191480874) (.pair 864388546603)))) (.join (.join (.pair 907339530284) (.pair 918077276208)) (.join (.pair 891232911409) (.join (.pair 868683644978) (.pair 769896382515)))))) (.join (.join (.join (.join (.pair 860093448244) (.pair 768822607925)) (.join (.pair 859019673654) (.join (.pair 881568940087) (.pair 882642714680)))) (.join (.join (.pair 941700317241) (.pair 942774091834)) (.join (.pair 943847866427) (.join (.pair 767748833340) (.pair 857945899069))))) (.join (.join (.join (.pair 880495165502) (.pair 940626542655)) (.join (.pair 945995415616) (.join (.pair 962102034497) (.pair 812847366226)))) (.join (.join (.pair 817142464595) (.pair 827880210516)) (.join (.pair 801035845722) (.join (.pair 778486579297) (.pair 944921641066))))))) (.join (.join (.join (.join (.join (.pair 883716489323) (.pair 884790263916)) (.join (.pair 861167222893) (.join (.pair 862240997486) (.pair 792445649007)))) (.join (.join (.pair 791371874416) (.pair 793519423601)) (.join (.pair 794593198194) (.join (.pair 999684145267) (.pair 885864038516))))) (.join (.join (.join (.pair 901970657397) (.pair 863314772086)) (.join (.pair 790298099831) (.join (.pair 795666972792) (.pair 667887796351)))) (.join (.join (.pair 683994415232) (.pair 688289513601)) (.join (.pair 699027259527) (.join (.pair 672182894728) (.pair 645338529934)))))) (.join (.join (.join (.join (.pair 649633628303) (.pair 641043431575)) (.join (.pair 770970157208) (.join (.pair 772043931804) (.pair 663592698043)))) (.join (.join (.pair 664666472636) (.pair 665740247232)) (.join (.pair 615272841422) (.join (.pair 744125792463) (.pair 748420890832))))) (.join (.join (.join (.pair 619567939796) (.pair 610977743063)) (.join (.pair 739830694104) (.join (.pair 740904468700) (.pair 543329288425)))) (.join (.join (.pair 741978243308) (.pair 642117206253)) (.join (.pair 643190980849) (.join (.pair 604535095547) (.pair 733388046588))))))))
private theorem p16 : Result 14 4 P14 x14 mask14 455 y16 o16 :=
  leaf c16 (by decide +kernel)

private theorem p0 : Result 14 4 P14 x14 mask14 455 y0 o0 :=
  cut 153 [639969656985, 1005038928025] (by decide +kernel) p1 p16

end Row14

theorem bound14 {F : Finset ℕ} (h : Context 14 4 P14 x14 mask14 F) : F.card ≤ 455 :=
  start [646412304986, 512190480890] (by decide) (by decide) (by decide +kernel) Row14.p0 h

end FK.Finite
