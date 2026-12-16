module
public import FK.FiniteData15
public import FK.FiniteCheck
@[expose] public section
namespace FK.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Row15

private def y0 : ℕ := bit x15
private def o0 : ℕ := padding (Nat.choose 15 4) ||| remove 15 4 P15 mask15 (bit x15) [823585112831, 645338530442]
private def y1 : ℕ := y0 ||| bit 180
private def o1 : ℕ := o0 ||| remove 15 4 P15 mask15 (y0 ||| bit 180) [816068690100, 1336829870260]
private def y2 : ℕ := y1 ||| bit 717
private def o2 : ℕ := o1 ||| remove 15 4 P15 mask15 (y1 ||| bit 717) [587354702541, 1391590703821, 578752742093, 332883460813]
private def c2 : Charges := (.join (.join (.join (.join (.join (.join (.pair 769903132736) (.join (.pair 769907064897) (.pair 769907982402))) (.join (.pair 769910734915) (.join (.pair 769904050244) (.pair 769890517177)))) (.join (.join (.pair 769897726138) (.join (.pair 769898643643) (.pair 769891434684))) (.join (.pair 790298099956) (.join (.pair 967470907637) (.pair 784929226998))))) (.join (.join (.join (.pair 962102034679) (.join (.pair 783855452408) (.pair 961028260089))) (.join (.pair 966397133050) (.join (.pair 971766006011) (.pair 972839780604)))) (.join (.join (.pair 976061104381) (.join (.pair 977134878974) (.pair 979282428159))) (.join (.pair 980356202752) (.join (.pair 981429977345) (.pair 978208653570)))))) (.join (.join (.join (.join (.pair 778486579459) (.join (.pair 955659387140) (.pair 777412804869))) (.join (.pair 954585612550) (.join (.pair 973913555207) (.pair 974987329800)))) (.join (.join (.pair 968544682249) (.join (.pair 969618456842) (.pair 970692231435))) (.join (.pair 963175809292) (.join (.pair 964249583885) (.pair 776339030286))))) (.join (.join (.join (.pair 953511837967) (.join (.pair 959954485520) (.pair 965323358481))) (.join (.pair 956733161746) (.join (.pair 957806936339) (.pair 958880710932)))) (.join (.join (.pair 782781677845) (.join (.pair 789224325398) (.pair 794593198359))) (.join (.pair 795666972952) (.join (.pair 798888296729) (.pair 799962071322))))))) (.join (.join (.join (.join (.join (.pair 802109620507) (.join (.pair 803183395100) (.pair 804257169693))) (.join (.pair 801035845918) (.join (.pair 796740747551) (.pair 797814522144)))) (.join (.join (.pair 791371874593) (.join (.pair 792445649186) (.pair 793519423779))) (.join (.pair 786003001636) (.join (.pair 787076776229) (.pair 788150550822))))) (.join (.join (.join (.pair 779560354087) (.join (.pair 780634128680) (.pair 781707903273))) (.join (.pair 769887863082) (.join (.pair 769895072043) (.pair 769896546604)))) (.join (.join (.pair 769901953325) (.join (.pair 769895104814) (.pair 769895301423))) (.join (.pair 769895334192) (.join (.pair 769895498033) (.pair 769895530802)))))) (.join (.join (.join (.join (.pair 769895661875) (.join (.pair 770970157364) (.pair 948142965045))) (.join (.pair 986798850362) (.join (.pair 1115651801417) (.pair 193307541907)))) (.join (.join (.pair 193307509140) (.join (.pair 193307607445) (.pair 193307640214))) (.join (.pair 193307672983) (.join (.pair 193307443615) (.pair 193307476384))))) (.join (.join (.join (.pair 193298203127) (.join (.pair 193298170360) (.pair 193303577081))) (.join (.pair 193303609850) (.join (.pair 193303675387) (.pair 193303708156)))) (.join (.join (.pair 193303740925) (.join (.pair 547633037822) (.pair 548706812415))) (.join (.join (.pair 549780587008) (.pair 550854361601)) (.join (.pair 193298104835) (.pair 554080764420))))))))
private theorem p2 : Result 15 4 P15 x15 mask15 567 y2 o2 :=
  leaf c2 (by decide +kernel)

private def y3 : ℕ := y1
private def o3 : ℕ := o1 ||| cone P15 mask15 717 15
private def y4 : ℕ := y3 ||| bit 759
private def o4 : ℕ := o3 ||| remove 15 4 P15 mask15 (y3 ||| bit 759) [548698817271, 1358304707319, 533655585527, 202962076407]
private def c4 : Charges := .nil
private theorem p4 : Result 15 4 P15 x15 mask15 567 y4 o4 :=
  leaf c4 (by decide +kernel)

private def y5 : ℕ := y3
private def o5 : ℕ := o3 ||| cone P15 mask15 759 15
private def y6 : ℕ := y5 ||| bit 574
private def o6 : ℕ := o5 ||| remove 15 4 P15 mask15 (y5 ||| bit 574) [778486579774, 338249974334, 760215110206, 704393445950]
private def c6 : Charges := (.join (.join (.join (.join (.join (.pair 616356348034) (.pair 616356610179)) (.join (.pair 616357789828) (.pair 616361721989))) (.join (.join (.pair 616361754758) (.pair 616361984135)) (.join (.pair 616362901640) (.pair 616365654153)))) (.join (.join (.join (.pair 616357822602) (.pair 616358051979)) (.join (.pair 616358969484) (.pair 616356642957))) (.join (.join (.pair 616356872334) (.pair 616356380815)) (.join (.pair 616350941369) (.pair 616351203514))))) (.join (.join (.join (.join (.pair 616352383163) (.pair 616352415932)) (.join (.pair 616352645309) (.pair 616353562814))) (.join (.join (.pair 616351236287) (.pair 616351465664)) (.join (.pair 616350974145) (.pair 616350023884)))) (.join (.join (.join (.pair 616350220493) (.pair 616350253262)) (.join (.pair 616350417103) (.pair 616350056660))) (.join (.join (.pair 616349532379) (.pair 616349794524)) (.join (.pair 616349827293) (.join (.pair 616349565150) (.pair 616349466854)))))))
private theorem p6 : Result 15 4 P15 x15 mask15 567 y6 o6 :=
  leaf c6 (by decide +kernel)

private def y7 : ℕ := y5
private def o7 : ℕ := o5 ||| cone P15 mask15 574 15
private def y8 : ℕ := y7 ||| bit 715
private def o8 : ℕ := o7 ||| remove 15 4 P15 mask15 (y7 ||| bit 715) [592723575499, 1406623089355, 591637643979, 369390617291]
private def c8 : Charges := (.join (.join (.join (.join (.join (.join (.pair 767743131832) (.pair 767743099065)) (.join (.pair 767744016570) (.pair 767744049339))) (.join (.join (.pair 767744082108) (.pair 767743066301)) (.join (.pair 767743983806) (.join (.pair 767744180415) (.pair 767744868544))))) (.join (.join (.join (.pair 767744114881) (.pair 767744147650)) (.join (.pair 767743262915) (.pair 767743295684))) (.join (.join (.pair 767743328453) (.pair 767743361222)) (.join (.pair 767743394021) (.join (.pair 767743426790) (.pair 767743164647)))))) (.join (.join (.join (.join (.pair 767743197416) (.pair 767743230185)) (.join (.pair 767740969213) (.pair 767740838142))) (.join (.join (.pair 767740805375) (.pair 767748014336)) (.join (.pair 767748047105) (.join (.pair 767748178178) (.pair 767748210947))))) (.join (.join (.join (.pair 767748309252) (.pair 767748342021)) (.join (.pair 767748407558) (.join (.pair 767748440327) (.pair 767748473096)))) (.join (.join (.pair 767740477705) (.pair 767740444938)) (.join (.pair 767747653899) (.join (.pair 767747850508) (.pair 767748374797))))))) (.join (.join (.join (.join (.join (.pair 776339030286) (.pair 953511837967)) (.join (.pair 959954485520) (.pair 782781677841))) (.join (.join (.pair 767740412178) (.pair 767747621139)) (.join (.pair 767747817748) (.join (.pair 767748243733) (.pair 767748276502))))) (.join (.join (.join (.pair 767748079895) (.pair 767742443801)) (.join (.pair 767748112666) (.pair 767748145435))) (.join (.join (.pair 767742279964) (.pair 767742312733)) (.join (.pair 767742476574) (.join (.pair 767742574879) (.pair 767742607648)))))) (.join (.join (.join (.join (.pair 767742673185) (.pair 767742705954)) (.join (.pair 767742738723) (.pair 767742640420))) (.join (.join (.pair 767747686693) (.pair 767747883302)) (.join (.pair 767747916071) (.join (.pair 767747948840) (.pair 767747981609))))) (.join (.join (.join (.pair 767747719466) (.pair 767747752235)) (.join (.pair 767747785004) (.join (.pair 767741886765) (.pair 767742083374)))) (.join (.join (.pair 767742116143) (.pair 767742509360)) (.join (.pair 767742542129) (.join (.pair 767742345522) (.pair 767742378291))))))))
private theorem p8 : Result 15 4 P15 x15 mask15 567 y8 o8 :=
  leaf c8 (by decide +kernel)

private def y9 : ℕ := y7
private def o9 : ℕ := o7 ||| cone P15 mask15 715 15
private def y10 : ℕ := y9 ||| bit 547
private def o10 : ℕ := o9 ||| remove 15 4 P15 mask15 (y9 ||| bit 547) [777412805155, 1336829870627, 768805044771, 720498688547]
private def c10 : Charges := (.join (.join (.join (.join (.join (.pair 587365580929) (.join (.pair 587366760578) (.pair 587370692739))) (.join (.pair 587360174264) (.join (.pair 587361353913) (.pair 587358699749)))) (.join (.join (.pair 587358732518) (.join (.pair 587358961895) (.pair 587358241049))) (.join (.join (.pair 587358208282) (.pair 587358503195)) (.join (.pair 587359977756) (.pair 587365384477))))) (.join (.join (.join (.pair 587365417246) (.join (.pair 587358535967) (.pair 587365450016))) (.join (.pair 587365482785) (.join (.pair 587365515554) (.pair 587365548323)))) (.join (.join (.pair 587360010532) (.join (.pair 587358142757) (.pair 587358437670))) (.join (.join (.pair 587359912231) (.pair 587365318952)) (.join (.pair 587365351721) (.pair 697951650090)))))) (.join (.join (.join (.join (.pair 587359945003) (.join (.pair 587360043308) (.pair 587360076077))) (.join (.pair 587360108846) (.join (.pair 587360141615) (.pair 587358470448)))) (.join (.join (.pair 587358568753) (.join (.pair 587358601522) (.pair 587358634291))) (.join (.join (.pair 587358667060) (.pair 587358273845)) (.join (.pair 587358306614) (.pair 587358339383))))) (.join (.join (.join (.pair 587358372152) (.join (.pair 587358110010) (.pair 587358404923))) (.join (.join (.pair 587359879484) (.pair 587365286205)) (.join (.pair 587358175550) (.pair 697950961983)))) (.join (.join (.pair 697950830921) (.join (.pair 697950798154) (.pair 697950863691))) (.join (.join (.pair 697950896460) (.pair 697950929229)) (.join (.pair 697950765390) (.pair 697950732632)))))))
private theorem p10 : Result 15 4 P15 x15 mask15 567 y10 o10 :=
  leaf c10 (by decide +kernel)

private def y11 : ℕ := y9
private def o11 : ℕ := o9 ||| cone P15 mask15 547 15
private def y12 : ℕ := y11 ||| bit 335
private def o12 : ℕ := o11 ||| remove 15 4 P15 mask15 (y11 ||| bit 335) [768822608207, 608832913743]
private def c12 : Charges := (.join (.join (.join (.join (.join (.pair 697950732632) (.join (.pair 359737426289) (.pair 359733494139))) (.join (.join (.pair 359732314500) (.pair 359732117898)) (.join (.pair 359732150667) (.pair 359732052364)))) (.join (.join (.join (.pair 359732085133) (.pair 359732183438)) (.join (.pair 359732216207) (.pair 359732248976))) (.join (.join (.pair 359732281745) (.pair 359732019603)) (.join (.pair 359728087474) (.pair 359726907835))))) (.join (.join (.join (.pair 359726711233) (.join (.pair 359726744002) (.pair 359726645699))) (.join (.join (.pair 359726678468) (.pair 359726776773)) (.join (.pair 359726809542) (.pair 359726842311)))) (.join (.join (.join (.pair 359726875080) (.pair 359726612938)) (.join (.pair 359725728229) (.pair 359725498854))) (.join (.join (.pair 359725924839) (.pair 359725433320)) (.join (.pair 359725466089) (.pair 359725695466)))))) (.join (.join (.join (.join (.pair 359725957611) (.join (.pair 359726121452) (.pair 359726154221))) (.join (.join (.pair 359725236718) (.pair 359726285295)) (.join (.pair 359725171184) (.pair 359726318065)))) (.join (.join (.join (.pair 359726416370) (.pair 359726449139)) (.join (.pair 359726514676) (.pair 359726547445))) (.join (.join (.pair 359726580214) (.pair 359725138423)) (.join (.pair 359726481912) (.pair 359726350841))))) (.join (.join (.join (.pair 359726383610) (.join (.pair 359726187003) (.pair 359726219772))) (.join (.join (.pair 359726252541) (.pair 359725990398)) (.join (.pair 359726023167) (.pair 359726055936)))) (.join (.join (.join (.pair 359726088705) (.pair 359725761026)) (.join (.pair 359725793795) (.pair 359725826564))) (.join (.join (.pair 359725859333) (.pair 359725892102)) (.join (.pair 359725531655) (.pair 359725564424)))))))
private theorem p12 : Result 15 4 P15 x15 mask15 567 y12 o12 :=
  leaf c12 (by decide +kernel)

private def y13 : ℕ := y11
private def o13 : ℕ := o11 ||| cone P15 mask15 335 15
private def y14 : ℕ := y13 ||| bit 686
private def o14 : ℕ := o13 ||| remove 15 4 P15 mask15 (y13 ||| bit 686) [579838280366, 1336829870766, 1113476170414, 1113492751022]
private def c14 : Charges := (.join (.join (.join (.join (.pair 736620806207) (.join (.pair 736605470923) (.pair 736605667532))) (.join (.join (.pair 736606355661) (.pair 736604553427)) (.join (.pair 736604750036) (.pair 736604356825)))) (.join (.join (.pair 736604324058) (.join (.pair 736604389595) (.pair 736604422364))) (.join (.join (.pair 736604455133) (.pair 736604487902)) (.join (.pair 736604258533) (.pair 736611467494))))) (.join (.join (.join (.pair 736616874215) (.join (.pair 736604291304) (.pair 736604520681))) (.join (.join (.pair 736605438186) (.pair 736603767028)) (.join (.pair 736603799797) (.pair 736603406582)))) (.join (.join (.pair 736603373815) (.join (.pair 736603570424) (.pair 736603603193))) (.join (.join (.pair 736603930874) (.pair 736603963643)) (.join (.pair 736604061948) (.pair 736603177213))))))
private theorem p14 : Result 15 4 P15 x15 mask15 567 y14 o14 :=
  leaf c14 (by decide +kernel)

private def y15 : ℕ := y13
private def o15 : ℕ := o13 ||| cone P15 mask15 686 15
private def y16 : ℕ := y15 ||| bit 221
private def o16 : ℕ := o15 ||| remove 15 4 P15 mask15 (y15 ||| bit 221) [822511337693, 1352935997661]
private def y17 : ℕ := y16 ||| bit 444
private def o17 : ℕ := o16 ||| remove 15 4 P15 mask15 (y16 ||| bit 444) [853650801084, 1151057134012, 851484508604, 1332528153020]
private def y18 : ℕ := y17 ||| bit 567
private def o18 : ℕ := o17 ||| remove 15 4 P15 mask15 (y17 ||| bit 567) [784929227319, 358651068983, 761288852023, 735520391735, 784919822903, 746269147703]
private def c18 : Charges := (.join (.join (.join (.pair 608840188038) (.pair 608840220807)) (.join (.pair 608834781373) (.pair 608834814142))) (.join (.join (.pair 608833405152) (.pair 608833372385)) (.join (.pair 608833634530) (.pair 608833863907))))
private theorem p18 : Result 15 4 P15 x15 mask15 567 y18 o18 :=
  leaf c18 (by decide +kernel)

private def y19 : ℕ := y17
private def o19 : ℕ := o17 ||| cone P15 mask15 567 15
private def y20 : ℕ := y19 ||| bit 517
private def o20 : ℕ := o19 ||| remove 15 4 P15 mask15 (y19 ||| bit 517) [816068690437, 1331461161477, 805312266757, 806387352069, 843975623173, 805323309573]
private def c20 : Charges := (.join (.join (.join (.pair 555146969332) (.pair 555146772725)) (.join (.pair 555147133174) (.join (.pair 555146707191) (.pair 555146739960)))) (.join (.join (.pair 555146936569) (.join (.pair 555146805498) (.pair 555146838267))) (.join (.pair 555146543356) (.join (.pair 555146871037) (.pair 555146477822)))))
private theorem p20 : Result 15 4 P15 x15 mask15 567 y20 o20 :=
  leaf c20 (by decide +kernel)

private def y21 : ℕ := y19
private def o21 : ℕ := o19 ||| cone P15 mask15 517 15
private def c21 : Charges := (.join (.pair 476764766538) (.pair 476770173259))
private theorem p21 : Result 15 4 P15 x15 mask15 567 y21 o21 :=
  leaf c21 (by decide +kernel)

private theorem p19 : Result 15 4 P15 x15 mask15 567 y19 o19 :=
  cut 517 [816068690437, 1331461161477, 805312266757, 806387352069, 843975623173, 805323309573] (by decide +kernel) p20 p21

private theorem p17 : Result 15 4 P15 x15 mask15 567 y17 o17 :=
  cut 567 [784929227319, 358651068983, 761288852023, 735520391735, 784919822903, 746269147703] (by decide +kernel) p18 p19

private def y22 : ℕ := y16
private def o22 : ℕ := o16 ||| cone P15 mask15 444 15
private def c22 : Charges := .nil
private theorem p22 : Result 15 4 P15 x15 mask15 567 y22 o22 :=
  leaf c22 (by decide +kernel)

private theorem p16 : Result 15 4 P15 x15 mask15 567 y16 o16 :=
  cut 444 [853650801084, 1151057134012, 851484508604, 1332528153020] (by decide +kernel) p17 p22

private def y23 : ℕ := y15
private def o23 : ℕ := o15 ||| cone P15 mask15 221 15
private def c23 : Charges := .nil
private theorem p23 : Result 15 4 P15 x15 mask15 567 y23 o23 :=
  leaf c23 (by decide +kernel)

private theorem p15 : Result 15 4 P15 x15 mask15 567 y15 o15 :=
  cut 221 [822511337693, 1352935997661] (by decide +kernel) p16 p23

private theorem p13 : Result 15 4 P15 x15 mask15 567 y13 o13 :=
  cut 686 [579838280366, 1336829870766, 1113476170414, 1113492751022] (by decide +kernel) p14 p15

private theorem p11 : Result 15 4 P15 x15 mask15 567 y11 o11 :=
  cut 335 [768822608207, 608832913743] (by decide +kernel) p12 p13

private theorem p9 : Result 15 4 P15 x15 mask15 567 y9 o9 :=
  cut 547 [777412805155, 1336829870627, 768805044771, 720498688547] (by decide +kernel) p10 p11

private theorem p7 : Result 15 4 P15 x15 mask15 567 y7 o7 :=
  cut 715 [592723575499, 1406623089355, 591637643979, 369390617291] (by decide +kernel) p8 p9

private theorem p5 : Result 15 4 P15 x15 mask15 567 y5 o5 :=
  cut 574 [778486579774, 338249974334, 760215110206, 704393445950] (by decide +kernel) p6 p7

private theorem p3 : Result 15 4 P15 x15 mask15 567 y3 o3 :=
  cut 759 [548698817271, 1358304707319, 533655585527, 202962076407] (by decide +kernel) p4 p5

private theorem p1 : Result 15 4 P15 x15 mask15 567 y1 o1 :=
  cut 717 [587354702541, 1391590703821, 578752742093, 332883460813] (by decide +kernel) p2 p3

private def y24 : ℕ := y0
private def o24 : ℕ := o0 ||| cone P15 mask15 180 15
private def c24 : Charges := (.join (.join (.join (.join (.join (.pair 1158602784776) (.pair 1248799850505)) (.join (.pair 1271349116938) (.join (.pair 1331480494091) (.pair 1336849367059)))) (.join (.join (.pair 1352955985940) (.pair 1390538096661)) (.join (.pair 1276717989910) (.join (.pair 1029749833757) (.pair 1292824608798))))) (.join (.join (.join (.pair 1254168723487) (.pair 1181152051232)) (.join (.pair 1186520924198) (.join (.pair 1202627543079) (.pair 1163971657768)))) (.join (.join (.pair 1052299100201) (.pair 999684145198)) (.join (.pair 1128537096239) (.join (.pair 1133905969200) (.pair 1057667973169)))))) (.join (.join (.join (.join (.pair 1073774592053) (.pair 1035118706742)) (.join (.pair 1005053018167) (.join (.pair 994315272249) (.pair 1123168223290)))) (.join (.join (.pair 993241497659) (.pair 1122094448700)) (.join (.pair 1152160137277) (.join (.pair 1242357203006) (.pair 1153233911871))))) (.join (.join (.join (.pair 1243430977600) (.pair 1244504752193)) (.join (.pair 1245578526786) (.join (.pair 1246652301379) (.pair 992167723076)))) (.join (.join (.pair 1121020674117) (.join (.pair 1151086362694) (.pair 1241283428423))) (.join (.pair 1247726075976) (.join (.pair 1270275342409) (.pair 1330406719562)))))))
private theorem p24 : Result 15 4 P15 x15 mask15 567 y24 o24 :=
  leaf c24 (by decide +kernel)

private theorem p0 : Result 15 4 P15 x15 mask15 567 y0 o0 :=
  cut 180 [816068690100, 1336829870260] (by decide +kernel) p1 p24

end Row15

theorem bound15 {F : Finset ℕ} (h : Context 15 4 P15 x15 mask15 F) : F.card ≤ 567 :=
  start [823585112831, 645338530442] (by decide) (by decide) (by decide +kernel) Row15.p0 h

end FK.Finite
