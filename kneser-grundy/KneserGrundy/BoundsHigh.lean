module

public import KneserGrundy.BoundsRect

public section

namespace KneserGrundy.Finite

theorem balanced_31_93 {n : Nat} (hl : 93 ≤ n) (hm : n ≤ 96) :
    Balanced n 31 :=
  rectInterval (u := 29) (hi := 232714176627631520) (bs :=
      [(2, 15, 15), (4, 15, 15), (12, 15, 15), (84, 15, 15), (480, 15, 15), (5000, 15, 15),
       (65160, 15, 15), (1067260, 15, 15), (21753608, 15, 15), (402428450, 15, 15), (9493868808,
       15, 15), (120181355912, 15, 15), (1889286130512, 15, 15), (21619185348460, 15, 15),
       (148915847677800, 15, 15), (699925136386164, 15, 15), (2944310212299204, 15, 15),
       (10856390384860164, 15, 15), (34419551820414520, 15, 15), (86336581661778012, 15, 15),
       (155230837263205442, 15, 15), (232714176627631520, 15, 15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_31_97 {n : Nat} (hl : 97 ≤ n) (hm : n ≤ 103) :
    Balanced n 31 :=
  rectInterval (u := 31) (hi := 232714176627630544) (bs :=
      [(71920, 1, 1), (98499310, 9, 9), (36632860110, 11, 11), (4210800935145, 12, 12),
       (159600650174000, 13, 13), (2186563113280035, 13, 13), (13635561090231500, 13, 13),
       (49308431707825080, 13, 14), (144752079259582795, 13, 14), (232714176627630544, 13, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_31_104 {n : Nat} (hl : 104 ≤ n) (hm : n ≤ 110) :
    Balanced n 31 :=
  rectInterval (u := 31) (hi := 232714176627630544) (bs :=
      [(3352112088, 1, 1), (92288739757500, 8, 8), (62699431500981912, 10, 10),
       (232714176627630544, 11, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_31_111 {n : Nat} (hl : 111 ≤ n) (hm : n ≤ 117) :
    Balanced n 31 :=
  rectInterval (u := 31) (hi := 232714176627630544) (bs :=
      [(5637906197660, 1, 1), (232714176627630544, 8, 8)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_31_118 {n : Nat} (hl : 118 ≤ n) (hm : n ≤ 124) :
    Balanced n 31 :=
  rectInterval (u := 31) (hi := 232714176627630544) (bs :=
      [(1807872323816104, 1, 1), (232714176627630544, 7, 7)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_31_125 {n : Nat} (hl : 125 ≤ n) (hm : n ≤ 125) :
    Balanced n 31 :=
  rectInterval (u := 31) (hi := 232714176627630544) (bs :=
      [(225441858608017089, 0, 0), (232714176627630544, 7, 7)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_31 {n : Nat} (hl : 93 ≤ n) (hm : n ≤ 125) :
    Balanced n 31 := by
  by_cases h96 : n ≤ 96
  · exact balanced_31_93 (by omega) h96
  by_cases h103 : n ≤ 103
  · exact balanced_31_97 (by omega) h103
  by_cases h110 : n ≤ 110
  · exact balanced_31_104 (by omega) h110
  by_cases h117 : n ≤ 117
  · exact balanced_31_111 (by omega) h117
  by_cases h124 : n ≤ 124
  · exact balanced_31_118 (by omega) h124
  exact balanced_31_125 (by omega) hm

theorem balanced_32_96 {n : Nat} (hl : 96 ≤ n) (hm : n ≤ 99) :
    Balanced n 32 :=
  rectInterval (u := 30) (hi := 916312070471296307) (bs :=
      [(2, 15, 16), (4, 15, 16), (12, 15, 16), (84, 15, 16), (511, 15, 16), (5824, 15, 16),
       (73824, 15, 16), (1311395, 15, 16), (29506635, 15, 16), (822232521, 15, 16),
       (19177531576, 15, 16), (417646335381, 15, 16), (6801802393958, 15, 16), (64136896714620,
       15, 16), (630694000885819, 15, 16), (4255422766148170, 15, 16), (20801440899446350, 15,
       16), (77387883318361590, 15, 16), (232337334108023032, 15, 16), (521675089955435988, 15,
       16), (916312070471296307, 15, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_32_100 {n : Nat} (hl : 100 ≤ n) (hm : n ≤ 106) :
    Balanced n 32 :=
  rectInterval (u := 32) (hi := 916312070471295267) (bs :=
      [(81840, 1, 1), (158537750, 9, 9), (56813643315, 11, 12), (6972348801600, 12, 13),
       (335806500814848, 13, 13), (5689764294455640, 13, 14), (42788797034834200, 13, 14),
       (218471310887771357, 14, 14), (701628523073889617, 14, 14), (916312070471295267, 14, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_32_107 {n : Nat} (hl : 107 ≤ n) (hm : n ≤ 113) :
    Balanced n 32 :=
  rectInterval (u := 32) (hi := 916312070471295267) (bs :=
      [(4623602880, 1, 1), (164068870680000, 8, 9), (149806933555566924, 10, 11),
       (916312070471295267, 11, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_32_114 {n : Nat} (hl : 114 ≤ n) (hm : n ≤ 120) :
    Balanced n 32 :=
  rectInterval (u := 32) (hi := 916312070471295267) (bs :=
      [(9137296251380, 1, 1), (916312070471295267, 8, 8)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_32_121 {n : Nat} (hl : 121 ≤ n) (hm : n ≤ 127) :
    Balanced n 32 :=
  rectInterval (u := 32) (hi := 916312070471295267) (bs :=
      [(3366382947795504, 1, 1), (916312070471295267, 7, 8)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_32_128 {n : Nat} (hl : 128 ≤ n) (hm : n ≤ 129) :
    Balanced n 32 :=
  rectInterval (u := 32) (hi := 916312070471295267) (bs :=
      [(458156035235647633, 0, 0), (916312070471295267, 7, 7)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_32 {n : Nat} (hl : 96 ≤ n) (hm : n ≤ 129) :
    Balanced n 32 := by
  by_cases h99 : n ≤ 99
  · exact balanced_32_96 (by omega) h99
  by_cases h106 : n ≤ 106
  · exact balanced_32_100 (by omega) h106
  by_cases h113 : n ≤ 113
  · exact balanced_32_107 (by omega) h113
  by_cases h120 : n ≤ 120
  · exact balanced_32_114 (by omega) h120
  by_cases h127 : n ≤ 127
  · exact balanced_32_121 (by omega) h127
  exact balanced_32_128 (by omega) hm

theorem balanced_33_99 {n : Nat} (hl : 99 ≤ n) (hm : n ≤ 102) :
    Balanced n 33 :=
  rectInterval (u := 31) (hi := 3609714217008133975) (bs :=
      [(2, 16, 16), (4, 16, 16), (12, 16, 16), (84, 16, 16), (544, 16, 16), (6844, 16, 16),
       (83640, 16, 16), (1585980, 16, 16), (37984328, 16, 16), (1127222680, 16, 16),
       (28992560800, 16, 16), (743407211250, 16, 16), (13560340446752, 16, 16),
       (212078742483528, 16, 16), (2135716700644808, 16, 16), (10573877202077812, 16, 16),
       (45145861306163860, 16, 16), (177437817822250440, 16, 16), (620069724215892612, 16, 16),
       (1831782984499724400, 16, 16), (3609714217008133975, 16, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_33_103 {n : Nat} (hl : 103 ≤ n) (hm : n ≤ 109) :
    Balanced n 33 :=
  rectInterval (u := 33) (hi := 3609714217008132870) (bs :=
      [(92752, 1, 1), (224881440, 9, 10), (85293968760, 12, 12), (16683191747145, 13, 13),
       (697788259725312, 13, 14), (13771085873504960, 14, 14), (126735650650350000, 14, 14),
       (699277187627229225, 14, 15), (2402206867587945687, 14, 15), (3609714217008132870, 14,
       15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_33_110 {n : Nat} (hl : 110 ≤ n) (hm : n ≤ 116) :
    Balanced n 33 :=
  rectInterval (u := 33) (hi := 3609714217008132870) (bs :=
      [(6318923936, 1, 1), (291677992320000, 9, 9), (321535317721893912, 11, 11),
       (3609714217008132870, 12, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_33_117 {n : Nat} (hl : 117 ≤ n) (hm : n ≤ 123) :
    Balanced n 33 :=
  rectInterval (u := 33) (hi := 3609714217008132870) (bs :=
      [(14619674002208, 1, 1), (2110031419331953260, 8, 8), (3609714217008132870, 10, 10)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_33_124 {n : Nat} (hl : 124 ≤ n) (hm : n ≤ 130) :
    Balanced n 33 :=
  rectInterval (u := 33) (hi := 3609714217008132870) (bs :=
      [(6171702070958424, 1, 1), (3609714217008132870, 8, 8)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_33_131 {n : Nat} (hl : 131 ≤ n) (hm : n ≤ 133) :
    Balanced n 33 :=
  rectInterval (u := 33) (hi := 3609714217008132870) (bs :=
      [(916312070471295267, 0, 1), (3609714217008132870, 7, 8)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_33 {n : Nat} (hl : 99 ≤ n) (hm : n ≤ 133) :
    Balanced n 33 := by
  by_cases h102 : n ≤ 102
  · exact balanced_33_99 (by omega) h102
  by_cases h109 : n ≤ 109
  · exact balanced_33_103 (by omega) h109
  by_cases h116 : n ≤ 116
  · exact balanced_33_110 (by omega) h116
  by_cases h123 : n ≤ 123
  · exact balanced_33_117 (by omega) h123
  by_cases h130 : n ≤ 130
  · exact balanced_33_124 (by omega) h130
  exact balanced_33_131 (by omega) hm

theorem balanced_34_102 {n : Nat} (hl : 102 ≤ n) (hm : n ≤ 108) :
    Balanced n 34 :=
  rectInterval (u := 32) (hi := 14226520737620289543) (bs :=
      [(2, 16, 17), (4, 16, 17), (12, 16, 17), (84, 16, 17), (406, 16, 17), (4045, 16, 17),
       (46818, 16, 17), (552330, 16, 17), (13093367, 16, 17), (267089592, 16, 17), (3765979255,
       16, 17), (93288138862, 16, 17), (2175560817138, 16, 17), (22405621719558, 16, 17),
       (274518064016962, 16, 17), (2707683008008918, 16, 17), (16639640862945296, 16, 17),
       (74792991081282848, 16, 17), (272227069285971916, 16, 17), (791751239058282041, 16, 17),
       (1360377338305491828, 16, 17), (2950286178134020225, 16, 17), (4801617388034927835, 16,
       17), (6363445181467740587, 16, 17), (10284044341683602722, 16, 17),
       (14226520737620289543, 16, 17)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_34_109 {n : Nat} (hl : 109 ≤ n) (hm : n ≤ 115) :
    Balanced n 34 :=
  rectInterval (u := 34) (hi := 14226520737620288370) (bs :=
      [(25240512, 1, 1), (349538028840, 10, 10), (491626271708000, 12, 12), (103825992731048016,
       13, 13), (2491604116133932800, 13, 14), (14226520737620288370, 14, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_34_116 {n : Nat} (hl : 116 ≤ n) (hm : n ≤ 122) :
    Balanced n 34 :=
  rectInterval (u := 34) (hi := 14226520737620288370) (bs :=
      [(333742669920, 1, 1), (73768782359200500, 9, 9), (14226520737620288370, 11, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_34_123 {n : Nat} (hl : 123 ≤ n) (hm : n ≤ 129) :
    Balanced n 34 :=
  rectInterval (u := 34) (hi := 14226520737620288370) (bs :=
      [(383983627867840, 1, 1), (14226520737620288370, 8, 9)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_34_130 {n : Nat} (hl : 130 ≤ n) (hm : n ≤ 136) :
    Balanced n 34 :=
  rectInterval (u := 34) (hi := 14226520737620288370) (bs :=
      [(110634608560676816, 1, 1), (14226520737620288370, 8, 8)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_34_137 {n : Nat} (hl : 137 ≤ n) (hm : n ≤ 137) :
    Balanced n 34 :=
  rectInterval (u := 34) (hi := 14226520737620288370) (bs :=
      [(13820048716545422988, 0, 0), (14226520737620288370, 8, 8)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_34 {n : Nat} (hl : 102 ≤ n) (hm : n ≤ 137) :
    Balanced n 34 := by
  by_cases h108 : n ≤ 108
  · exact balanced_34_102 (by omega) h108
  by_cases h115 : n ≤ 115
  · exact balanced_34_109 (by omega) h115
  by_cases h122 : n ≤ 122
  · exact balanced_34_116 (by omega) h122
  by_cases h129 : n ≤ 129
  · exact balanced_34_123 (by omega) h129
  by_cases h136 : n ≤ 136
  · exact balanced_34_130 (by omega) h136
  exact balanced_34_137 (by omega) hm

theorem balanced_35_105 {n : Nat} (hl : 105 ≤ n) (hm : n ≤ 108) :
    Balanced n 35 :=
  rectInterval (u := 33) (hi := 56093138908331423958) (bs :=
      [(2, 17, 17), (4, 17, 17), (12, 17, 17), (84, 17, 17), (450, 17, 17), (5512, 17, 17),
       (68080, 17, 17), (788768, 17, 17), (17880200, 17, 17), (346739778, 17, 17), (14036836352,
       17, 17), (518537710080, 17, 17), (16827094147864, 17, 17), (340659525081960, 17, 17),
       (5974213655867522, 17, 17), (76183780812318564, 17, 17), (603294109803012608, 17, 17),
       (2712716209392867612, 17, 17), (10129946328955451250, 17, 17), (33744587979419157618, 17,
       17), (56093138908331423958, 17, 17)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_35_109 {n : Nat} (hl : 109 ≤ n) (hm : n ≤ 116) :
    Balanced n 35 :=
  rectInterval (u := 35) (hi := 56093138908331422716) (bs :=
      [(117810, 1, 1), (390188250, 10, 10), (182195992440, 13, 13), (51506169322020, 14, 14),
       (3418614722274570, 14, 15), (105891617251974960, 15, 15), (842150575383264000, 15, 15),
       (6353212632906152125, 15, 16), (25190114998470970205, 15, 16), (56093138908331422716, 15,
       16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_35_117 {n : Nat} (hl : 117 ≤ n) (hm : n ≤ 124) :
    Balanced n 35 :=
  rectInterval (u := 35) (hi := 56093138908331422716) (bs :=
      [(42181365226, 1, 1), (8789400277372260, 9, 10), (13921249874253682961, 11, 12),
       (56093138908331422716, 12, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_35_125 {n : Nat} (hl : 125 ≤ n) (hm : n ≤ 132) :
    Balanced n 35 :=
  rectInterval (u := 35) (hi := 56093138908331422716) (bs :=
      [(251989255788270, 1, 1), (56093138908331422716, 9, 9)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_35_133 {n : Nat} (hl : 133 ≤ n) (hm : n ≤ 140) :
    Balanced n 35 :=
  rectInterval (u := 35) (hi := 56093138908331422716) (bs :=
      [(207439891051269030, 1, 1), (56093138908331422716, 8, 8)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_35_141 {n : Nat} (hl : 141 ≤ n) (hm : n ≤ 141) :
    Balanced n 35 :=
  rectInterval (u := 35) (hi := 56093138908331422716) (bs :=
      [(54534996160877772085, 0, 0), (56093138908331422716, 8, 8)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_35 {n : Nat} (hl : 105 ≤ n) (hm : n ≤ 141) :
    Balanced n 35 := by
  by_cases h108 : n ≤ 108
  · exact balanced_35_105 (by omega) h108
  by_cases h116 : n ≤ 116
  · exact balanced_35_109 (by omega) h116
  by_cases h124 : n ≤ 124
  · exact balanced_35_117 (by omega) h124
  by_cases h132 : n ≤ 132
  · exact balanced_35_125 (by omega) h132
  by_cases h140 : n ≤ 140
  · exact balanced_35_133 (by omega) h140
  exact balanced_35_141 (by omega) hm

theorem balanced_36_108 {n : Nat} (hl : 108 ≤ n) (hm : n ≤ 115) :
    Balanced n 36 :=
  rectInterval (u := 34) (hi := 221256270138418390916) (bs :=
      [(2, 17, 18), (4, 17, 18), (12, 17, 18), (84, 17, 18), (300, 17, 18), (2310, 17, 18),
       (16245, 17, 18), (339500, 17, 18), (9825007, 17, 18), (341329358, 17, 18), (6793531206,
       17, 18), (227289949370, 17, 18), (6376188035952, 17, 18), (140696337511730, 17, 18),
       (1999471800431787, 17, 18), (18013297202479775, 17, 18), (146193690939489720, 17, 18),
       (788980347241956562, 17, 18), (2979384359558118520, 17, 18), (9265784076408243768, 17,
       18), (20151620830161761062, 17, 18), (45026391106614178800, 17, 18),
       (73221103365358177500, 17, 18), (109331131173475397409, 17, 18), (165585632018962287298,
       17, 18), (220091464829676935170, 17, 18), (221256270138418390916, 17, 18)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_36_116 {n : Nat} (hl : 116 ≤ n) (hm : n ≤ 123) :
    Balanced n 36 :=
  rectInterval (u := 36) (hi := 221256270138418389602) (bs :=
      [(191096490, 1, 1), (13959758332212, 10, 10), (35508189695779944, 12, 13),
       (5177920668247191150, 13, 14), (208731300926341773937, 14, 14), (221256270138418389602,
       14, 15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_36_124 {n : Nat} (hl : 124 ≤ n) (hm : n ≤ 131) :
    Balanced n 36 :=
  rectInterval (u := 36) (hi := 221256270138418389602) (bs :=
      [(6696217985982, 1, 1), (4191644907090412200, 9, 10), (221256270138418389602, 11, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_36_132 {n : Nat} (hl : 132 ≤ n) (hm : n ≤ 139) :
    Balanced n 36 :=
  rectInterval (u := 36) (hi := 221256270138418389602) (bs :=
      [(15044654975026950, 1, 1), (221256270138418389602, 9, 9)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_36_140 {n : Nat} (hl : 140 ≤ n) (hm : n ≤ 145) :
    Balanced n 36 :=
  rectInterval (u := 36) (hi := 221256270138418389602) (bs :=
      [(7219428434016265740, 1, 1), (221256270138418389602, 8, 8)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_36 {n : Nat} (hl : 108 ≤ n) (hm : n ≤ 145) :
    Balanced n 36 := by
  by_cases h115 : n ≤ 115
  · exact balanced_36_108 (by omega) h115
  by_cases h123 : n ≤ 123
  · exact balanced_36_116 (by omega) h123
  by_cases h131 : n ≤ 131
  · exact balanced_36_124 (by omega) h131
  by_cases h139 : n ≤ 139
  · exact balanced_36_132 (by omega) h139
  exact balanced_36_140 (by omega) hm

theorem balanced_37_111 {n : Nat} (hl : 111 ≤ n) (hm : n ≤ 118) :
    Balanced n 37 :=
  rectInterval (u := 35) (hi := 873065282167813106303) (bs :=
      [(2, 18, 18), (4, 18, 18), (12, 18, 18), (84, 18, 18), (264, 18, 18), (2450, 18, 18),
       (18050, 18, 18), (382812, 18, 18), (12172178, 18, 18), (468516660, 18, 18), (9058041608,
       18, 18), (340004019938, 18, 18), (10210070444112, 18, 18), (232403734823618, 18, 18),
       (3653915702540512, 18, 18), (50802022470081618, 18, 18), (458535460091981800, 18, 18),
       (2392916674475328800, 18, 18), (9918801700679655968, 18, 18), (35719931937306284640, 18,
       18), (92651008337522336112, 18, 18), (156038919887812500000, 18, 18),
       (335990966513966688244, 18, 18), (540011837270279593012, 18, 18), (681725869766359063884,
       18, 18), (873065282167813106303, 18, 18)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_37_119 {n : Nat} (hl : 119 ≤ n) (hm : n ≤ 126) :
    Balanced n 37 :=
  rectInterval (u := 37) (hi := 873065282167813104916) (bs :=
      [(236060370, 1, 1), (22373688763272, 10, 11), (70153112156176764, 13, 13),
       (19957618961121853440, 14, 14), (873065282167813104916, 15, 15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_37_127 {n : Nat} (hl : 127 ≤ n) (hm : n ≤ 134) :
    Balanced n 37 :=
  rectInterval (u := 37) (hi := 873065282167813104916) (bs :=
      [(9847379391150, 1, 1), (9388832264943983280, 10, 10), (873065282167813104916, 12, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_37_135 {n : Nat} (hl : 135 ≤ n) (hm : n ≤ 142) :
    Balanced n 37 :=
  rectInterval (u := 37) (hi := 873065282167813104916) (bs :=
      [(25664411427987150, 1, 1), (873065282167813104916, 9, 9)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_37_143 {n : Nat} (hl : 143 ≤ n) (hm : n ≤ 149) :
    Balanced n 37 :=
  rectInterval (u := 37) (hi := 873065282167813104916) (bs :=
      [(14014184607208045260, 1, 1), (873065282167813104916, 9, 9)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_37 {n : Nat} (hl : 111 ≤ n) (hm : n ≤ 149) :
    Balanced n 37 := by
  by_cases h118 : n ≤ 118
  · exact balanced_37_111 (by omega) h118
  by_cases h126 : n ≤ 126
  · exact balanced_37_119 (by omega) h126
  by_cases h134 : n ≤ 134
  · exact balanced_37_127 (by omega) h134
  by_cases h142 : n ≤ 142
  · exact balanced_37_135 (by omega) h142
  exact balanced_37_143 (by omega) hm

theorem balanced_38_114 {n : Nat} (hl : 114 ≤ n) (hm : n ≤ 121) :
    Balanced n 38 :=
  rectInterval (u := 36) (hi := 3446310324346630678763) (bs :=
      [(2, 18, 19), (4, 18, 19), (12, 18, 19), (84, 18, 19), (231, 18, 19), (1539, 18, 19),
       (19950, 18, 19), (474315, 18, 19), (16669575, 18, 19), (655362862, 18, 19), (28420663775,
       18, 19), (1291052964712, 18, 19), (45249226598540, 18, 19), (942248315084830, 18, 19),
       (19373942450631337, 18, 19), (192684492362259150, 18, 19), (1907676059148904148, 18, 19),
       (13627873002091786237, 18, 19), (62168401919906881696, 18, 19), (232078408414911861172,
       18, 19), (675280506702716253878, 18, 19), (1154491389043545516187, 18, 19),
       (2386615287277964324680, 18, 19), (3446310324346630678763, 18, 19)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_38_122 {n : Nat} (hl : 122 ≤ n) (hm : n ≤ 129) :
    Balanced n 38 :=
  rectInterval (u := 38) (hi := 3446310324346630677300) (bs :=
      [(290017026, 1, 1), (34798417133172, 11, 11), (159697733727990744, 13, 14),
       (58144235207218669080, 14, 15), (2907861065274247662937, 15, 15),
       (3446310324346630677300, 15, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_38_130 {n : Nat} (hl : 130 ≤ n) (hm : n ≤ 137) :
    Balanced n 38 :=
  rectInterval (u := 38) (hi := 3446310324346630677300) (bs :=
      [(14349038541390, 1, 1), (19272176233558528995, 10, 10), (3446310324346630677300, 12, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_38_138 {n : Nat} (hl : 138 ≤ n) (hm : n ≤ 145) :
    Balanced n 38 :=
  rectInterval (u := 38) (hi := 3446310324346630677300) (bs :=
      [(43262864978606910, 1, 1), (3446310324346630677300, 9, 10)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_38_146 {n : Nat} (hl : 146 ≤ n) (hm : n ≤ 153) :
    Balanced n 38 :=
  rectInterval (u := 38) (hi := 3446310324346630677300) (bs :=
      [(26827153390941115212, 1, 1), (3446310324346630677300, 9, 9)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_38 {n : Nat} (hl : 114 ≤ n) (hm : n ≤ 153) :
    Balanced n 38 := by
  by_cases h121 : n ≤ 121
  · exact balanced_38_114 (by omega) h121
  by_cases h129 : n ≤ 129
  · exact balanced_38_122 (by omega) h129
  by_cases h137 : n ≤ 137
  · exact balanced_38_130 (by omega) h137
  by_cases h145 : n ≤ 145
  · exact balanced_38_138 (by omega) h145
  exact balanced_38_146 (by omega) hm

theorem balanced_39_117 {n : Nat} (hl : 117 ≤ n) (hm : n ≤ 124) :
    Balanced n 39 :=
  rectInterval (u := 37) (hi := 13608507434599516009340) (bs :=
      [(2, 19, 19), (4, 19, 19), (12, 19, 19), (84, 19, 19), (200, 19, 19), (1624, 19, 19),
       (22050, 19, 19), (588612, 19, 19), (22251120, 19, 19), (883764882, 19, 19), (46883506898,
       19, 19), (2297544777728, 19, 19), (107937393405842, 19, 19), (3756683722490244, 19, 19),
       (60263542638706050, 19, 19), (832365821963520000, 19, 19), (7945242864291079260, 19, 19),
       (36958473893505780000, 19, 19), (155908639599637680760, 19, 19), (596033386509305280008,
       19, 19), (1898225583293304276578, 19, 19), (5171168860829042871180, 19, 19),
       (8589503580897330838012, 19, 19), (13608507434599516009340, 19, 19)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_39_125 {n : Nat} (hl : 125 ≤ n) (hm : n ≤ 132) :
    Balanced n 39 :=
  rectInterval (u := 39) (hi := 13608507434599516007800) (bs :=
      [(354465254, 1, 1), (54429103551438, 11, 11), (307996456277892096, 14, 14),
       (139416205443644741040, 15, 15), (7327918273937575466295, 15, 16),
       (13608507434599516007800, 16, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_39_133 {n : Nat} (hl : 133 ≤ n) (hm : n ≤ 140) :
    Balanced n 39 :=
  rectInterval (u := 39) (hi := 13608507434599516007800) (bs :=
      [(20726389004230, 1, 1), (37490266211222649825, 10, 11), (13608507434599516007800, 13,
       13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_39_141 {n : Nat} (hl : 141 ≤ n) (hm : n ≤ 148) :
    Balanced n 39 :=
  rectInterval (u := 39) (hi := 13608507434599516007800) (bs :=
      [(72104774964344850, 1, 1), (13608507434599516007800, 10, 10)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_39_149 {n : Nat} (hl : 149 ≤ n) (hm : n ≤ 156) :
    Balanced n 39 :=
  rectInterval (u := 39) (hi := 13608507434599516007800) (bs :=
      [(50673511960666550956, 1, 1), (13608507434599516007800, 9, 9)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_39_157 {n : Nat} (hl : 157 ≤ n) (hm : n ≤ 157) :
    Balanced n 39 :=
  rectInterval (u := 39) (hi := 13608507434599516007800) (bs :=
      [(13268294748734528107605, 0, 0), (13608507434599516007800, 9, 9)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_39 {n : Nat} (hl : 117 ≤ n) (hm : n ≤ 157) :
    Balanced n 39 := by
  by_cases h124 : n ≤ 124
  · exact balanced_39_117 (by omega) h124
  by_cases h132 : n ≤ 132
  · exact balanced_39_125 (by omega) h132
  by_cases h140 : n ≤ 140
  · exact balanced_39_133 (by omega) h140
  by_cases h148 : n ≤ 148
  · exact balanced_39_141 (by omega) h148
  by_cases h156 : n ≤ 156
  · exact balanced_39_149 (by omega) h156
  exact balanced_39_157 (by omega) hm

theorem balanced_40_120 {n : Nat} (hl : 120 ≤ n) (hm : n ≤ 128) :
    Balanced n 40 :=
  rectInterval (u := 38) (hi := 53753604366668088232430) (bs :=
      [(2, 19, 20), (4, 19, 20), (12, 19, 20), (84, 19, 20), (210, 19, 20), (1710, 19, 20),
       (24255, 19, 20), (656967, 19, 20), (26597809, 19, 20), (1100197098, 19, 20),
       (61740000619, 19, 20), (3197583816277, 19, 20), (158883379519150, 19, 20),
       (5958195402519652, 19, 20), (99527989939409207, 19, 20), (1703768921875321602, 19, 20),
       (14761272276223701832, 19, 20), (106295401436965478937, 19, 20), (629979007961411704800,
       19, 20), (2663117864064531652554, 19, 20), (7487674408467464896725, 19, 20),
       (16826200880055520313250, 19, 20), (36437848861054703343187, 19, 20),
       (53753604366668088232430, 19, 20)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_40_129 {n : Nat} (hl : 129 ≤ n) (hm : n ≤ 137) :
    Balanced n 40 :=
  rectInterval (u := 40) (hi := 53753604366668088230810) (bs :=
      [(2203432660, 1, 1), (649136910822400, 11, 11), (5561194958000959680, 14, 14),
       (2165979099583069788160, 15, 15), (53753604366668088230810, 16, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_40_138 {n : Nat} (hl : 138 ≤ n) (hm : n ≤ 146) :
    Balanced n 40 :=
  rectInterval (u := 40) (hi := 53753604366668088230810) (bs :=
      [(288159414693150, 1, 1), (1095480779255826163200, 10, 11), (53753604366668088230810, 13,
       13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_40_147 {n : Nat} (hl : 147 ≤ n) (hm : n ≤ 155) :
    Balanced n 40 :=
  rectInterval (u := 40) (hi := 53753604366668088230810) (bs :=
      [(1693273956950633344, 1, 1), (53753604366668088230810, 10, 10)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_40_156 {n : Nat} (hl : 156 ≤ n) (hm : n ≤ 161) :
    Balanced n 40 :=
  rectInterval (u := 40) (hi := 53753604366668088230810) (bs :=
      [(1746130564335626209832, 1, 1), (53753604366668088230810, 9, 9)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_40 {n : Nat} (hl : 120 ≤ n) (hm : n ≤ 161) :
    Balanced n 40 := by
  by_cases h128 : n ≤ 128
  · exact balanced_40_120 (by omega) h128
  by_cases h137 : n ≤ 137
  · exact balanced_40_129 (by omega) h137
  by_cases h146 : n ≤ 146
  · exact balanced_40_138 (by omega) h146
  by_cases h155 : n ≤ 155
  · exact balanced_40_147 (by omega) h155
  exact balanced_40_156 (by omega) hm

theorem balanced_41_123 {n : Nat} (hl : 123 ≤ n) (hm : n ≤ 131) :
    Balanced n 41 :=
  rectInterval (u := 39) (hi := 212392290424395860816121) (bs :=
      [(2, 20, 20), (4, 20, 20), (12, 20, 20), (84, 20, 20), (220, 20, 20), (1800, 20, 20),
       (26680, 20, 20), (733260, 20, 20), (33965282, 20, 20), (1408159380, 20, 20),
       (82922208800, 20, 20), (4694486162224, 20, 20), (295567305913800, 20, 20),
       (13747475912688162, 20, 20), (413909426033580050, 20, 20), (5273887216471726322, 20, 20),
       (64589574666620659612, 20, 20), (525364817456718081152, 20, 20), (2365491658639639302728,
       20, 20), (9231335185697856301900, 20, 20), (30986326141376670616612, 20, 20),
       (80098174865233439424050, 20, 20), (131819980068853093123218, 20, 20),
       (212392290424395860816121, 20, 20)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_41_132 {n : Nat} (hl : 132 ≤ n) (hm : n ≤ 140) :
    Balanced n 41 :=
  rectInterval (u := 41) (hi := 212392290424395860814420) (bs :=
      [(2725298290, 1, 1), (985297096784000, 11, 12), (10239183608204674240, 14, 15),
       (4390730315879844814020, 15, 16), (212392290424395860814420, 16, 17)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_41_141 {n : Nat} (hl : 141 ≤ n) (hm : n ≤ 149) :
    Balanced n 41 :=
  rectInterval (u := 41) (hi := 212392290424395860814420) (bs :=
      [(424655979547800, 1, 1), (2230172446233626294400, 11, 11), (212392290424395860814420, 13,
       14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_41_150 {n : Nat} (hl : 150 ≤ n) (hm : n ≤ 158) :
    Balanced n 41 :=
  rectInterval (u := 41) (hi := 212392290424395860814420) (bs :=
      [(2896389663205030720, 1, 1), (212392290424395860814420, 10, 10)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_41_159 {n : Nat} (hl : 159 ≤ n) (hm : n ≤ 165) :
    Balanced n 41 :=
  rectInterval (u := 41) (hi := 212392290424395860814420) (bs :=
      [(3400359520022008934936, 1, 1), (212392290424395860814420, 10, 10)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_41 {n : Nat} (hl : 123 ≤ n) (hm : n ≤ 165) :
    Balanced n 41 := by
  by_cases h131 : n ≤ 131
  · exact balanced_41_123 (by omega) h131
  by_cases h140 : n ≤ 140
  · exact balanced_41_132 (by omega) h140
  by_cases h149 : n ≤ 149
  · exact balanced_41_141 (by omega) h149
  by_cases h158 : n ≤ 158
  · exact balanced_41_150 (by omega) h158
  exact balanced_41_159 (by omega) hm

theorem balanced_42_126 {n : Nat} (hl : 126 ≤ n) (hm : n ≤ 134) :
    Balanced n 42 :=
  rectInterval (u := 40) (hi := 839455243105945545125445) (bs :=
      [(2, 20, 21), (4, 20, 21), (12, 20, 21), (84, 20, 21), (231, 20, 21), (1890, 20, 21),
       (29221, 20, 21), (963312, 20, 21), (46966175, 20, 21), (1747445700, 20, 21),
       (107176669600, 20, 21), (6573576438000, 20, 21), (444158758243200, 20, 21),
       (23325903869464527, 20, 21), (802854078198670203, 20, 21), (18595934587947837825, 20,
       21), (224645093465516115750, 20, 21), (2241422294426384666086, 20, 21),
       (14345993294123506326318, 20, 21), (63810796487537695658120, 20, 21),
       (216219176644069840423720, 20, 21), (578148139653884651110500, 20, 21),
       (839455243105945545125445, 20, 21)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_42_135 {n : Nat} (hl : 135 ≤ n) (hm : n ≤ 143) :
    Balanced n 42 :=
  rectInterval (u := 42) (hi := 839455243105945545123660) (bs :=
      [(3354213280, 1, 1), (1799939597931475, 12, 12), (23524627060207125580, 15, 15),
       (19187302991607508431960, 16, 16), (839455243105945545123660, 17, 17)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_42_144 {n : Nat} (hl : 144 ≤ n) (hm : n ≤ 152) :
    Balanced n 42 :=
  rectInterval (u := 42) (hi := 839455243105945545123660) (bs :=
      [(620651047031400, 1, 1), (4392717201881160952800, 11, 11), (839455243105945545123660, 14,
       14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_42_153 {n : Nat} (hl : 153 ≤ n) (hm : n ≤ 161) :
    Balanced n 42 :=
  rectInterval (u := 42) (hi := 839455243105945545123660) (bs :=
      [(4901582506962359680, 1, 1), (839455243105945545123660, 10, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_42_162 {n : Nat} (hl : 162 ≤ n) (hm : n ≤ 169) :
    Balanced n 42 :=
  rectInterval (u := 42) (hi := 839455243105945545123660) (bs :=
      [(6539152923119247951800, 1, 1), (839455243105945545123660, 10, 10)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_42 {n : Nat} (hl : 126 ≤ n) (hm : n ≤ 169) :
    Balanced n 42 := by
  by_cases h134 : n ≤ 134
  · exact balanced_42_126 (by omega) h134
  by_cases h143 : n ≤ 143
  · exact balanced_42_135 (by omega) h143
  by_cases h152 : n ≤ 152
  · exact balanced_42_144 (by omega) h152
  by_cases h161 : n ≤ 161
  · exact balanced_42_153 (by omega) h161
  exact balanced_42_162 (by omega) hm

theorem balanced_43_129 {n : Nat} (hl : 129 ≤ n) (hm : n ≤ 137) :
    Balanced n 43 :=
  rectInterval (u := 41) (hi := 3318776542511877736537270) (bs :=
      [(2, 21, 21), (4, 21, 21), (12, 21, 21), (84, 21, 21), (242, 21, 21), (1984, 21, 21),
       (32004, 21, 21), (1071648, 21, 21), (58644450, 21, 21), (2163504200, 21, 21),
       (138464268800, 21, 21), (9176298012024, 21, 21), (762062556801012, 21, 21),
       (47457846260024512, 21, 21), (2093719610007024482, 21, 21), (56861376624911463200, 21,
       21), (973308786667972077180, 21, 21), (8476729629590285518050, 21, 21),
       (55614374223902692452482, 21, 21), (290854740332488162863660, 21, 21),
       (1101878434250565545967120, 21, 21), (2025311430902559768001800, 21, 21),
       (3318776542511877736537270, 21, 21)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_43_138 {n : Nat} (hl : 138 ≤ n) (hm : n ≤ 146) :
    Balanced n 43 :=
  rectInterval (u := 43) (hi := 3318776542511877736535400) (bs :=
      [(4108911268, 1, 1), (3470997438758850, 12, 12), (44317810886958685440, 15, 15),
       (45422604274427642133300, 16, 17), (3318776542511877736535400, 17, 17)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_43_147 {n : Nat} (hl : 147 ≤ n) (hm : n ≤ 155) :
    Balanced n 43 :=
  rectInterval (u := 43) (hi := 3318776542511877736535400) (bs :=
      [(899944018195530, 1, 1), (8427983343380853413700, 11, 12), (3318776542511877736535400,
       14, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_43_156 {n : Nat} (hl : 156 ≤ n) (hm : n ≤ 164) :
    Balanced n 43 :=
  rectInterval (u := 43) (hi := 3318776542511877736535400) (bs :=
      [(8210150699161952464, 1, 1), (3318776542511877736535400, 11, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_43_165 {n : Nat} (hl : 165 ≤ n) (hm : n ≤ 173) :
    Balanced n 43 :=
  rectInterval (u := 43) (hi := 3318776542511877736535400) (bs :=
      [(12424390553926571108420, 1, 1), (3318776542511877736535400, 10, 10)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_43 {n : Nat} (hl : 129 ≤ n) (hm : n ≤ 173) :
    Balanced n 43 := by
  by_cases h137 : n ≤ 137
  · exact balanced_43_129 (by omega) h137
  by_cases h146 : n ≤ 146
  · exact balanced_43_138 (by omega) h146
  by_cases h155 : n ≤ 155
  · exact balanced_43_147 (by omega) h155
  by_cases h164 : n ≤ 164
  · exact balanced_43_156 (by omega) h164
  exact balanced_43_165 (by omega) hm

theorem balanced_44_132 {n : Nat} (hl : 132 ≤ n) (hm : n ≤ 140) :
    Balanced n 44 :=
  rectInterval (u := 42) (hi := 13124252690842425594482858) (bs :=
      [(2, 21, 22), (4, 21, 22), (12, 21, 22), (84, 21, 22), (253, 21, 22), (2079, 21, 22),
       (34914, 21, 22), (1267218, 21, 22), (74086025, 21, 22), (2655209700, 21, 22),
       (255968790148, 21, 22), (19466181046812, 21, 22), (1416879715959856, 21, 22),
       (91634732780065800, 21, 22), (4122133654809008748, 21, 22), (128638250871319201280, 21,
       22), (2548569844776530995398, 21, 22), (31810556329532330919745, 21, 22),
       (248592594215470467370500, 21, 22), (1092225829819229819269127, 21, 22),
       (3960538933532087095266887, 21, 22), (12100487911134378702975000, 21, 22),
       (13124252690842425594482858, 21, 22)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_44_141 {n : Nat} (hl : 141 ≤ n) (hm : n ≤ 149) :
    Balanced n 44 :=
  rectInterval (u := 44) (hi := 13124252690842425594480900) (bs :=
      [(5010867400, 1, 1), (5299527902606437, 12, 13), (77720507936500110500, 15, 16),
       (104007319222050011735110, 17, 17), (13124252690842425594480900, 18, 18)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_44_150 {n : Nat} (hl : 150 ≤ n) (hm : n ≤ 158) :
    Balanced n 44 :=
  rectInterval (u := 44) (hi := 13124252690842425594480900) (bs :=
      [(1295041392037470, 1, 1), (16153801009098592639800, 12, 12), (13124252690842425594480900,
       14, 15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_44_159 {n : Nat} (hl : 159 ≤ n) (hm : n ≤ 167) :
    Balanced n 44 :=
  rectInterval (u := 44) (hi := 13124252690842425594480900) (bs :=
      [(13616835305927140672, 1, 1), (13124252690842425594480900, 11, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_44_168 {n : Nat} (hl : 168 ≤ n) (hm : n ≤ 176) :
    Balanced n 44 :=
  rectInterval (u := 44) (hi := 13124252690842425594480900) (bs :=
      [(23333611528105999398740, 1, 1), (13124252690842425594480900, 10, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_44_177 {n : Nat} (hl : 177 ≤ n) (hm : n ≤ 177) :
    Balanced n 44 :=
  rectInterval (u := 44) (hi := 13124252690842425594480900) (bs :=
      [(12832602631045927247936880, 0, 0), (13124252690842425594480900, 10, 10)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_44 {n : Nat} (hl : 132 ≤ n) (hm : n ≤ 177) :
    Balanced n 44 := by
  by_cases h140 : n ≤ 140
  · exact balanced_44_132 (by omega) h140
  by_cases h149 : n ≤ 149
  · exact balanced_44_141 (by omega) h149
  by_cases h158 : n ≤ 158
  · exact balanced_44_150 (by omega) h158
  by_cases h167 : n ≤ 167
  · exact balanced_44_159 (by omega) h167
  by_cases h176 : n ≤ 176
  · exact balanced_44_168 (by omega) h176
  exact balanced_44_177 (by omega) hm

theorem balanced_45_135 {n : Nat} (hl : 135 ≤ n) (hm : n ≤ 144) :
    Balanced n 45 :=
  rectInterval (u := 43) (hi := 51913710643776705684837607) (bs :=
      [(2, 22, 22), (4, 22, 22), (12, 22, 22), (84, 22, 22), (264, 22, 22), (2178, 22, 22),
       (38088, 22, 22), (1513800, 22, 22), (92276112, 22, 22), (5012007200, 22, 22),
       (582288836168, 22, 22), (55592101324832, 22, 22), (5712230899027538, 22, 22),
       (406639008693497762, 22, 22), (18696193215145716744, 22, 22), (595625287683668909058, 22,
       22), (9774083703594483790200, 22, 22), (114406732899268089311250, 22, 22),
       (553404056117802145929122, 22, 22), (2212462583210351550634164, 22, 22),
       (8227106333685663672169800, 22, 22), (26060859104980769782107120, 22, 22),
       (51913710643776705684837607, 22, 22)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_45_145 {n : Nat} (hl : 145 ≤ n) (hm : n ≤ 154) :
    Balanced n 45 :=
  rectInterval (u := 45) (hi := 51913710643776705684835560) (bs :=
      [(31640048440, 1, 1), (39430683163872000, 13, 13), (1380756967926154045227, 16, 16),
       (1824551608930052279764058, 17, 17), (51913710643776705684835560, 18, 18)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_45_155 {n : Nat} (hl : 155 ≤ n) (hm : n ≤ 164) :
    Balanced n 45 :=
  rectInterval (u := 45) (hi := 51913710643776705684835560) (bs :=
      [(18412956934908690, 1, 1), (503993372878133221323240, 12, 12),
       (51913710643776705684835560, 14, 15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_45_165 {n : Nat} (hl : 165 ≤ n) (hm : n ≤ 174) :
    Balanced n 45 :=
  rectInterval (u := 45) (hi := 51913710643776705684835560) (bs :=
      [(328615153515946118976, 1, 1), (51913710643776705684835560, 11, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_45_175 {n : Nat} (hl : 175 ≤ n) (hm : n ≤ 181) :
    Balanced n 45 :=
  rectInterval (u := 45) (hi := 51913710643776705684835560) (bs :=
      [(829341324514307646989640, 1, 1), (51913710643776705684835560, 10, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_45 {n : Nat} (hl : 135 ≤ n) (hm : n ≤ 181) :
    Balanced n 45 := by
  by_cases h144 : n ≤ 144
  · exact balanced_45_135 (by omega) h144
  by_cases h154 : n ≤ 154
  · exact balanced_45_145 (by omega) h154
  by_cases h164 : n ≤ 164
  · exact balanced_45_155 (by omega) h164
  by_cases h174 : n ≤ 174
  · exact balanced_45_165 (by omega) h174
  exact balanced_45_175 (by omega) hm

theorem balanced_46_138 {n : Nat} (hl : 138 ≤ n) (hm : n ≤ 147) :
    Balanced n 46 :=
  rectInterval (u := 44) (hi := 205397724721029574666090659) (bs :=
      [(2, 22, 23), (4, 22, 23), (12, 22, 23), (84, 22, 23), (276, 22, 23), (2277, 22, 23),
       (41400, 22, 23), (1670400, 22, 23), (106846025, 22, 23), (7652726920, 22, 23),
       (985808901456, 22, 23), (129334101127147, 22, 23), (15231432591177550, 22, 23),
       (1316370984360267069, 22, 23), (67513165973295713775, 22, 23), (2124950917381804090498,
       22, 23), (44728664471007647736375, 22, 23), (570164193820315306328640, 22, 23),
       (4105341322226329104398883, 22, 23), (16890405821840709424617750, 22, 23),
       (61018769878266348558576562, 22, 23), (186485417604304506192562200, 22, 23),
       (205397724721029574666090659, 22, 23)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_46_148 {n : Nat} (hl : 148 ≤ n) (hm : n ≤ 157) :
    Balanced n 46 :=
  rectInterval (u := 46) (hi := 205397724721029574666088520) (bs :=
      [(38998199240, 1, 1), (60183674302752000, 13, 13), (2546426780095631404433, 16, 16),
       (3791848697536800928232920, 17, 18), (205397724721029574666088520, 18, 19)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_46_158 {n : Nat} (hl : 158 ≤ n) (hm : n ≤ 167) :
    Balanced n 46 :=
  rectInterval (u := 46) (hi := 205397724721029574666088520) (bs :=
      [(26977122951145290, 1, 1), (983997250039948557372960, 12, 12),
       (205397724721029574666088520, 15, 15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_46_168 {n : Nat} (hl : 168 ≤ n) (hm : n ≤ 177) :
    Balanced n 46 :=
  rectInterval (u := 46) (hi := 205397724721029574666088520) (bs :=
      [(557881539689862015936, 1, 1), (205397724721029574666088520, 11, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_46_178 {n : Nat} (hl : 178 ≤ n) (hm : n ≤ 185) :
    Balanced n 46 :=
  rectInterval (u := 46) (hi := 205397724721029574666088520) (bs :=
      [(1600821626388082202328840, 1, 1), (205397724721029574666088520, 11, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_46 {n : Nat} (hl : 138 ≤ n) (hm : n ≤ 185) :
    Balanced n 46 := by
  by_cases h147 : n ≤ 147
  · exact balanced_46_138 (by omega) h147
  by_cases h157 : n ≤ 157
  · exact balanced_46_148 (by omega) h157
  by_cases h167 : n ≤ 167
  · exact balanced_46_158 (by omega) h167
  by_cases h177 : n ≤ 177
  · exact balanced_46_168 (by omega) h177
  exact balanced_46_178 (by omega) hm

theorem balanced_47_141 {n : Nat} (hl : 141 ≤ n) (hm : n ≤ 150) :
    Balanced n 47 :=
  rectInterval (u := 45) (hi := 812850570172585125274309992) (bs :=
      [(2, 23, 23), (4, 23, 23), (12, 23, 23), (84, 23, 23), (288, 23, 23), (2380, 23, 23),
       (45000, 23, 23), (1970112, 23, 23), (136934700, 23, 23), (13888944444, 23, 23),
       (1881247140612, 23, 23), (308680144926848, 23, 23), (38268865038069512, 23, 23),
       (2665737930083619384, 23, 23), (119629787330558420000, 23, 23), (3910414827269987869584,
       23, 23), (92062079300322505125000, 23, 23), (1492175514261636485353860, 23, 23),
       (13014483022951936072315312, 23, 23), (76252748985695985976369464, 23, 23),
       (338675164326196517566357524, 23, 23), (812850570172585125274309992, 23, 23)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_47_151 {n : Nat} (hl : 151 ≤ n) (hm : n ≤ 160) :
    Balanced n 47 :=
  rectInterval (u := 47) (hi := 812850570172585125274307760) (bs :=
      [(47861426340, 1, 1), (90275511454128000, 13, 14), (4615932601031443980750, 16, 17),
       (7608072550141975732020200, 18, 18), (812850570172585125274307760, 19, 19)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_47_161 {n : Nat} (hl : 161 ≤ n) (hm : n ≤ 170) :
    Balanced n 47 :=
  rectInterval (u := 47) (hi := 812850570172585125274307760) (bs :=
      [(39239451565302240, 1, 1), (1892302403922977994948000, 12, 13),
       (812850570172585125274307760, 15, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_47_171 {n : Nat} (hl : 171 ≤ n) (hm : n ≤ 180) :
    Balanced n 47 :=
  rectInterval (u := 47) (hi := 812850570172585125274307760) (bs :=
      [(938255316751131572256, 1, 1), (812850570172585125274307760, 12, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_47_181 {n : Nat} (hl : 181 ≤ n) (hm : n ≤ 189) :
    Balanced n 47 :=
  rectInterval (u := 47) (hi := 812850570172585125274307760) (bs :=
      [(3056114014013611477173240, 1, 1), (812850570172585125274307760, 11, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_47 {n : Nat} (hl : 141 ≤ n) (hm : n ≤ 189) :
    Balanced n 47 := by
  by_cases h150 : n ≤ 150
  · exact balanced_47_141 (by omega) h150
  by_cases h160 : n ≤ 160
  · exact balanced_47_151 (by omega) h160
  by_cases h170 : n ≤ 170
  · exact balanced_47_161 (by omega) h170
  by_cases h180 : n ≤ 180
  · exact balanced_47_171 (by omega) h180
  exact balanced_47_181 (by omega) hm

theorem balanced_48_144 {n : Nat} (hl : 144 ≤ n) (hm : n ≤ 153) :
    Balanced n 48 :=
  rectInterval (u := 46) (hi := 3217533506933149454210803878) (bs :=
      [(2, 23, 24), (4, 23, 24), (12, 23, 24), (84, 23, 24), (300, 23, 24), (2484, 23, 24),
       (48750, 23, 24), (2289900, 23, 24), (163922395, 23, 24), (18489558906, 23, 24),
       (2584194149322, 23, 24), (460830869965895, 23, 24), (58530906816948000, 23, 24),
       (4116056175633279157, 23, 24), (194480575105079764800, 23, 24), (6724468304711926522686,
       23, 24), (175287564051123820913526, 23, 24), (3290993675361065247000060, 23, 24),
       (37220971683399349481071743, 23, 24), (247577993710328378907140665, 23, 24),
       (973716626303099223670618178, 23, 24), (3217533506933149454210803878, 23, 24)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_48_154 {n : Nat} (hl : 154 ≤ n) (hm : n ≤ 163) :
    Balanced n 48 :=
  rectInterval (u := 48) (hi := 3217533506933149454210801550) (bs :=
      [(58497298860, 1, 1), (135413267181192000, 14, 14), (8202315210536691289892, 17, 17),
       (28511544108384715548596426, 18, 19), (3217533506933149454210801550, 19, 20)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_48_164 {n : Nat} (hl : 164 ≤ n) (hm : n ≤ 173) :
    Balanced n 48 :=
  rectInterval (u := 48) (hi := 3217533506933149454210801550) (bs :=
      [(56679207816547680, 1, 1), (7087580863942070598866760, 13, 13),
       (3217533506933149454210801550, 16, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_48_174 {n : Nat} (hl : 174 ≤ n) (hm : n ≤ 183) :
    Balanced n 48 :=
  rectInterval (u := 48) (hi := 3217533506933149454210801550) (bs :=
      [(1563758861251885953760, 1, 1), (3217533506933149454210801550, 12, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_48_184 {n : Nat} (hl : 184 ≤ n) (hm : n ≤ 193) :
    Balanced n 48 :=
  rectInterval (u := 48) (hi := 3217533506933149454210801550) (bs :=
      [(5772659804247932790216120, 1, 1), (3217533506933149454210801550, 11, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_48 {n : Nat} (hl : 144 ≤ n) (hm : n ≤ 193) :
    Balanced n 48 := by
  by_cases h153 : n ≤ 153
  · exact balanced_48_144 (by omega) h153
  by_cases h163 : n ≤ 163
  · exact balanced_48_154 (by omega) h163
  by_cases h173 : n ≤ 173
  · exact balanced_48_164 (by omega) h173
  by_cases h183 : n ≤ 183
  · exact balanced_48_174 (by omega) h183
  exact balanced_48_184 (by omega) hm

theorem balanced_49_147 {n : Nat} (hl : 147 ≤ n) (hm : n ≤ 156) :
    Balanced n 49 :=
  rectInterval (u := 47) (hi := 12738806129490428451365216725) (bs :=
      [(2, 24, 24), (4, 24, 24), (12, 24, 24), (84, 24, 24), (312, 24, 24), (2592, 24, 24),
       (52812, 24, 24), (2520012, 24, 24), (195228800, 24, 24), (23380517524, 24, 24),
       (3406381478064, 24, 24), (667005853507812, 24, 24), (86891625769148928, 24, 24),
       (11133418127434208712, 24, 24), (1116947664773961027872, 24, 24),
       (56456226643152684208612, 24, 24), (1511829163439435768076872, 24, 24),
       (27189142038553224054180604, 24, 24), (295719556316462156408707012, 24, 24),
       (1905464381377228312032827160, 24, 24), (7335932539781063439325644800, 24, 24),
       (12738806129490428451365216725, 24, 24)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_49_157 {n : Nat} (hl : 157 ≤ n) (hm : n ≤ 166) :
    Balanced n 49 :=
  rectInterval (u := 49) (hi := 12738806129490428451365214300) (bs :=
      [(71214102960, 1, 1), (234156171482513280, 14, 14), (14129694076981858278750, 17, 18),
       (65920100986527718299936138, 19, 19), (12738806129490428451365214300, 20, 20)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_49_167 {n : Nat} (hl : 167 ≤ n) (hm : n ≤ 176) :
    Balanced n 49 :=
  rectInterval (u := 49) (hi := 12738806129490428451365214300) (bs :=
      [(81322341649829280, 1, 1), (15846973233824566570595040, 13, 13),
       (12738806129490428451365214300, 16, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_49_177 {n : Nat} (hl : 177 ≤ n) (hm : n ≤ 186) :
    Balanced n 49 :=
  rectInterval (u := 49) (hi := 12738806129490428451365214300) (bs :=
      [(2583601596850942010560, 1, 1), (12738806129490428451365214300, 12, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_49_187 {n : Nat} (hl : 187 ≤ n) (hm : n ≤ 196) :
    Balanced n 49 :=
  rectInterval (u := 49) (hi := 12738806129490428451365214300) (bs :=
      [(10792363981854830868664920, 1, 1), (12738806129490428451365214300, 12, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_49_197 {n : Nat} (hl : 197 ≤ n) (hm : n ≤ 197) :
    Balanced n 49 :=
  rectInterval (u := 49) (hi := 12738806129490428451365214300) (bs :=
      [(12484030006900619882337910014, 0, 0), (12738806129490428451365214300, 11, 11)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_49 {n : Nat} (hl : 147 ≤ n) (hm : n ≤ 197) :
    Balanced n 49 := by
  by_cases h156 : n ≤ 156
  · exact balanced_49_147 (by omega) h156
  by_cases h166 : n ≤ 166
  · exact balanced_49_157 (by omega) h166
  by_cases h176 : n ≤ 176
  · exact balanced_49_167 (by omega) h176
  by_cases h186 : n ≤ 186
  · exact balanced_49_177 (by omega) h186
  by_cases h196 : n ≤ 196
  · exact balanced_49_187 (by omega) h196
  exact balanced_49_197 (by omega) hm

theorem balanced_50_150 {n : Nat} (hl : 150 ≤ n) (hm : n ≤ 160) :
    Balanced n 50 :=
  rectInterval (u := 48) (hi := 50445672272782096667406251153) (bs :=
      [(2, 24, 25), (4, 24, 25), (12, 24, 25), (84, 24, 25), (325, 24, 25), (2700, 24, 25),
       (57037, 24, 25), (3009696, 24, 25), (234235987, 24, 25), (28330405582, 24, 25),
       (4373864662391, 24, 25), (928042586499083, 24, 25), (125278027648961265, 24, 25),
       (18407240996887163397, 24, 25), (1998894307521275998650, 24, 25),
       (103127440572050505142829, 24, 25), (2765058238436498195745330, 24, 25),
       (52510780726540170593237910, 24, 25), (573370642071189192809850570, 24, 25),
       (3807920793143203414010104005, 24, 25), (15023352588491310939075019779, 24, 25),
       (50445672272782096667406251153, 24, 25)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_50_161 {n : Nat} (hl : 161 ≤ n) (hm : n ≤ 171) :
    Balanced n 50 :=
  rectInterval (u := 50) (hi := 50445672272782096667406248628) (bs :=
      [(455384573280, 1, 1), (6076253701346400000, 14, 14), (677211682724857153125000, 18, 18),
       (1675396737835996271061501900, 19, 19), (50445672272782096667406248628, 20, 20)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_50_172 {n : Nat} (hl : 172 ≤ n) (hm : n ≤ 182) :
    Balanced n 50 :=
  rectInterval (u := 50) (hi := 50445672272782096667406248628) (bs :=
      [(1177342572092057280, 1, 1), (430169064099169663275029100, 13, 13),
       (50445672272782096667406248628, 16, 17)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_50_183 {n : Nat} (hl : 183 ≤ n) (hm : n ≤ 193) :
    Balanced n 50 :=
  rectInterval (u := 50) (hi := 50445672272782096667406248628) (bs :=
      [(63738887713663082065600, 1, 1), (50445672272782096667406248628, 12, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_50_194 {n : Nat} (hl : 194 ≤ n) (hm : n ≤ 201) :
    Balanced n 50 :=
  rectInterval (u := 50) (hi := 50445672272782096667406248628) (bs :=
      [(393314792018992802552084400, 1, 1), (50445672272782096667406248628, 12, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_50 {n : Nat} (hl : 150 ≤ n) (hm : n ≤ 201) :
    Balanced n 50 := by
  by_cases h160 : n ≤ 160
  · exact balanced_50_150 (by omega) h160
  by_cases h171 : n ≤ 171
  · exact balanced_50_161 (by omega) h171
  by_cases h182 : n ≤ 182
  · exact balanced_50_172 (by omega) h182
  by_cases h193 : n ≤ 193
  · exact balanced_50_183 (by omega) h193
  exact balanced_50_194 (by omega) hm

theorem balanced_51_153 {n : Nat} (hl : 153 ≤ n) (hm : n ≤ 163) :
    Balanced n 51 :=
  rectInterval (u := 49) (hi := 199804427433372226016001222682) (bs :=
      [(2, 25, 25), (4, 25, 25), (12, 25, 25), (84, 25, 25), (338, 25, 25), (3280, 25, 25),
       (61600, 25, 25), (3369608, 25, 25), (274271620, 25, 25), (34128655060, 25, 25),
       (5626053350528, 25, 25), (1307688104140500, 25, 25), (180483501850823808, 25, 25),
       (35315703450828220448, 25, 25), (4389875029589555638098, 25, 25),
       (185050365767055115909218, 25, 25), (5024008765550667792431378, 25, 25),
       (106422889293133460398624338, 25, 25), (1529824695109116467495791442, 25, 25),
       (12586203250218971251624261152, 25, 25), (68268046852075302730890705672, 25, 25),
       (199804427433372226016001222682, 25, 25)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_51_164 {n : Nat} (hl : 164 ≤ n) (hm : n ≤ 174) :
    Balanced n 51 :=
  rectInterval (u := 51) (hi := 199804427433372226016001220056) (bs :=
      [(559743537990, 1, 1), (9651025668198657600, 14, 15), (1726215109591491116947200, 18, 18),
       (7522047395762322014766450822, 20, 20), (199804427433372226016001220056, 20, 21)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_51_175 {n : Nat} (hl : 175 ≤ n) (hm : n ≤ 185) :
    Balanced n 51 :=
  rectInterval (u := 51) (hi := 199804427433372226016001220056) (bs :=
      [(1716957917634250200, 1, 1), (972935384597592034050432000, 13, 14),
       (199804427433372226016001220056, 17, 17)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_51_186 {n : Nat} (hl : 186 ≤ n) (hm : n ≤ 196) :
    Balanced n 51 :=
  rectInterval (u := 51) (hi := 199804427433372226016001220056) (bs :=
      [(107559373016806450985700, 1, 1), (199804427433372226016001220056, 13, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_51_197 {n : Nat} (hl : 197 ≤ n) (hm : n ≤ 205) :
    Balanced n 51 :=
  rectInterval (u := 51) (hi := 199804427433372226016001220056) (bs :=
      [(753853351369736204891495100, 1, 1), (199804427433372226016001220056, 12, 12)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_51 {n : Nat} (hl : 153 ≤ n) (hm : n ≤ 205) :
    Balanced n 51 := by
  by_cases h163 : n ≤ 163
  · exact balanced_51_153 (by omega) h163
  by_cases h174 : n ≤ 174
  · exact balanced_51_164 (by omega) h174
  by_cases h185 : n ≤ 185
  · exact balanced_51_175 (by omega) h185
  by_cases h196 : n ≤ 196
  · exact balanced_51_186 (by omega) h196
  exact balanced_51_197 (by omega) hm

theorem balanced_52_156 {n : Nat} (hl : 156 ≤ n) (hm : n ≤ 166) :
    Balanced n 52 :=
  rectInterval (u := 50) (hi := 791532924062974587678774066798) (bs :=
      [(2, 25, 26), (4, 25, 26), (12, 25, 26), (84, 25, 26), (351, 25, 26), (4004, 25, 26),
       (66339, 25, 26), (3837200, 25, 26), (321240937, 25, 26), (40811188918, 25, 26),
       (7171399762956, 25, 26), (1797561205896500, 25, 26), (380049722778686025, 25, 26),
       (92822365073064476929, 25, 26), (8580583160864306346975, 25, 26),
       (757540454132781455211990, 25, 26), (35857839346184953848917494, 25, 26),
       (840952990313724133299430325, 25, 26), (12090667852650634573520308900, 25, 26),
       (96811275020946353730586748160, 25, 26), (513032460872170458655041775587, 25, 26),
       (791532924062974587678774066798, 25, 26)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_52_167 {n : Nat} (hl : 167 ≤ n) (hm : n ≤ 177) :
    Balanced n 52 :=
  rectInterval (u := 52) (hi := 791532924062974587678774064068) (bs :=
      [(685400250600, 1, 1), (15102576571415963760, 15, 15), (3554159540458651522524000, 18,
       19), (20361013462034290084141147500, 20, 20), (791532924062974587678774064068, 21, 21)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_52_178 {n : Nat} (hl : 178 ≤ n) (hm : n ≤ 188) :
    Balanced n 52 :=
  rectInterval (u := 52) (hi := 791532924062974587678774064068) (bs :=
      [(2487836982694525800, 1, 1), (1909630076650943816208861900, 14, 14),
       (791532924062974587678774064068, 17, 17)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_52_189 {n : Nat} (hl : 189 ≤ n) (hm : n ≤ 199) :
    Balanced n 52 :=
  rectInterval (u := 52) (hi := 791532924062974587678774064068) (bs :=
      [(179997318109757734302600, 1, 1), (791532924062974587678774064068, 13, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_52_200 {n : Nat} (hl : 200 ≤ n) (hm : n ≤ 209) :
    Balanced n 52 :=
  rectInterval (u := 52) (hi := 791532924062974587678774064068) (bs :=
      [(1430782891375213613365490700, 1, 1), (791532924062974587678774064068, 12, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_52 {n : Nat} (hl : 156 ≤ n) (hm : n ≤ 209) :
    Balanced n 52 := by
  by_cases h166 : n ≤ 166
  · exact balanced_52_156 (by omega) h166
  by_cases h177 : n ≤ 177
  · exact balanced_52_167 (by omega) h177
  by_cases h188 : n ≤ 188
  · exact balanced_52_178 (by omega) h188
  by_cases h199 : n ≤ 199
  · exact balanced_52_189 (by omega) h199
  exact balanced_52_200 (by omega) hm

theorem balanced_53_159 {n : Nat} (hl : 159 ≤ n) (hm : n ≤ 169) :
    Balanced n 53 :=
  rectInterval (u := 51) (hi := 3136262529306125724764953841595) (bs :=
      [(2, 26, 26), (4, 26, 26), (12, 26, 26), (84, 26, 26), (364, 26, 26), (4802, 26, 26),
       (71442, 26, 26), (4422338, 26, 26), (373601112, 26, 26), (50543557682, 26, 26),
       (9123787335762, 26, 26), (2457708854400800, 26, 26), (796649809203057264, 26, 26),
       (217323225474819572402, 26, 26), (36024700445019322170160, 26, 26),
       (2886112386016156960432200, 26, 26), (150114474501504141274563064, 26, 26),
       (3979413618043343144119620050, 26, 26), (64604658240678795915583959552, 26, 26),
       (469763526569238249225989788800, 26, 26), (2720222858083041848916990994658, 26, 26),
       (3136262529306125724764953841595, 26, 26)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_53_170 {n : Nat} (hl : 170 ≤ n) (hm : n ≤ 180) :
    Balanced n 53 :=
  rectInterval (u := 53) (hi := 3136262529306125724764953838760) (bs :=
      [(836188305732, 1, 1), (22905142165214697960, 15, 15), (6871136433512575542667200, 19,
       19), (48282289973197096052319283200, 20, 21), (3136262529306125724764953838760, 21, 22)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_53_181 {n : Nat} (hl : 181 ≤ n) (hm : n ≤ 191) :
    Balanced n 53 :=
  rectInterval (u := 53) (hi := 3136262529306125724764953838760) (bs :=
      [(3582485255080117152, 1, 1), (4338865449150291799595396775, 14, 14),
       (3136262529306125724764953838760, 17, 18)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_53_192 {n : Nat} (hl : 192 ≤ n) (hm : n ≤ 202) :
    Balanced n 53 :=
  rectInterval (u := 53) (hi := 3136262529306125724764953838760) (bs :=
      [(298795548062197838942316, 1, 1), (3136262529306125724764953838760, 13, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_53_203 {n : Nat} (hl : 203 ≤ n) (hm : n ≤ 213) :
    Balanced n 53 :=
  rectInterval (u := 53) (hi := 3136262529306125724764953838760) (bs :=
      [(2689871835785401593127122516, 1, 1), (3136262529306125724764953838760, 13, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_53 {n : Nat} (hl : 159 ≤ n) (hm : n ≤ 213) :
    Balanced n 53 := by
  by_cases h169 : n ≤ 169
  · exact balanced_53_159 (by omega) h169
  by_cases h180 : n ≤ 180
  · exact balanced_53_170 (by omega) h180
  by_cases h191 : n ≤ 191
  · exact balanced_53_181 (by omega) h191
  by_cases h202 : n ≤ 202
  · exact balanced_53_192 (by omega) h202
  exact balanced_53_203 (by omega) hm

theorem balanced_54_162 {n : Nat} (hl : 162 ≤ n) (hm : n ≤ 172) :
    Balanced n 54 :=
  rectInterval (u := 52) (hi := 12428892245768720464809261512103) (bs :=
      [(2, 26, 27), (4, 26, 27), (12, 26, 27), (84, 26, 27), (378, 26, 27), (5406, 26, 27),
       (76734, 26, 27), (4872070, 26, 27), (429640575, 26, 27), (81239679594, 26, 27),
       (19573899895600, 26, 27), (7195997365143552, 26, 27), (3144201876011579350, 26, 27),
       (971086780007357888706, 26, 27), (142613886764365896717090, 26, 27),
       (14295096130174325290861920, 26, 27), (663728193368571398704401780, 26, 27),
       (13944548279382364944692964000, 26, 27), (225456110339806237773243478182, 26, 27),
       (2118763050478971082691818380507, 26, 27), (12428892245768720464809261512103, 26, 27)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_54_173 {n : Nat} (hl : 173 ≤ n) (hm : n ≤ 183) :
    Balanced n 54 :=
  rectInterval (u := 54) (hi := 12428892245768720464809261509160) (bs :=
      [(1016542646184, 1, 1), (34524889945141939200, 15, 16), (12817497395160920109600000, 19,
       20), (101410704020558143393880525100, 21, 21), (12428892245768720464809261509160, 22,
       22)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_54_184 {n : Nat} (hl : 184 ≤ n) (hm : n ≤ 194) :
    Balanced n 54 :=
  rectInterval (u := 54) (hi := 12428892245768720464809261509160) (bs :=
      [(5127871051389187296, 1, 1), (9550624998178824390895194000, 14, 15),
       (12428892245768720464809261509160, 18, 18)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_54_195 {n : Nat} (hl : 195 ≤ n) (hm : n ≤ 205) :
    Balanced n 54 :=
  rectInterval (u := 54) (hi := 12428892245768720464809261509160) (bs :=
      [(492133843867149381787344, 1, 1), (12428892245768720464809261509160, 14, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_54_206 {n : Nat} (hl : 206 ≤ n) (hm : n ≤ 216) :
    Balanced n 54 :=
  rectInterval (u := 54) (hi := 12428892245768720464809261509160) (bs :=
      [(5010545576463002967589738020, 1, 1), (12428892245768720464809261509160, 13, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_54_217 {n : Nat} (hl : 217 ≤ n) (hm : n ≤ 217) :
    Balanced n 54 :=
  rectInterval (u := 54) (hi := 12428892245768720464809261509160) (bs :=
      [(12202912386754743729085456754448, 0, 0), (12428892245768720464809261509160, 12, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_54 {n : Nat} (hl : 162 ≤ n) (hm : n ≤ 217) :
    Balanced n 54 := by
  by_cases h172 : n ≤ 172
  · exact balanced_54_162 (by omega) h172
  by_cases h183 : n ≤ 183
  · exact balanced_54_173 (by omega) h183
  by_cases h194 : n ≤ 194
  · exact balanced_54_184 (by omega) h194
  by_cases h205 : n ≤ 205
  · exact balanced_54_195 (by omega) h205
  by_cases h216 : n ≤ 216
  · exact balanced_54_206 (by omega) h216
  exact balanced_54_217 (by omega) hm

theorem balanced_55_165 {n : Nat} (hl : 165 ≤ n) (hm : n ≤ 176) :
    Balanced n 55 :=
  rectInterval (u := 53) (hi := 49263609265046928387789436530268) (bs :=
      [(2, 27, 27), (4, 27, 27), (12, 27, 27), (84, 27, 27), (392, 27, 27), (5618, 27, 27),
       (82418, 27, 27), (5712200, 27, 27), (494865800, 27, 27), (105009820920, 27, 27),
       (32715281027528, 27, 27), (13521962918820312, 27, 27), (5871862509788743442, 27, 27),
       (1707466312134073009800, 27, 27), (235199209740107429885768, 27, 27),
       (27931802456160442304375072, 27, 27), (1229403411019071488891346660, 27, 27),
       (26354874914730775810512500000, 27, 27), (447296620891211588221266396900, 27, 27),
       (4991494179490995862009750833992, 27, 27), (27059843205665712905635688570450, 27, 27),
       (49263609265046928387789436530268, 27, 27)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_55_177 {n : Nat} (hl : 177 ≤ n) (hm : n ≤ 188) :
    Balanced n 55 :=
  rectInterval (u := 55) (hi := 49263609265046928387789436527216) (bs :=
      [(6568429406112, 1, 1), (644075628535849009500, 16, 16), (255986115511516236919576530, 19,
       20), (2258350172501407303416971277950, 21, 21), (49263609265046928387789436527216, 22,
       22)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_55_189 {n : Nat} (hl : 189 ≤ n) (hm : n ≤ 200) :
    Balanced n 55 :=
  rectInterval (u := 55) (hi := 49263609265046928387789436527216) (bs :=
      [(75353121846291778200, 1, 1), (264608733309353402886012096000, 14, 15),
       (49263609265046928387789436527216, 18, 18)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_55_201 {n : Nat} (hl : 201 ≤ n) (hm : n ≤ 212) :
    Balanced n 55 :=
  rectInterval (u := 55) (hi := 49263609265046928387789436527216) (bs :=
      [(12363736147116644816807688, 1, 1), (49263609265046928387789436527216, 14, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_55_213 {n : Nat} (hl : 213 ≤ n) (hm : n ≤ 221) :
    Balanced n 55 :=
  rectInterval (u := 55) (hi := 49263609265046928387789436527216) (bs :=
      [(186413117750099753899163362200, 1, 1), (49263609265046928387789436527216, 13, 13)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_55 {n : Nat} (hl : 165 ≤ n) (hm : n ≤ 221) :
    Balanced n 55 := by
  by_cases h176 : n ≤ 176
  · exact balanced_55_165 (by omega) h176
  by_cases h188 : n ≤ 188
  · exact balanced_55_177 (by omega) h188
  by_cases h200 : n ≤ 200
  · exact balanced_55_189 (by omega) h200
  by_cases h212 : n ≤ 212
  · exact balanced_55_201 (by omega) h212
  exact balanced_55_213 (by omega) hm

theorem balanced_56_168 {n : Nat} (hl : 168 ≤ n) (hm : n ≤ 179) :
    Balanced n 56 :=
  rectInterval (u := 54) (hi := 195295022443578894680165266236056) (bs :=
      [(2, 27, 28), (4, 27, 28), (12, 27, 28), (84, 27, 28), (406, 27, 28), (5830, 27, 28),
       (88305, 27, 28), (6217510, 27, 28), (565644060, 27, 28), (140790779048, 27, 28),
       (55301005157112, 27, 28), (30769825209960375, 27, 28), (10888778747811666669, 27, 28),
       (4092028605804428984000, 27, 28), (970286658447382837260112, 27, 28),
       (81663210172850471684463175, 27, 28), (5321497814088065237570904412, 27, 28),
       (184399125354184950311939299106, 27, 28), (3300678826779509139327170512173, 27, 28),
       (32706940537989454502746426457763, 27, 28), (195295022443578894680165266236056, 27, 28)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_56_180 {n : Nat} (hl : 180 ≤ n) (hm : n ≤ 191) :
    Balanced n 56 :=
  rectInterval (u := 56) (hi := 195295022443578894680165266232892) (bs :=
      [(8055620969760, 1, 1), (996586268763766590000, 16, 16), (464052767332058428011608250, 20,
       20), (6518243458653851768937318213079, 22, 22), (195295022443578894680165266232892, 22,
       23)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_56_192 {n : Nat} (hl : 192 ≤ n) (hm : n ≤ 203) :
    Balanced n 56 :=
  rectInterval (u := 56) (hi := 195295022443578894680165266232892) (bs :=
      [(109475290229518243800, 1, 1), (599493394656728636324485680000, 15, 15),
       (195295022443578894680165266232892, 18, 19)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_56_204 {n : Nat} (hl : 204 ≤ n) (hm : n ≤ 215) :
    Balanced n 56 :=
  rectInterval (u := 56) (hi := 195295022443578894680165266232892) (bs :=
      [(20761745605535497899922344, 1, 1), (195295022443578894680165266232892, 14, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_56_216 {n : Nat} (hl : 216 ≤ n) (hm : n ≤ 225) :
    Balanced n 56 :=
  rectInterval (u := 56) (hi := 195295022443578894680165266232892) (bs :=
      [(355240092316227832902179237400, 1, 1), (195295022443578894680165266232892, 13, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_56 {n : Nat} (hl : 168 ≤ n) (hm : n ≤ 225) :
    Balanced n 56 := by
  by_cases h179 : n ≤ 179
  · exact balanced_56_168 (by omega) h179
  by_cases h191 : n ≤ 191
  · exact balanced_56_180 (by omega) h191
  by_cases h203 : n ≤ 203
  · exact balanced_56_192 (by omega) h203
  by_cases h215 : n ≤ 215
  · exact balanced_56_204 (by omega) h215
  exact balanced_56_216 (by omega) hm

theorem balanced_57_171 {n : Nat} (hl : 171 ≤ n) (hm : n ≤ 182) :
    Balanced n 57 :=
  rectInterval (u := 55) (hi := 774327632846470705223111406470533) (bs :=
      [(2, 28, 28), (4, 28, 28), (12, 28, 28), (84, 28, 28), (420, 28, 28), (6050, 28, 28),
       (94612, 28, 28), (7277112, 28, 28), (646560800, 28, 28), (180033001512, 28, 28),
       (73116648274208, 28, 28), (41805121664350440, 28, 28), (15602853267631394860, 28, 28),
       (7696912804552068618248, 28, 28), (2331228490484516119266264, 28, 28),
       (347201009348700049077769560, 28, 28), (19275816464380152725287954050, 28, 28),
       (766171039710614236125256542050, 28, 28), (16172076156338723411886192033612, 28, 28),
       (172090428257861685314464094262012, 28, 28), (774327632846470705223111406470533, 28, 28)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_57_183 {n : Nat} (hl : 183 ≤ n) (hm : n ≤ 194) :
    Balanced n 57 :=
  rectInterval (u := 57) (hi := 774327632846470705223111406467256) (bs :=
      [(9845758963040, 1, 1), (1494966456031069271250, 16, 16), (817862855661856701712844010,
       20, 21), (13468418086997567898264825090872, 22, 22), (774327632846470705223111406467256,
       23, 23)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_57_195 {n : Nat} (hl : 195 ≤ n) (hm : n ≤ 206) :
    Balanced n 57 :=
  rectInterval (u := 57) (hi := 774327632846470705223111406467256) (bs :=
      [(158130974775970796600, 1, 1), (1285371923148594170315812310400, 15, 15),
       (774327632846470705223111406467256, 19, 19)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_57_207 {n : Nat} (hl : 207 ≤ n) (hm : n ≤ 218) :
    Balanced n 57 :=
  rectInterval (u := 57) (hi := 774327632846470705223111406467256) (bs :=
      [(34602909342559163166537240, 1, 1), (774327632846470705223111406467256, 14, 15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_57_219 {n : Nat} (hl : 219 ≤ n) (hm : n ≤ 229) :
    Balanced n 57 :=
  rectInterval (u := 57) (hi := 774327632846470705223111406467256) (bs :=
      [(671009063263985906593005226200, 1, 1), (774327632846470705223111406467256, 14, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_57 {n : Nat} (hl : 171 ≤ n) (hm : n ≤ 229) :
    Balanced n 57 := by
  by_cases h182 : n ≤ 182
  · exact balanced_57_171 (by omega) h182
  by_cases h194 : n ≤ 194
  · exact balanced_57_183 (by omega) h194
  by_cases h206 : n ≤ 206
  · exact balanced_57_195 (by omega) h206
  by_cases h218 : n ≤ 218
  · exact balanced_57_207 (by omega) h218
  exact balanced_57_219 (by omega) hm

theorem balanced_58_174 {n : Nat} (hl : 174 ≤ n) (hm : n ≤ 185) :
    Balanced n 58 :=
  rectInterval (u := 56) (hi := 3070609578529107968988200404959753) (bs :=
      [(2, 28, 29), (4, 28, 29), (12, 28, 29), (84, 28, 29), (435, 28, 29), (6270, 28, 29),
       (101137, 28, 29), (7904680, 28, 29), (735741600, 28, 29), (217506548955, 28, 29),
       (91217701146496, 28, 29), (66817499740360632, 28, 29), (38767714222673566084, 28, 29),
       (16962578279724750520200, 28, 29), (5508997465230287901119312, 28, 29),
       (979190913889962656326222463, 28, 29), (83205679660445583282139621992, 28, 29),
       (3127919561949415479166863662790, 28, 29), (56807035583568125727014388742862, 28, 29),
       (707138100528188096413862427548143, 28, 29), (3070609578529107968988200404959753, 28,
       29)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_58_186 {n : Nat} (hl : 186 ≤ n) (hm : n ≤ 197) :
    Balanced n 58 :=
  rectInterval (u := 58) (hi := 3070609578529107968988200404956360) (bs :=
      [(11993924554976, 1, 1), (2436983135253454788000, 16, 17), (2807417919075906372639273000,
       21, 21), (45446919055970796348491653757520, 22, 23), (3070609578529107968988200404956360,
       23, 24)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_58_198 {n : Nat} (hl : 198 ≤ n) (hm : n ≤ 209) :
    Balanced n 58 :=
  rectInterval (u := 58) (hi := 3070609578529107968988200404956360) (bs :=
      [(227133581950939871480, 1, 1), (2536404344853131873193020640000, 15, 16),
       (3070609578529107968988200404956360, 19, 20)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_58_210 {n : Nat} (hl : 210 ≤ n) (hm : n ≤ 221) :
    Balanced n 58 :=
  rectInterval (u := 58) (hi := 3070609578529107968988200404956360) (bs :=
      [(57252086366779706330088888, 1, 1), (3070609578529107968988200404956360, 15, 15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_58_222 {n : Nat} (hl : 222 ≤ n) (hm : n ≤ 233) :
    Balanced n 58 :=
  rectInterval (u := 58) (hi := 3070609578529107968988200404956360) (bs :=
      [(1256616973021646334165082514520, 1, 1), (3070609578529107968988200404956360, 14, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_58 {n : Nat} (hl : 174 ≤ n) (hm : n ≤ 233) :
    Balanced n 58 := by
  by_cases h185 : n ≤ 185
  · exact balanced_58_174 (by omega) h185
  by_cases h197 : n ≤ 197
  · exact balanced_58_186 (by omega) h197
  by_cases h209 : n ≤ 209
  · exact balanced_58_198 (by omega) h209
  by_cases h221 : n ≤ 221
  · exact balanced_58_210 (by omega) h221
  exact balanced_58_222 (by omega) hm

theorem balanced_59_177 {n : Nat} (hl : 177 ≤ n) (hm : n ≤ 188) :
    Balanced n 59 :=
  rectInterval (u := 57) (hi := 12178349853827309571919303301016870) (bs :=
      [(2, 29, 29), (4, 29, 29), (12, 29, 29), (84, 29, 29), (450, 29, 29), (6498, 29, 29),
       (108112, 29, 29), (9159200, 29, 29), (837223200, 29, 29), (257021556512, 29, 29),
       (113585606420000, 29, 29), (100727757168480800, 29, 29), (83684981454296350440, 29, 29),
       (40936415822991202389512, 29, 29), (10433572058952278056298560, 29, 29),
       (2055020410758077514662310450, 29, 29), (215994902706283767004281725364, 29, 29),
       (9883125066767927732348777065800, 29, 29), (255194594284709808835825215709524, 29, 29),
       (3735985209980797541587875898166018, 29, 29), (12178349853827309571919303301016870, 29,
       29)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_59_189 {n : Nat} (hl : 189 ≤ n) (hm : n ≤ 200) :
    Balanced n 59 :=
  rectInterval (u := 59) (hi := 12178349853827309571919303301013360) (bs :=
      [(14564051245328, 1, 1), (4295690106457839739650, 17, 17), (6195337264283946668209652377,
       21, 21), (144223910381883091550302074603950, 23, 23),
       (12178349853827309571919303301013360, 24, 24)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_59_201 {n : Nat} (hl : 201 ≤ n) (hm : n ≤ 212) :
    Balanced n 59 :=
  rectInterval (u := 59) (hi := 12178349853827309571919303301013360) (bs :=
      [(324476545644199816400, 1, 1), (5210794647092523724491859233750, 16, 16),
       (12178349853827309571919303301013360, 20, 20)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_59_213 {n : Nat} (hl : 213 ≤ n) (hm : n ≤ 224) :
    Balanced n 59 :=
  rectInterval (u := 59) (hi := 12178349853827309571919303301013360) (bs :=
      [(94056999031138088970860316, 1, 1), (12178349853827309571919303301013360, 15, 15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_59_225 {n : Nat} (hl : 225 ≤ n) (hm : n ≤ 236) :
    Balanced n 59 :=
  rectInterval (u := 59) (hi := 12178349853827309571919303301013360) (bs :=
      [(2333717235611628906306581812680, 1, 1), (12178349853827309571919303301013360, 14, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_59_237 {n : Nat} (hl : 237 ≤ n) (hm : n ≤ 237) :
    Balanced n 59 :=
  rectInterval (u := 59) (hi := 12178349853827309571919303301013360) (bs :=
      [(11975377356263521079053981579329804, 0, 0), (12178349853827309571919303301013360, 14,
       14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_59 {n : Nat} (hl : 177 ≤ n) (hm : n ≤ 237) :
    Balanced n 59 := by
  by_cases h188 : n ≤ 188
  · exact balanced_59_177 (by omega) h188
  by_cases h200 : n ≤ 200
  · exact balanced_59_189 (by omega) h200
  by_cases h212 : n ≤ 212
  · exact balanced_59_201 (by omega) h212
  by_cases h224 : n ≤ 224
  · exact balanced_59_213 (by omega) h224
  by_cases h236 : n ≤ 236
  · exact balanced_59_225 (by omega) h236
  exact balanced_59_237 (by omega) hm

theorem balanced_60_180 {n : Nat} (hl : 180 ≤ n) (hm : n ≤ 192) :
    Balanced n 60 :=
  rectInterval (u := 58) (hi := 48307454420181661301946569760689958) (bs :=
      [(2, 29, 30), (4, 29, 30), (12, 29, 30), (84, 29, 30), (465, 29, 30), (6726, 29, 30),
       (115320, 29, 30), (9929600, 29, 30), (948852960, 29, 30), (301206860416, 29, 30),
       (140496657787200, 29, 30), (132860070351810340, 29, 30), (120492580338612025752, 29, 30),
       (75005170931611880675919, 29, 30), (25558595354013100587706520, 29, 30),
       (3849291804023573037756996700, 29, 30), (437475737752457312696859042228, 29, 30),
       (24369185742638356306413970816647, 29, 30), (669319524048335202939192600667396, 29, 30),
       (9830765949552768696777228569001627, 29, 30), (48307454420181661301946569760689958, 29,
       30)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_60_193 {n : Nat} (hl : 193 ≤ n) (hm : n ≤ 205) :
    Balanced n 60 :=
  rectInterval (u := 60) (hi := 48307454420181661301946569760686328) (bs :=
      [(94931670060640, 1, 1), (26432572766597467470000, 17, 17),
       (49777501549241473780207554000, 21, 22), (1346722943424035616877431890680000, 23, 23),
       (48307454420181661301946569760686328, 24, 24)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_60_206 {n : Nat} (hl : 206 ≤ n) (hm : n ≤ 218) :
    Balanced n 60 :=
  rectInterval (u := 60) (hi := 48307454420181661301946569760686328) (bs :=
      [(4828053358758659648688, 1, 1), (158505827891733729659472250470300, 16, 16),
       (48307454420181661301946569760686328, 20, 20)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_60_219 {n : Nat} (hl : 219 ≤ n) (hm : n ≤ 231) :
    Balanced n 60 :=
  rectInterval (u := 60) (hi := 48307454420181661301946569760686328) (bs :=
      [(2399230508167076408894513280, 1, 1), (48307454420181661301946569760686328, 15, 15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_60_232 {n : Nat} (hl : 232 ≤ n) (hm : n ≤ 241) :
    Balanced n 60 :=
  rectInterval (u := 60) (hi := 48307454420181661301946569760686328) (bs :=
      [(88341133907621747522464515877752, 1, 1), (48307454420181661301946569760686328, 14, 14)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_60 {n : Nat} (hl : 180 ≤ n) (hm : n ≤ 241) :
    Balanced n 60 := by
  by_cases h192 : n ≤ 192
  · exact balanced_60_180 (by omega) h192
  by_cases h205 : n ≤ 205
  · exact balanced_60_193 (by omega) h205
  by_cases h218 : n ≤ 218
  · exact balanced_60_206 (by omega) h218
  by_cases h231 : n ≤ 231
  · exact balanced_60_219 (by omega) h231
  exact balanced_60_232 (by omega) hm

theorem balanced_61_183 {n : Nat} (hl : 183 ≤ n) (hm : n ≤ 195) :
    Balanced n 61 :=
  rectInterval (u := 59) (hi := 191645966716130525165099506263710167) (bs :=
      [(2, 30, 30), (4, 30, 30), (12, 30, 30), (84, 30, 30), (480, 30, 30), (6962, 30, 30),
       (123008, 30, 30), (11271752, 30, 30), (1075366688, 30, 30), (352988185088, 30, 30),
       (196236988816968, 30, 30), (216371491162624512, 30, 30), (179679598690291794432, 30, 30),
       (151050627071598326346450, 30, 30), (70441400303525487064313888, 30, 30),
       (16519799395103845817775996450, 30, 30), (2118408636712483711000297473800, 30, 30),
       (96929769000869657553463842393608, 30, 30), (2457671572187674127093981209593360, 30, 30),
       (27074617339849167126755959821327012, 30, 30), (191645966716130525165099506263710167, 30,
       30)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_61_196 {n : Nat} (hl : 196 ≤ n) (hm : n ≤ 208) :
    Balanced n 61 :=
  rectInterval (u := 61) (hi := 191645966716130525165099506263706416) (bs :=
      [(116209458177680, 1, 1), (60511103478308685450402, 17, 17),
       (197550926736573675636265167000, 22, 22), (7597143633601070993223818680890150, 24, 24),
       (191645966716130525165099506263706416, 25, 25)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_61_209 {n : Nat} (hl : 209 ≤ n) (hm : n ≤ 221) :
    Balanced n 61 :=
  rectInterval (u := 61) (hi := 191645966716130525165099506263706416) (bs :=
      [(6992353140271162249824, 1, 1), (325255957087358989393074497760300, 16, 17),
       (191645966716130525165099506263706416, 20, 21)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_61_222 {n : Nat} (hl : 222 ≤ n) (hm : n ≤ 234) :
    Balanced n 61 :=
  rectInterval (u := 61) (hi := 191645966716130525165099506263706416) (bs :=
      [(4012506194693213994185651520, 1, 1), (191645966716130525165099506263706416, 15, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_61_235 {n : Nat} (hl : 235 ≤ n) (hm : n ≤ 245) :
    Balanced n 61 :=
  rectInterval (u := 61) (hi := 191645966716130525165099506263706416) (bs :=
      [(167543529824799865990880978388840, 1, 1), (191645966716130525165099506263706416, 15,
       15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_61 {n : Nat} (hl : 183 ≤ n) (hm : n ≤ 245) :
    Balanced n 61 := by
  by_cases h195 : n ≤ 195
  · exact balanced_61_183 (by omega) h195
  by_cases h208 : n ≤ 208
  · exact balanced_61_196 (by omega) h208
  by_cases h221 : n ≤ 221
  · exact balanced_61_209 (by omega) h221
  by_cases h234 : n ≤ 234
  · exact balanced_61_222 (by omega) h234
  exact balanced_61_235 (by omega) hm

theorem balanced_62_186 {n : Nat} (hl : 186 ≤ n) (hm : n ≤ 198) :
    Balanced n 62 :=
  rectInterval (u := 60) (hi := 760401738905937245009910944207613203) (bs :=
      [(2, 30, 31), (4, 30, 31), (12, 30, 31), (84, 30, 31), (496, 30, 31), (7198, 30, 31),
       (130944, 30, 31), (12341184, 30, 31), (1214123680, 30, 31), (442725403785, 30, 31),
       (359158712492448, 30, 31), (402749026590746373, 30, 31), (543382230295000112224, 30, 31),
       (510684925653677547769230, 30, 31), (261713398338408369996663001, 30, 31),
       (61371864542527115253239766940, 30, 31), (7864486878776901181528702624200, 30, 31),
       (498092300217728959453597493156613, 30, 31), (13324779092520297969945675676451536, 30,
       31), (196934890124459058553131674324259992, 30, 31),
       (760401738905937245009910944207613203, 30, 31)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_62_199 {n : Nat} (hl : 199 ≤ n) (hm : n ≤ 211) :
    Balanced n 62 :=
  rectInterval (u := 62) (hi := 760401738905937245009910944207609328) (bs :=
      [(141814932013440, 1, 1), (132298160780497847754528, 17, 18),
       (542023653254994386096529728925, 22, 22), (20370443245597643290692334107520000, 24, 24),
       (760401738905937245009910944207609328, 25, 25)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_62_212 {n : Nat} (hl : 212 ≤ n) (hm : n ≤ 224) :
    Balanced n 62 :=
  rectInterval (u := 62) (hi := 760401738905937245009910944207609328) (bs :=
      [(10073729100390657478560, 1, 1), (656574249513356716285610244988988, 17, 17),
       (760401738905937245009910944207609328, 21, 21)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_62_225 {n : Nat} (hl : 225 ≤ n) (hm : n ≤ 237) :
    Balanced n 62 :=
  rectInterval (u := 62) (hi := 760401738905937245009910944207609328) (bs :=
      [(6664840797964999515765997440, 1, 1), (760401738905937245009910944207609328, 16, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_62_238 {n : Nat} (hl : 238 ≤ n) (hm : n ≤ 249) :
    Balanced n 62 :=
  rectInterval (u := 62) (hi := 760401738905937245009910944207609328) (bs :=
      [(315209013738182798728606586460360, 1, 1), (760401738905937245009910944207609328, 15,
       15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_62 {n : Nat} (hl : 186 ≤ n) (hm : n ≤ 249) :
    Balanced n 62 := by
  by_cases h198 : n ≤ 198
  · exact balanced_62_186 (by omega) h198
  by_cases h211 : n ≤ 211
  · exact balanced_62_199 (by omega) h211
  by_cases h224 : n ≤ 224
  · exact balanced_62_212 (by omega) h224
  by_cases h237 : n ≤ 237
  · exact balanced_62_225 (by omega) h237
  exact balanced_62_238 (by omega) hm

theorem balanced_63_189 {n : Nat} (hl : 189 ≤ n) (hm : n ≤ 201) :
    Balanced n 63 :=
  rectInterval (u := 61) (hi := 3017467217880703353213932318284168000) (bs :=
      [(2, 31, 31), (4, 31, 31), (12, 31, 31), (84, 31, 31), (512, 31, 31), (7442, 31, 31),
       (139392, 31, 31), (14066208, 31, 31), (1370784800, 31, 31), (645561574088, 31, 31),
       (568380282087200, 31, 31), (613619656871161122, 31, 31), (949055169631393594952, 31, 31),
       (1001451657225104635118472, 31, 31), (461720776150598846725779968, 31, 31),
       (106941427736495893182259565512, 31, 31), (15182433095477533730521107984200, 31, 31),
       (1136148364560899196188073336824072, 31, 31), (31252774913108365468540639991333944, 31,
       31), (419813062848086346241057081291376450, 31, 31),
       (3017467217880703353213932318284168000, 31, 31)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_63_202 {n : Nat} (hl : 202 ≤ n) (hm : n ≤ 214) :
    Balanced n 63 :=
  rectInterval (u := 63) (hi := 3017467217880703353213932318284164000) (bs :=
      [(172541500616352, 1, 1), (229428592045263608824008, 18, 18),
       (1153447772023632068628900585750, 23, 23), (41549369818039947672671469513816000, 24, 25),
       (3017467217880703353213932318284164000, 26, 26)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_63_215 {n : Nat} (hl : 215 ≤ n) (hm : n ≤ 227) :
    Balanced n 63 :=
  rectInterval (u := 63) (hi := 3017467217880703353213932318284164000) (bs :=
      [(14439011710559942385936, 1, 1), (1276241561065599018180325549781400, 17, 17),
       (3017467217880703353213932318284164000, 21, 21)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_63_228 {n : Nat} (hl : 228 ≤ n) (hm : n ≤ 240) :
    Balanced n 63 :=
  rectInterval (u := 63) (hi := 3017467217880703353213932318284164000) (bs :=
      [(10996987316642249201013895776, 1, 1), (3017467217880703353213932318284164000, 16, 16)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_63_241 {n : Nat} (hl : 241 ≤ n) (hm : n ≤ 253) :
    Balanced n 63 :=
  rectInterval (u := 63) (hi := 3017467217880703353213932318284164000) (bs :=
      [(588390158977941224293398961392672, 1, 1), (3017467217880703353213932318284164000, 15,
       15)])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_63 {n : Nat} (hl : 189 ≤ n) (hm : n ≤ 253) :
    Balanced n 63 := by
  by_cases h201 : n ≤ 201
  · exact balanced_63_189 (by omega) h201
  by_cases h214 : n ≤ 214
  · exact balanced_63_202 (by omega) h214
  by_cases h227 : n ≤ 227
  · exact balanced_63_215 (by omega) h227
  by_cases h240 : n ≤ 240
  · exact balanced_63_228 (by omega) h240
  exact balanced_63_241 (by omega) hm

end KneserGrundy.Finite
