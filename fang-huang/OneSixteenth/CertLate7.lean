module
public import OneSixteenth.CertCell

@[expose] public section

set_option Elab.async false


/-! Generated integer witnesses for exceptional pairs. Lean checks their validity. -/
namespace FangHuang

def lateB67_34 : List Piece := [.far 3980 1000 33 ⟨1,23060948811319848,36697617802746192,0,890457416385707,[],[(1,248072602566),(52,2373),(53,12154),(54,12264),(61,442025586),(62,67262128694),(63,1091732007600),(64,11257292714070),(65,353606683542830),(66,26553583413857036)]⟩]
theorem lateB67_34_ok : lateCheck 67 34 lateB67_34 = true := by decide +kernel
def lateB67 : ℕ × List (ℕ × List Piece) := (67, [(34, lateB67_34)])
theorem lateB67_ok : lateRow lateB67 = true :=
  lateRow_cons (by decide) lateB67_34_ok <| lateRow_nil (by decide)

def lateB70_24 : List Piece := [.far 3980 1000 33 ⟨1,153133353414122539,1148564545495889,0,195811389238697,[],[(67,3142437256748),(68,225590186488548),(69,8635902547145029)]⟩]
theorem lateB70_24_ok : lateCheck 70 24 lateB70_24 = true := by decide +kernel
def lateB70 : ℕ × List (ℕ × List Piece) := (70, [(24, lateB70_24)])
theorem lateB70_ok : lateRow lateB70 = true :=
  lateRow_cons (by decide) lateB70_24_ok <| lateRow_nil (by decide)

def lateB72_24 : List Piece := [.far 3980 1000 33 ⟨1,372797192529204923,2342776264212488,0,429958775992784,[],[(69,5163563478861),(70,467516570548122),(71,20100170960081364)]⟩]
theorem lateB72_24_ok : lateCheck 72 24 lateB72_24 = true := by decide +kernel
def lateB72 : ℕ × List (ℕ × List Piece) := (72, [(24, lateB72_24)])
theorem lateB72_ok : lateRow lateB72 = true :=
  lateRow_cons (by decide) lateB72_24_ok <| lateRow_nil (by decide)

def lateB74_24 : List Piece := [.far 3980 1000 33 ⟨1,874613552880682628,4670857531343261,0,918471160438316,[],[(71,8055173473481),(72,944809990530633),(73,44898778688186184)]⟩]
theorem lateB74_24_ok : lateCheck 74 24 lateB74_24 = true := by decide +kernel
def lateB74 : ℕ × List (ℕ × List Piece) := (74, [(24, lateB74_24)])
theorem lateB74_ok : lateRow lateB74 = true :=
  lateRow_cons (by decide) lateB74_24_ok <| lateRow_nil (by decide)

def lateB76_24 : List Piece := [.far 3980 1000 33 ⟨1,1984288471533874448,9114619786785252,0,1912381637192618,[],[(73,11752013134193),(74,1865259789741969),(75,96838737928586160)]⟩]
theorem lateB76_24_ok : lateCheck 76 24 lateB76_24 = true := by decide +kernel
def lateB76 : ℕ × List (ℕ × List Piece) := (76, [(24, lateB76_24)])
theorem lateB76_ok : lateRow lateB76 = true :=
  lateRow_cons (by decide) lateB76_24_ok <| lateRow_nil (by decide)

def lateB78_24 : List Piece := [.far 3980 1000 33 ⟨1,4366190018487194541,17429951240091458,0,3887685190878780,[],[(75,15546813822017),(76,3603067120173269),(77,202562404689581568)]⟩]
theorem lateB78_24_ok : lateCheck 78 24 lateB78_24 = true := by decide +kernel
def lateB78 : ℕ × List (ℕ × List Piece) := (78, [(24, lateB78_24)])
theorem lateB78_ok : lateRow lateB78 = true :=
  lateRow_cons (by decide) lateB78_24_ok <| lateRow_nil (by decide)

def lateB80_24 : List Piece := [.far 3980 1000 33 ⟨1,9340913334115214798,32701430859753132,0,7728231688778172,[],[(77,17238706081661),(78,6819644442269003),(79,412311756173835968)]⟩]
theorem lateB80_24_ok : lateCheck 80 24 lateB80_24 = true := by decide +kernel
def lateB80 : ℕ × List (ℕ × List Piece) := (80, [(24, lateB80_24)])
theorem lateB80_ok : lateRow lateB80 = true :=
  lateRow_cons (by decide) lateB80_24_ok <| lateRow_nil (by decide)

def lateB81_23 : List Piece := [.far 3980 1000 33 ⟨100000000,615434065470024363287244384,1718078732856068891738112,0,403618845701211586297856,[],[(47,140),(49,2303),(70,30336526642500),(75,1052880405895241600),(80,1111901624893265164632064)]⟩]
theorem lateB81_23_ok : lateCheck 81 23 lateB81_23 = true := by decide +kernel
def lateB81 : ℕ × List (ℕ × List Piece) := (81, [(23, lateB81_23)])
theorem lateB81_ok : lateRow lateB81 = true :=
  lateRow_cons (by decide) lateB81_23_ok <| lateRow_nil (by decide)

def lateB82_24 : List Piece := [.far 3980 1000 33 ⟨1,19471489297441271088,60257214204460632,0,15043328371822554,[],[(79,11490468391683),(80,12663787118278624),(81,818858825839345280)]⟩]
theorem lateB82_24_ok : lateCheck 82 24 lateB82_24 = true := by decide +kernel
def lateB82 : ℕ × List (ℕ × List Piece) := (82, [(24, lateB82_24)])
theorem lateB82_ok : lateRow lateB82 = true :=
  lateRow_cons (by decide) lateB82_24_ok <| lateRow_nil (by decide)

def lateB83_23 : List Piece := [.far 3980 1000 33 ⟨100000000,1216506026914808682745431342,3041850457406938571341824,0,752361364006900464615424,[],[(49,383),(51,889),(72,42380425573177),(77,1650125051083935232),(82,877594390461750884433920)]⟩]
theorem lateB83_23_ok : lateCheck 83 23 lateB83_23 = true := by decide +kernel
def lateB83 : ℕ × List (ℕ × List Piece) := (83, [(23, lateB83_23)])
theorem lateB83_ok : lateRow lateB83 = true :=
  lateRow_cons (by decide) lateB83_23_ok <| lateRow_nil (by decide)

def lateB85_23 : List Piece := [.far 3980 1000 33 ⟨100000000,2348167103007956064201356464,5299378114932617991159808,0,1377715507102410474520576,[],[(51,455),(53,85),(74,58325504114962),(79,2472732008183531520),(81,25126667897405222912)]⟩]
theorem lateB85_23_ok : lateCheck 85 23 lateB85_23 = true := by decide +kernel
def lateB85 : ℕ × List (ℕ × List Piece) := (85, [(23, lateB85_23)])
theorem lateB85_ok : lateRow lateB85 = true :=
  lateRow_cons (by decide) lateB85_23_ok <| lateRow_nil (by decide)

def lateB86_23 : List Piece := [.far 3980 1000 33 ⟨100000000,3221694207315407789031247370,6900643794884990085365760,0,1863484627863594013294592,[],[(51,113),(53,389),(74,8593581555875),(83,26021017055157515452416),(85,16731246450412442456424448)]⟩]
theorem lateB86_23_ok : lateCheck 86 23 lateB86_23 = true := by decide +kernel
def lateB86 : ℕ × List (ℕ × List Piece) := (86, [(23, lateB86_23)])
theorem lateB86_ok : lateRow lateB86 = true :=
  lateRow_cons (by decide) lateB86_23_ok <| lateRow_nil (by decide)

def lateB87_22 : List Piece := [.far 3980 1000 33 ⟨1,15948591893568985157,25243764839540432,0,8594748814788781,[],[(85,3914670539764456),(86,532365310010137280)]⟩]
theorem lateB87_22_ok : lateCheck 87 22 lateB87_22 = true := by decide +kernel
def lateB87 : ℕ × List (ℕ × List Piece) := (87, [(22, lateB87_22)])
theorem lateB87_ok : lateRow lateB87 = true :=
  lateRow_cons (by decide) lateB87_22_ok <| lateRow_nil (by decide)

def lateB88_23 : List Piece := [.far 3980 1000 33 ⟨100000000,6049245626014736311588310370,11744171824772550351650816,0,3328992619302274706964480,[],[(53,155),(55,43),(76,11136443469043),(85,39020950349816021385216),(87,42482250176004671525617664)]⟩]
theorem lateB88_23_ok : lateCheck 88 23 lateB88_23 = true := by decide +kernel
def lateB88 : ℕ × List (ℕ × List Piece) := (88, [(23, lateB88_23)])
theorem lateB88_ok : lateRow lateB88 = true :=
  lateRow_cons (by decide) lateB88_23_ok <| lateRow_nil (by decide)

def lateB89_22 : List Piece := [.far 3980 1000 33 ⟨1,28730185006111396563,41469326213724264,0,14731151468401406,[],[(87,6102865876760816),(88,907513066681416960)]⟩]
theorem lateB89_22_ok : lateCheck 89 22 lateB89_22 = true := by decide +kernel
def lateB89 : ℕ × List (ℕ × List Piece) := (89, [(22, lateB89_22)])
theorem lateB89_ok : lateRow lateB89 = true :=
  lateRow_cons (by decide) lateB89_22_ok <| lateRow_nil (by decide)

def lateB90_22 : List Piece := [.far 3980 1000 33 ⟨1,38319823851418355321,52899914048241000,0,19182380361587480,[],[(88,7587438502768023),(89,1177869679499793664)]⟩]
theorem lateB90_22_ok : lateCheck 90 22 lateB90_22 = true := by decide +kernel
def lateB90 : ℕ × List (ℕ × List Piece) := (90, [(22, lateB90_22)])
theorem lateB90_ok : lateRow lateB90 = true :=
  lateRow_cons (by decide) lateB90_22_ok <| lateRow_nil (by decide)

def lateB91_21 : List Piece := [.far 3980 1000 33 ⟨100000000000,1668372465119178341580317758224,1956482439703590670363000832,0,708564286173635886679326720,[(91,31353422713259236712842788864)],[(55,4033),(57,3229),(80,12946922511528616),(87,246056616688511958908928),(89,32971097855502217895739392)]⟩]
theorem lateB91_21_ok : lateCheck 91 21 lateB91_21 = true := by decide +kernel
def lateB91 : ℕ × List (ℕ × List Piece) := (91, [(21, lateB91_21)])
theorem lateB91_ok : lateRow lateB91 = true :=
  lateRow_cons (by decide) lateB91_21_ok <| lateRow_nil (by decide)

def lateB92_22 : List Piece := [.far 3980 1000 33 ⟨1,67361232578487689488,85302669130494944,0,32193318539103396,[],[(90,11632522929024128),(91,1962011824252833024)]⟩]
theorem lateB92_22_ok : lateCheck 92 22 lateB92_22 = true := by decide +kernel
def lateB92 : ℕ × List (ℕ × List Piece) := (92, [(22, lateB92_22)])
theorem lateB92_ok : lateRow lateB92 = true :=
  lateRow_cons (by decide) lateB92_22_ok <| lateRow_nil (by decide)

def lateB93_20 : List Piece := [.far 3980 1000 33 ⟨1,8173796450592826441,6855397161243591,0,3155982989966266,[],[(91,726045514435128),(92,188993219415094048)]⟩]
theorem lateB93_20_ok : lateCheck 93 20 lateB93_20 = true := by decide +kernel
def lateB93 : ℕ × List (ℕ × List Piece) := (93, [(20, lateB93_20)])
theorem lateB93_ok : lateRow lateB93 = true :=
  lateRow_cons (by decide) lateB93_20_ok <| lateRow_nil (by decide)

def lateB94_21 : List Piece := [.far 3980 1000 33 ⟨10000000000,363218045820519258300202492780,370846476320128910812512256,0,146801504215498760254390272,[(93,139431170112213814316367872)],[(57,105),(59,150),(82,232970110500335),(91,1057183997779640110284800),(93,3828040521167878563930570752)]⟩]
theorem lateB94_21_ok : lateCheck 94 21 lateB94_21 = true := by decide +kernel
def lateB94 : ℕ × List (ℕ × List Piece) := (94, [(21, lateB94_21)])
theorem lateB94_ok : lateRow lateB94 = true :=
  lateRow_cons (by decide) lateB94_21_ok <| lateRow_nil (by decide)

def lateB95_19 : List Piece := [.far 3980 1000 33 ⟨1000000000000,3556999362642296314082561845154,2406148337361286897086758912,0,1171186762106258747400650752,[(95,162573633649565885499090927616)],[(59,1322),(84,14881192044540754),(91,296496428713832882372608),(93,209237823736612391867121664)]⟩]
theorem lateB95_19_ok : lateCheck 95 19 lateB95_19 = true := by decide +kernel
def lateB95 : ℕ × List (ℕ × List Piece) := (95, [(19, lateB95_19)])
theorem lateB95_ok : lateRow lateB95 = true :=
  lateRow_cons (by decide) lateB95_19_ok <| lateRow_nil (by decide)

def lateB96_20 : List Piece := [.far 3980 1000 33 ⟨1,16771088599115983230,12583625951865702,0,6104638655912714,[],[(94,1225271786886543),(95,358763326653740544)]⟩]
theorem lateB96_20_ok : lateCheck 96 20 lateB96_20 = true := by decide +kernel
def lateB96 : ℕ × List (ℕ × List Piece) := (96, [(20, lateB96_20)])
theorem lateB96_ok : lateRow lateB96 = true :=
  lateRow_cons (by decide) lateB96_20_ok <| lateRow_nil (by decide)

def lateB97_17 : List Piece := [.far 3980 1000 33 ⟨1000000000000000,301226212762526263464041305884352,127764202673245411200200605696,0,79731948187311641942208544768,[(97,13705527821137466919131256193024)],[(59,724),(61,34629),(86,796711086417797248),(95,38374895507442266708994162688)]⟩]
theorem lateB97_17_ok : lateCheck 97 17 lateB97_17 = true := by decide +kernel
def lateB97_18 : List Piece := [.far 3980 1000 33 ⟨1,1331167213208778551,664616975403035,0,393730109475388,[],[(95,36227191065157),(96,22717703288453480)]⟩]
theorem lateB97_18_ok : lateCheck 97 18 lateB97_18 = true := by decide +kernel
def lateB97 : ℕ × List (ℕ × List Piece) := (97, [(17, lateB97_17), (18, lateB97_18)])
theorem lateB97_ok : lateRow lateB97 = true :=
  lateRow_cons (by decide) lateB97_17_ok <| lateRow_cons (by decide) lateB97_18_ok <| lateRow_nil (by decide)

def lateB98_19 : List Piece := [.far 3980 1000 33 ⟨10000000000000,68514248844503092929414470270336,40842807130801577977402359808,0,21608559304031087843856089088,[(97,36028365586383666981208326144)],[(61,3572),(86,22179376547950448),(95,97908306621261754977484800),(97,811572259787263006056705425408)]⟩]
theorem lateB98_19_ok : lateCheck 98 19 lateB98_19 = true := by decide +kernel
def lateB98 : ℕ × List (ℕ × List Piece) := (98, [(19, lateB98_19)])
theorem lateB98_ok : lateRow lateB98 = true :=
  lateRow_cons (by decide) lateB98_19_ok <| lateRow_nil (by decide)

def lateB99_16 : List Piece := [.far 3980 1000 33 ⟨1,89353845672919712,28353559994085,0,21021501725171,[],[(98,1163245154752533)]⟩]
theorem lateB99_16_ok : lateCheck 99 16 lateB99_16 = true := by decide +kernel
def lateB99_17 : List Piece := [.far 3980 1000 33 ⟨100000000000000,43939032861970534801668025913264,17348873785524755415967989760,0,11278189457682154099325272064,[(99,2043899524354597463636255440896)],[(61,256),(63,1347),(86,51238411776029),(88,87899781923580736),(97,5413787517189262605601996800)]⟩]
theorem lateB99_17_ok : lateCheck 99 17 lateB99_17 = true := by decide +kernel
def lateB99 : ℕ × List (ℕ × List Piece) := (99, [(16, lateB99_16), (17, lateB99_17)])
theorem lateB99_ok : lateRow lateB99 = true :=
  lateRow_cons (by decide) lateB99_16_ok <| lateRow_cons (by decide) lateB99_17_ok <| lateRow_nil (by decide)

def lateB100_17 : List Piece := [.far 3980 1000 33 ⟨100000000000000,52794673939171634191810892309370,19380355745843402976790577152,0,13471970509730637312058982400,[(99,31791706488384288369395367936)],[(63,772),(65,558),(88,11878373312673788),(97,30692618496063969268072448),(99,681397684410490937504880918528)]⟩]
theorem lateB100_17_ok : lateCheck 100 17 lateB100_17 = true := by decide +kernel
def lateB100_18 : List Piece := [.far 3980 1000 33 ⟨1,2432617438668149900,1102366946665639,0,683912957678344,[],[(98,49999223945124),(99,38871815648489864)]⟩]
theorem lateB100_18_ok : lateCheck 100 18 lateB100_18 = true := by decide +kernel
def lateB100 : ℕ × List (ℕ × List Piece) := (100, [(17, lateB100_17), (18, lateB100_18)])
theorem lateB100_ok : lateRow lateB100 = true :=
  lateRow_cons (by decide) lateB100_17_ok <| lateRow_cons (by decide) lateB100_18_ok <| lateRow_nil (by decide)

def lateB101_14 : List Piece := [.far 3980 1000 33 ⟨1,3931553947307840,776435242868,0,729435244197,[],[(100,33156147463504)]⟩]
theorem lateB101_14_ok : lateCheck 101 14 lateB101_14 = true := by decide +kernel
def lateB101_15 : List Piece := [.far 3980 1000 33 ⟨1000000000000000,23189737016233684687317854592888,5289911962510632228621385728,0,4795831540176608327830077440,[(101,1429348074723382911976748351488)],[(65,374),(67,127),(90,37248790728988344),(99,2830142001620301721404178432)]⟩]
theorem lateB101_15_ok : lateCheck 101 15 lateB101_15 = true := by decide +kernel
def lateB101 : ℕ × List (ℕ × List Piece) := (101, [(14, lateB101_14), (15, lateB101_15)])
theorem lateB101_ok : lateRow lateB101 = true :=
  lateRow_cons (by decide) lateB101_14_ok <| lateRow_cons (by decide) lateB101_15_ok <| lateRow_nil (by decide)

def lateB102_16 : List Piece := [.far 3980 1000 33 ⟨1,149188210906105000,43346619442297,0,33522565400857,[],[(101,1791282120656488)]⟩]
theorem lateB102_16_ok : lateCheck 102 16 lateB102_16 = true := by decide +kernel
def lateB102_17 : List Piece := [.far 3980 1000 33 ⟨1000000000000000,759550816353231810939359040908214,256454116735446078696410054656,0,188659397710304619093829877760,[(101,496997146875059986761877815296)],[(65,5445),(90,139498037545760608),(99,850428487369672077709672448),(101,8249390754176190337696076398592)]⟩]
theorem lateB102_17_ok : lateCheck 102 17 lateB102_17 = true := by decide +kernel
def lateB102 : ℕ × List (ℕ × List Piece) := (102, [(16, lateB102_16), (17, lateB102_17)])
theorem lateB102_ok : lateRow lateB102 = true :=
  lateRow_cons (by decide) lateB102_16_ok <| lateRow_cons (by decide) lateB102_17_ok <| lateRow_nil (by decide)

def lateB103_11 : List Piece := [.far 3980 1000 33 ⟨1000000000000000000,13781187282463432945893585239144,669673837319209879534043136,0,1811458912122403344269443072,[(103,1059900696659686603458183430144)],[(69,105),(71,1097),(92,16722188446051320),(101,1591319240212796384068239360)]⟩]
theorem lateB103_11_ok : lateCheck 103 11 lateB103_11 = true := by decide +kernel
def lateB103_12 : List Piece := [.far 3980 1000 33 ⟨1,110182742466719,13038477287,0,15867783668,[],[(102,577010315215)]⟩]
theorem lateB103_12_ok : lateCheck 103 12 lateB103_12 = true := by decide +kernel
def lateB103_13 : List Piece := [.far 3980 1000 33 ⟨100000000000000000,79426652974245342352279079146584,9251176011018198144688062464,0,13079047199358681139355058176,[(103,5664425664142570959974793478144)],[(67,166),(69,1447),(92,99314474850297120),(101,9413340049317104996289871872)]⟩]
theorem lateB103_13_ok : lateCheck 103 13 lateB103_13 = true := by decide +kernel
def lateB103_14 : List Piece := [.far 3980 1000 33 ⟨1,5240793028829364,980317587520,0,945378945996,[],[(102,42016842044268)]⟩]
theorem lateB103_14_ok : lateCheck 103 14 lateB103_14 = true := by decide +kernel
def lateB103 : ℕ × List (ℕ × List Piece) := (103, [(11, lateB103_11), (12, lateB103_12), (13, lateB103_13), (14, lateB103_14)])
theorem lateB103_ok : lateRow lateB103 = true :=
  lateRow_cons (by decide) lateB103_11_ok <| lateRow_cons (by decide) lateB103_12_ok <| lateRow_cons (by decide) lateB103_13_ok <| lateRow_cons (by decide) lateB103_14_ok <| lateRow_nil (by decide)

def lateB104_14 : List Piece := [.far 3980 1000 33 ⟨1,6036516481253088,1099525962807,0,1074026018547,[],[(103,47209934881200)]⟩]
theorem lateB104_14_ok : lateCheck 104 14 lateB104_14 = true := by decide +kernel
def lateB104_15 : List Piece := [.far 3980 1000 33 ⟨10000000000000000,368508433901544443299788925136695,73847265045750703668303233024,0,73612513390543395520618954752,[(103,223883502504751045174869622784)],[(67,866),(69,201),(92,44581741797608896),(103,4839077892159973734337535279104)]⟩]
theorem lateB104_15_ok : lateCheck 104 15 lateB104_15 = true := by decide +kernel
def lateB104_16 : List Piece := [.far 3980 1000 33 ⟨1,207966438256032064,57095350776513,0,45372033093957,[],[(103,2370180833266394)]⟩]
theorem lateB104_16_ok : lateCheck 104 16 lateB104_16 = true := by decide +kernel
def lateB104 : ℕ × List (ℕ × List Piece) := (104, [(14, lateB104_14), (15, lateB104_15), (16, lateB104_16)])
theorem lateB104_ok : lateRow lateB104 = true :=
  lateRow_cons (by decide) lateB104_14_ok <| lateRow_cons (by decide) lateB104_15_ok <| lateRow_cons (by decide) lateB104_16_ok <| lateRow_nil (by decide)

def lateB105_8 : List Piece := [.far 3980 1000 33 ⟨1,15919073826,562096,0,1280541,[],[(104,26402915)]⟩]
theorem lateB105_8_ok : lateCheck 105 8 lateB105_8 = true := by decide +kernel
def lateB105_9 : List Piece := [.far 3980 1000 33 ⟨100000000000000000000,18406998486950213070281784848544,27569383541460964030283776,0,1821252236815941292437536768,[(105,1374588191732731543540021067776)],[(73,595),(75,1764),(94,16298063430860852),(103,1889985926357302392085544960)]⟩]
theorem lateB105_9_ok : lateCheck 105 9 lateB105_9 = true := by decide +kernel
def lateB105_10 : List Piece := [.far 3980 1000 33 ⟨1,1883357647036,125470515,0,204962057,[],[(104,5733204400)]⟩]
theorem lateB105_10_ok : lateCheck 105 10 lateB105_10 = true := by decide +kernel
def lateB105_11 : List Piece := [.far 3980 1000 33 ⟨10000000000000000000,170404598385469257292103645873280,7395886900496790437243125760,0,21892464139241581209869877248,[(105,12834436579310712916535232430080)],[(71,1204),(73,3175),(94,162802998312127328),(103,18978636209795969065609592832)]⟩]
theorem lateB105_11_ok : lateCheck 105 11 lateB105_11 = true := by decide +kernel
def lateB105 : ℕ × List (ℕ × List Piece) := (105, [(8, lateB105_8), (9, lateB105_9), (10, lateB105_10), (11, lateB105_11)])
theorem lateB105_ok : lateRow lateB105 = true :=
  lateRow_cons (by decide) lateB105_8_ok <| lateRow_cons (by decide) lateB105_9_ok <| lateRow_cons (by decide) lateB105_10_ok <| lateRow_cons (by decide) lateB105_11_ok <| lateRow_nil (by decide)

def lateB106_11 : List Piece := [.far 3980 1000 33 ⟨100000000000000000000,1890595786292280578758120229974418,75913450949182629843379945472,0,240847639089262681380635017216,[(105,1322841341837072544541087629312)],[(71,1793),(73,22690),(94,170266014335645248),(105,21577630019235462609748271038464)]⟩]
theorem lateB106_11_ok : lateCheck 106 11 lateB106_11 = true := by decide +kernel
def lateB106_12 : List Piece := [.far 3980 1000 33 ⟨1,156470058538226,17183004692,0,21682596827,[],[(105,763471719267)]⟩]
theorem lateB106_12_ok : lateCheck 106 12 lateB106_12 = true := by decide +kernel
def lateB106_13 : List Piece := [.far 3980 1000 33 ⟨100000000000000000,116607416557503714699275021380044,11779848962882863567353151488,0,18584490115487332347290845184,[(105,77193553438768697963169447936)],[(69,34),(71,306),(94,10806600292698150),(105,1427077232961138262815098798080)]⟩]
theorem lateB106_13_ok : lateCheck 106 13 lateB106_13 = true := by decide +kernel
def lateB106_14 : List Piece := [.far 3980 1000 33 ⟨1,7972331327578560,1378328148408,0,1380683079078,[],[(105,59384218454960)]⟩]
theorem lateB106_14_ok : lateCheck 106 14 lateB106_14 = true := by decide +kernel
def lateB106 : ℕ × List (ℕ × List Piece) := (106, [(11, lateB106_11), (12, lateB106_12), (13, lateB106_13), (14, lateB106_14)])
theorem lateB106_ok : lateRow lateB106 = true :=
  lateRow_cons (by decide) lateB106_11_ok <| lateRow_cons (by decide) lateB106_12_ok <| lateRow_cons (by decide) lateB106_13_ok <| lateRow_cons (by decide) lateB106_14_ok <| lateRow_nil (by decide)

def lateB107_6 : List Piece := [.far 3980 1000 33 ⟨1,83090746,1222,0,4451,[],[(106,58950)]⟩]
theorem lateB107_6_ok : lateCheck 107 6 lateB107_6 = true := by decide +kernel
def lateB107_7 : List Piece := [.far 3980 1000 33 ⟨1000000000000000000000000,1339439063844279595078947378474512,0,0,91068340583931608835855220736,[(107,52366238054340371689993203089408)],[(73,3576),(94,2518713772318464),(96,351387276226539840),(105,69410844218284498269073571840)]⟩]
theorem lateB107_7_ok : lateCheck 107 7 lateB107_7 = true := by decide +kernel
def lateB107_8 : List Piece := [.far 3980 1000 33 ⟨1,18369071700,620436,0,1444431,[],[(106,29180415)]⟩]
theorem lateB107_8_ok : lateCheck 107 8 lateB107_8 = true := by decide +kernel
def lateB107 : ℕ × List (ℕ × List Piece) := (107, [(6, lateB107_6), (7, lateB107_7), (8, lateB107_8)])
theorem lateB107_ok : lateRow lateB107 = true :=
  lateRow_cons (by decide) lateB107_6_ok <| lateRow_cons (by decide) lateB107_7_ok <| lateRow_cons (by decide) lateB107_8_ok <| lateRow_nil (by decide)

def lateB108_8 : List Piece := [.far 3980 1000 33 ⟨1,19710633788,651369,0,1532709,[],[(107,30654173)]⟩]
theorem lateB108_8_ok : lateCheck 108 8 lateB108_8 = true := by decide +kernel
def lateB108_9 : List Piece := [.far 3980 1000 33 ⟨1000000000000000000000,235198048330191987481955595158955,0,0,22566366546146394831323136000,[(107,146486672576453269833228746752)],[(75,1517),(96,12842145352069170),(98,131383170000954928),(107,2278214831435928879311106342912)]⟩]
theorem lateB108_9_ok : lateCheck 108 9 lateB108_9 = true := by decide +kernel
def lateB108_10 : List Piece := [.far 3980 1000 33 ⟨1,2486356168548,154535319,0,261116080,[],[(107,7081114040)]⟩]
theorem lateB108_10_ok : lateCheck 108 10 lateB108_10 = true := by decide +kernel
def lateB108_11 : List Piece := [.far 3980 1000 33 ⟨100000000000000000000,2322460214738801377450288167541091,83638106302609613415409254400,0,289270266893824150305350090752,[(107,1554614889543334692599585832960)],[(73,2206),(75,6841),(96,161930056919609632),(107,25935470451243525119364911071232)]⟩]
theorem lateB108_11_ok : lateCheck 108 11 lateB108_11 = true := by decide +kernel
def lateB108_12 : List Piece := [.far 3980 1000 33 ⟨1,196485894065372,20559945611,0,26558898393,[],[(107,915824082507)]⟩]
theorem lateB108_12_ok : lateCheck 108 12 lateB108_12 = true := by decide +kernel
def lateB108 : ℕ × List (ℕ × List Piece) := (108, [(8, lateB108_8), (9, lateB108_9), (10, lateB108_10), (11, lateB108_11), (12, lateB108_12)])
theorem lateB108_ok : lateRow lateB108 = true :=
  lateRow_cons (by decide) lateB108_8_ok <| lateRow_cons (by decide) lateB108_9_ok <| lateRow_cons (by decide) lateB108_10_ok <| lateRow_cons (by decide) lateB108_11_ok <| lateRow_cons (by decide) lateB108_12_ok <| lateRow_nil (by decide)

def lateB109_5 : List Piece := [.far 3980 1000 33 ⟨100000000000000000000000000000,458958624898443171509276691760199112,0,0,19142982460444924362907096973312,[(109,7996276164037471571133968873947136)],[(71,2434),(73,59082),(96,981995463825503744),(107,9662326729043835565085678370816)]⟩]
theorem lateB109_5_ok : lateCheck 109 5 lateB109_5 = true := by decide +kernel
def lateB109_6 : List Piece := [.far 3980 1000 33 ⟨1,91751801,1294,0,4811,[],[(108,62487)]⟩]
theorem lateB109_6_ok : lateCheck 109 6 lateB109_6 = true := by decide +kernel
def lateB109 : ℕ × List (ℕ × List Piece) := (109, [(5, lateB109_5), (6, lateB109_6)])
theorem lateB109_ok : lateRow lateB109 = true :=
  lateRow_cons (by decide) lateB109_5_ok <| lateRow_cons (by decide) lateB109_6_ok <| lateRow_nil (by decide)

def lateB110_4 : List Piece := [.far 3980 1000 33 ⟨32,5995148,23,0,179,[],[(109,1131)]⟩]
theorem lateB110_4_ok : lateCheck 110 4 lateB110_4 = true := by decide +kernel
def lateB110_5 : List Piece := [.far 3980 1000 33 ⟨100000000000000000000000000000,477040027468210733824971801588103421,0,0,19760734032158405207262509400064,[(109,65948677947474211856053862137856)],[(71,4145),(73,5149),(96,94057200520738768),(109,1055578085559589886405171973455872)]⟩]
theorem lateB110_5_ok : lateCheck 110 5 lateB110_5 = true := by decide +kernel
def lateB110_6 : List Piece := [.far 3980 1000 33 ⟨1,96341188,1332,0,5000,[],[(109,64307)]⟩]
theorem lateB110_6_ok : lateCheck 110 6 lateB110_6 = true := by decide +kernel
def lateB110_7 : List Piece := [.far 3980 1000 33 ⟨100000000000000000000000000,160051990527109374278423674116502903,0,0,10573949155540706051243619909632,[(109,47635544605160609363693219610624)],[(73,11875),(96,7009264843644008),(98,3442396819529466368),(109,786746403917256052092426313007104)]⟩]
theorem lateB110_7_ok : lateCheck 110 7 lateB110_7 = true := by decide +kernel
def lateB110_8 : List Piece := [.far 3980 1000 33 ⟨1,22647273016,716936,0,1722795,[],[(109,33780292)]⟩]
theorem lateB110_8_ok : lateCheck 110 8 lateB110_8 = true := by decide +kernel
def lateB110_9 : List Piece := [.far 3980 1000 33 ⟨10000000000000000000000,2759284872631384830730254474529940,0,0,258527094586409967800385798144,[(109,1618785147393129715950254292992)],[(75,420),(77,6326),(98,130696867411681840),(109,25610154064220699034517210398720)]⟩]
theorem lateB110_9_ok : lateCheck 110 9 lateB110_9 = true := by decide +kernel
def lateB110 : ℕ × List (ℕ × List Piece) := (110, [(4, lateB110_4), (5, lateB110_5), (6, lateB110_6), (7, lateB110_7), (8, lateB110_8), (9, lateB110_9)])
theorem lateB110_ok : lateRow lateB110 = true :=
  lateRow_cons (by decide) lateB110_4_ok <| lateRow_cons (by decide) lateB110_5_ok <| lateRow_cons (by decide) lateB110_6_ok <| lateRow_cons (by decide) lateB110_7_ok <| lateRow_cons (by decide) lateB110_8_ok <| lateRow_cons (by decide) lateB110_9_ok <| lateRow_nil (by decide)

def lateB111_3 : List Piece := [.far 3980 1000 33 ⟨100000000000000000000000000000000,556355378867003200055020085148507520,0,0,10758574363964390159083611619328,[(111,2700393391333997239901232803348480)],[(71,991),(96,5063466530453020),(98,30651424127562852),(109,2728391671150890851947111251968)]⟩]
theorem lateB111_3_ok : lateCheck 111 3 lateB111_3 = true := by decide +kernel
def lateB111_4 : List Piece := [.far 3980 1000 33 ⟨16,3084802,12,0,91,[],[(110,571)]⟩]
theorem lateB111_4_ok : lateCheck 111 4 lateB111_4 = true := by decide +kernel
def lateB111_5 : List Piece := [.far 3980 1000 33 ⟨100000000000000000000000000000,495868437774799008644916614744594290,0,0,20274078540263748574080843907072,[(111,8053373627209534076889017677250560)],[(73,5513),(75,8795),(98,779150872708398848),(109,9653992944978512190576841981952)]⟩]
theorem lateB111_5_ok : lateCheck 111 5 lateB111_5 = true := by decide +kernel
def lateB111 : ℕ × List (ℕ × List Piece) := (111, [(3, lateB111_3), (4, lateB111_4), (5, lateB111_5)])
theorem lateB111_ok : lateRow lateB111 = true :=
  lateRow_cons (by decide) lateB111_3_ok <| lateRow_cons (by decide) lateB111_4_ok <| lateRow_cons (by decide) lateB111_5_ok <| lateRow_nil (by decide)

def lateB112_3 : List Piece := [.far 3980 1000 33 ⟨100000000000000000000000000000000000,566891013757385117263162159810855259920,0,0,10900651840294201327209354643898368,[(111,17674884411332896451464286061985792)],[(67,31892),(69,17841),(96,466120058303740800),(111,293733246045434749995630268879208448)]⟩]
theorem lateB112_3_ok : lateCheck 112 3 lateB112_3 = true := by decide +kernel
def lateB112_4 : List Piece := [.far 3980 1000 33 ⟨32,6350176,23,0,185,[],[(111,1152)]⟩]
theorem lateB112_4_ok : lateCheck 112 4 lateB112_4 = true := by decide +kernel
def lateB112_5 : List Piece := [.far 3980 1000 33 ⟨100000000000000000000000000000,515034554842954420733497183007949120,0,0,20912267897909689673784504614912,[(111,65383381604073301361474389671936)],[(71,243),(73,1563),(98,73223127648636464),(111,1080571828046432024183325845356544)]⟩]
theorem lateB112_5_ok : lateCheck 112 5 lateB112_5 = true := by decide +kernel
def lateB112 : ℕ × List (ℕ × List Piece) := (112, [(3, lateB112_3), (4, lateB112_4), (5, lateB112_5)])
theorem lateB112_ok : lateRow lateB112 = true :=
  lateRow_cons (by decide) lateB112_3_ok <| lateRow_cons (by decide) lateB112_4_ok <| lateRow_cons (by decide) lateB112_5_ok <| lateRow_nil (by decide)

def lateB113_3 : List Piece := [.far 3980 1000 33 ⟨10000000000000000000000000000000000,57765158467518085870403061281756959232,0,0,1095935279308712239658217513156608,[(113,268184836221391293136933499292352512)],[(71,4972),(73,25740),(98,428680608537232064),(111,265606973786230128799247589441536)]⟩]
theorem lateB113_3_ok : lateCheck 113 3 lateB113_3 = true := by decide +kernel
def lateB113 : ℕ × List (ℕ × List Piece) := (113, [(3, lateB113_3)])
theorem lateB113_ok : lateRow lateB113 = true :=
  lateRow_cons (by decide) lateB113_3_ok <| lateRow_nil (by decide)

end FangHuang
