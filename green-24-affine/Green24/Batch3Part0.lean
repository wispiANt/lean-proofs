module

public import Green24.Batch2Part7

@[expose] public section

namespace Green24.Run
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

private theorem g3_12_0 : ∃ t, scan false 12 3 t = true := by
  refine ⟨[[0,9,25296905],[0,25296913,25296913],[0,0,0,25296896],[0,0,0,21102592]], ?_⟩
  decide +kernel

private theorem g3_12_1 : ∃ t, scan true 12 3 t = true := by
  refine ⟨[[9,1211200831497,19005440],[0,1245560569873,17432866],[306,26411306],[0,443,298],[0,30081378,24248320],[0,25296896],[0,141733920768],[0,41]], ?_⟩
  decide +kernel

private theorem g3_13_0 : ∃ t, scan false 13 3 t = true := by
  refine ⟨[[0,0,450],[0,17],[],[0,0,386]], ?_⟩
  decide +kernel

private theorem g3_13_1 : ∃ t, scan true 13 3 t = true := by
  refine ⟨[[9,21102601,330],[0,1279921357146,306],[0,1902692663626,314],[0,31654339],[0,33226752],[0,426],[0,2162688]], ?_⟩
  decide +kernel

private theorem g3_14_0 : ∃ t, scan false 14 3 t = true := by
  refine ⟨[[0,0,9]], ?_⟩
  decide +kernel

private theorem g3_14_1 : ∃ t, scan true 14 3 t = true := by
  refine ⟨[[0,0,370],[0,1451722670080,346],[0,29032794,29556736],[0,32702842,491],[0,35324427],[0,35323904]], ?_⟩
  decide +kernel

private theorem g3_15_0 : ∃ t, scan false 15 3 t = true := by
  refine ⟨[[0,0,9],[],[],[0,0,0,29491200]], ?_⟩
  decide +kernel

private theorem g3_15_1 : ∃ t, scan true 15 3 t = true := by
  refine ⟨[[0,0,9],[0,24772608,23724418,346],[0,2074492928386],[0,34275328],[547,36896768,35848192],[0,37945947],[0,37421056]], ?_⟩
  decide +kernel

private theorem g3_16_0 : ∃ t, scan false 16 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_16_1 : ∃ t, scan true 16 3 t = true := by
  refine ⟨[[],[],[0,24773010,386],[0,34800034,539],[0,39518779],[0,41091675],[0,40566784]], ?_⟩
  decide +kernel

private theorem g3_17_0 : ∃ t, scan false 17 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_17_1 : ∃ t, scan true 17 3 t = true := by
  refine ⟨[[],[0,0,27394048],[0,25821602,402],[0,36897315,579],[0,40567371],[0,643],[0,683],[0,35782656]], ?_⟩
  decide +kernel

private theorem g3_18_0 : ∃ t, scan false 18 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_18_1 : ∃ t, scan true 18 3 t = true := by
  refine ⟨[[],[0,28442624],[0,28967370,35848634],[0,2589902176714,595],[0,2761706635264,643],[0,44761731],[0,47382528],[0,2967869259776],[0,2619930050560]], ?_⟩
  decide +kernel

private theorem g3_19_0 : ∃ t, scan false 19 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_19_1 : ∃ t, scan true 19 3 t = true := by
  refine ⟨[[],[],[474,458],[0,39518795,635],[0,42664603],[0,45285376],[0,47382528],[0,48431104]], ?_⟩
  decide +kernel

private theorem g3_20_0 : ∃ t, scan false 20 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_20_1 : ∃ t, scan true 20 3 t = true := by
  refine ⟨[[],[],[],[0,39518706],[0,43712512,699],[0,48431811],[0,50004715],[0,52625408]], ?_⟩
  decide +kernel

private theorem g3_21_0 : ∃ t, scan false 21 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_21_1 : ∃ t, scan true 21 3 t = true := by
  refine ⟨[[],[],[0,0,514],[0,42140162,691],[0,44761779,46858240],[0,50528256,763],[0,3448908742656],[0,55247659],[0,54722560]], ?_⟩
  decide +kernel

private theorem g3_22_0 : ∃ t, scan false 22 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_22_1 : ∃ t, scan true 22 3 t = true := by
  refine ⟨[[],[],[],[0,43188778,538],[0,46334683,755],[0,787,803],[0,53150499],[0,55246848],[0,57868288]], ?_⟩
  decide +kernel

private theorem g3_23_0 : ∃ t, scan false 23 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_23_1 : ∃ t, scan true 23 3 t = true := by
  refine ⟨[[],[],[],[0,37879808,747],[0,47383275,795],[0,51577635],[0,54198272],[0,867],[0,60489728],[61538304]], ?_⟩
  decide +kernel

private theorem g3_24_0 : ∃ t, scan false 24 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_24_1 : ∃ t, scan true 24 3 t = true := by
  refine ⟨[[],[],[],[0,38928384,50003968],[0,3277110050816,811],[0,52626219,859],[0,58393435],[0,57869195,931],[0,61014016],[0,62586880],[0,65732608]], ?_⟩
  decide +kernel

private theorem g3_25_0 : ∃ t, scan false 25 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_25_1 : ∃ t, scan true 25 3 t = true := by
  refine ⟨[[],[],[],[0,0,610],[0,51053347,851],[0,54199123],[0,59442051],[0,923],[0,971],[65732608]], ?_⟩
  decide +kernel

private theorem g3_26_0 : ∃ t, scan false 26 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_26_1 : ∃ t, scan true 26 3 t = true := by
  refine ⟨[[],[],[],[],[0,53674642],[0,867,915],[0,923,963],[0,62063555],[0,64684032],[1035]], ?_⟩
  decide +kernel

private theorem g3_27_0 : ∃ t, scan false 27 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_27_1 : ∃ t, scan true 27 3 t = true := by
  refine ⟨[[],[],[],[],[0,54723419,907],[0,57869195],[0,61014016,979],[1019,4342276096000,1027],[0,65733635],[0,68878336],[0,72024064]], ?_⟩
  decide +kernel

private theorem g3_28_0 : ∃ t, scan false 28 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_28_1 : ∃ t, scan true 28 3 t = true := by
  refine ⟨[[],[],[],[],[57344000],[0,60489728],[0,971,1019],[0,67306491],[0,68354048],[1091]], ?_⟩
  decide +kernel

private theorem g3_29_0 : ∃ t, scan false 29 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_29_1 : ∃ t, scan true 29 3 t = true := by
  refine ⟨[[],[],[],[],[0,738,963],[0,61539267,1011],[0,64685043],[0,68355107],[0,1083],[1131],[0,75694080]], ?_⟩
  decide +kernel

private theorem g3_30_0 : ∃ t, scan false 30 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_30_1 : ∃ t, scan true 30 3 t = true := by
  refine ⟨[[],[],[],[],[0,48889856,979],[0,64159744,1027],[0,65733635,1075],[0,68879411,1123],[0,72025187],[0,75169792,1195],[0,5029485019136],[0,5235565133824]], ?_⟩
  decide +kernel

private theorem g3_31_0 : ∃ t, scan false 31 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_31_1 : ∃ t, scan true 31 3 t = true := by
  refine ⟨[[],[],[],[],[0,1019],[0,1019,1067],[0,68355115,1115],[0,71500891],[0,74645504],[1187],[0,79364096],[0,82509824]], ?_⟩
  decide +kernel

private theorem g3_32_0 : ∃ t, scan false 32 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_32_1 : ∃ t, scan true 32 3 t = true := by
  refine ⟨[[],[],[],[],[],[0,67829760],[0,1083],[0,1131,1179],[0,76219547],[78839808],[0,81985536]], ?_⟩
  decide +kernel

private theorem g3_33_0 : ∃ t, scan false 33 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_33_1 : ∃ t, scan true 33 3 t = true := by
  refine ⟨[[],[],[],[],[],[0,68879411,1123],[0,72025187,1171],[0,75170963,1195],[0,78315520,1243],[0,79889627],[0,83035403],[0,86179840],[],[0,5957119639552]], ?_⟩
  decide +kernel

private theorem g3_34_0 : ∃ t, scan false 34 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_34_1 : ∃ t, scan true 34 3 t = true := by
  refine ⟨[[],[],[],[],[],[0,71499776],[0,74645504],[0,1187,1235],[0,1235,1283],[82511107],[0,85655552],[0,88801280]], ?_⟩
  decide +kernel

private theorem g3_35_0 : ∃ t, scan false 35 3 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g3_35_1 : ∃ t, scan true 35 3 t = true := by
  refine ⟨[[],[],[],[],[],[0,0,1179],[1179,1227],[0,78841035],[0,81986811],[1299],[0,1347],[0,89849856],[92995584]], ?_⟩
  decide +kernel

theorem chunk3_12 : Block 3 12 36 :=
  cons (both g3_12_0 g3_12_1) (
  cons (both g3_13_0 g3_13_1) (
  cons (both g3_14_0 g3_14_1) (
  cons (both g3_15_0 g3_15_1) (
  cons (both g3_16_0 g3_16_1) (
  cons (both g3_17_0 g3_17_1) (
  cons (both g3_18_0 g3_18_1) (
  cons (both g3_19_0 g3_19_1) (
  cons (both g3_20_0 g3_20_1) (
  cons (both g3_21_0 g3_21_1) (
  cons (both g3_22_0 g3_22_1) (
  cons (both g3_23_0 g3_23_1) (
  cons (both g3_24_0 g3_24_1) (
  cons (both g3_25_0 g3_25_1) (
  cons (both g3_26_0 g3_26_1) (
  cons (both g3_27_0 g3_27_1) (
  cons (both g3_28_0 g3_28_1) (
  cons (both g3_29_0 g3_29_1) (
  cons (both g3_30_0 g3_30_1) (
  cons (both g3_31_0 g3_31_1) (
  cons (both g3_32_0 g3_32_1) (
  cons (both g3_33_0 g3_33_1) (
  cons (both g3_34_0 g3_34_1) (
  cons (both g3_35_0 g3_35_1) (
  empty 3 36))))))))))))))))))))))))

end Green24.Run
