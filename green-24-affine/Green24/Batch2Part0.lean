module

public import Green24.RunChain

@[expose] public section

namespace Green24.Run
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

private theorem g2_13_0 : ∃ t, scan false 13 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_13_1 : ∃ t, scan true 13 2 t = true := by
  refine ⟨[[],[21102592],[0,29032883],[483],[33226752]], ?_⟩
  decide +kernel

private theorem g2_14_0 : ∃ t, scan false 14 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_14_1 : ∃ t, scan true 14 2 t = true := by
  refine ⟨[[],[],[29557098],[0,499],[547]], ?_⟩
  decide +kernel

private theorem g2_15_0 : ∃ t, scan false 15 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_15_1 : ∃ t, scan true 15 2 t = true := by
  refine ⟨[[],[0,24772608,362],[491],[0,34275328],[0,36896768],[611],[0,41615360]], ?_⟩
  decide +kernel

private theorem g2_16_0 : ∃ t, scan false 16 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_16_1 : ∃ t, scan true 16 2 t = true := by
  refine ⟨[[],[],[33227154],[],[603],[41091723]], ?_⟩
  decide +kernel

private theorem g2_17_0 : ∃ t, scan false 17 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_17_1 : ∃ t, scan true 17 2 t = true := by
  refine ⟨[[],[],[418],[0,37421651],[643],[667],[0,715]], ?_⟩
  decide +kernel

private theorem g2_18_0 : ∃ t, scan false 18 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_18_1 : ∃ t, scan true 18 2 t = true := by
  refine ⟨[[],[0,28442624],[28966912],[0,40042496],[0,42139648],[707],[0,47906816],[0,3242751361024]], ?_⟩
  decide +kernel

private theorem g2_19_0 : ∃ t, scan false 19 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_19_1 : ∃ t, scan true 19 2 t = true := by
  refine ⟨[[],[],[474],[651],[699],[47382528]], ?_⟩
  decide +kernel

private theorem g2_20_0 : ∃ t, scan false 20 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_20_1 : ∃ t, scan true 20 2 t = true := by
  refine ⟨[[],[],[],[0,43712512],[],[763],[0,51576832]], ?_⟩
  decide +kernel

private theorem g2_21_0 : ∃ t, scan false 21 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_21_1 : ∃ t, scan true 21 2 t = true := by
  refine ⟨[[],[],[],[0,44761795],[0,47906816],[51053347],[0,54198272],[0,55771136]], ?_⟩
  decide +kernel

private theorem g2_22_0 : ∃ t, scan false 22 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_22_1 : ∃ t, scan true 22 2 t = true := by
  refine ⟨[[],[],[],[],[771],[819],[867],[],[0,61538304]], ?_⟩
  decide +kernel

private theorem g2_23_0 : ∃ t, scan false 23 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_23_1 : ∃ t, scan true 23 2 t = true := by
  refine ⟨[[],[],[],[0,763],[811],[859],[0,57868288],[],[],[65732608]], ?_⟩
  decide +kernel

private theorem g2_24_0 : ∃ t, scan false 24 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_24_1 : ∃ t, scan true 24 2 t = true := by
  refine ⟨[[],[],[],[0,51052544],[0,3448912936960],[875],[0,58917787],[0,62062592],[65208320],[],[0,69926912]], ?_⟩
  decide +kernel

private theorem g2_25_0 : ∃ t, scan false 25 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_25_1 : ∃ t, scan true 25 2 t = true := by
  refine ⟨[[],[],[],[],[867],[58393491],[],[987],[1035]], ?_⟩
  decide +kernel

private theorem g2_26_0 : ∃ t, scan false 26 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_26_1 : ∃ t, scan true 26 2 t = true := by
  refine ⟨[[],[],[],[],[],[931],[979],[1027],[],[1099]], ?_⟩
  decide +kernel

private theorem g2_27_0 : ∃ t, scan false 27 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_27_1 : ∃ t, scan true 27 2 t = true := by
  refine ⟨[[],[],[],[],[0,58916864],[971],[0,65208320],[0,4376640028672],[1091],[73072640],[0,76218368]], ?_⟩
  decide +kernel

private theorem g2_28_0 : ∃ t, scan false 28 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_28_1 : ∃ t, scan true 28 2 t = true := by
  refine ⟨[[],[],[],[],[],[64684032],[],[1083],[72548352]], ?_⟩
  decide +kernel

private theorem g2_29_0 : ∃ t, scan false 29 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_29_1 : ∃ t, scan true 29 2 t = true := by
  refine ⟨[[],[],[],[],[],[1027],[68879411],[],[1147],[1195]], ?_⟩
  decide +kernel

private theorem g2_30_0 : ∃ t, scan false 30 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_30_1 : ∃ t, scan true 30 2 t = true := by
  refine ⟨[[],[],[],[],[0,65208320],[68354048],[0,1091],[0,73072640],[1187],[79364096],[0,5304367120384]], ?_⟩
  decide +kernel

private theorem g2_31_0 : ∃ t, scan false 31 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_31_1 : ∃ t, scan true 31 2 t = true := by
  refine ⟨[[],[],[],[],[],[1083],[1131],[1179],[1203],[],[],[0,86704128]], ?_⟩
  decide +kernel

private theorem g2_32_0 : ∃ t, scan false 32 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_32_1 : ∃ t, scan true 32 2 t = true := by
  refine ⟨[[],[],[],[],[],[],[1147],[],[1243],[83034112]], ?_⟩
  decide +kernel

private theorem g2_33_0 : ∃ t, scan false 33 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_33_1 : ∃ t, scan true 33 2 t = true := by
  refine ⟨[[],[],[],[],[],[1139],[76219555],[0,79364096],[82509824],[1307],[0,87228416],[],[],[0,6231997546496]], ?_⟩
  decide +kernel

private theorem g2_34_0 : ∃ t, scan false 34 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_34_1 : ∃ t, scan true 34 2 t = true := by
  refine ⟨[[],[],[],[],[],[75694080],[],[1251],[1299],[1347],[],[0,92995584]], ?_⟩
  decide +kernel

private theorem g2_35_0 : ∃ t, scan false 35 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_35_1 : ∃ t, scan true 35 2 t = true := by
  refine ⟨[[],[],[],[],[],[],[1243],[1291],[1339],[1363],[],[],[97189888]], ?_⟩
  decide +kernel

private theorem g2_36_0 : ∃ t, scan false 36 2 t = true := by
  refine ⟨[], ?_⟩
  decide +kernel

private theorem g2_36_1 : ∃ t, scan true 36 2 t = true := by
  refine ⟨[[],[],[],[],[],[],[82509824],[0,5510528696320],[1355],[90375547],[0,93519872],[96665600],[],[0,101384192]], ?_⟩
  decide +kernel

theorem chunk2_13 : Block 2 13 37 :=
  cons (both g2_13_0 g2_13_1) (
  cons (both g2_14_0 g2_14_1) (
  cons (both g2_15_0 g2_15_1) (
  cons (both g2_16_0 g2_16_1) (
  cons (both g2_17_0 g2_17_1) (
  cons (both g2_18_0 g2_18_1) (
  cons (both g2_19_0 g2_19_1) (
  cons (both g2_20_0 g2_20_1) (
  cons (both g2_21_0 g2_21_1) (
  cons (both g2_22_0 g2_22_1) (
  cons (both g2_23_0 g2_23_1) (
  cons (both g2_24_0 g2_24_1) (
  cons (both g2_25_0 g2_25_1) (
  cons (both g2_26_0 g2_26_1) (
  cons (both g2_27_0 g2_27_1) (
  cons (both g2_28_0 g2_28_1) (
  cons (both g2_29_0 g2_29_1) (
  cons (both g2_30_0 g2_30_1) (
  cons (both g2_31_0 g2_31_1) (
  cons (both g2_32_0 g2_32_1) (
  cons (both g2_33_0 g2_33_1) (
  cons (both g2_34_0 g2_34_1) (
  cons (both g2_35_0 g2_35_1) (
  cons (both g2_36_0 g2_36_1) (
  empty 2 37))))))))))))))))))))))))

end Green24.Run
