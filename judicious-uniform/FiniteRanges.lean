module

public import Batch94
public import Batch96
public import Batch98
public import Batch100
public import Batch102
public import Batch105
public import Batch107
public import Batch110
public import Batch113
public import Batch116
public import Batch119
public import Batch122
public import Batch126
public import Batch130
public import Batch134
public import Batch137
public import Batch140
public import Batch142
public import Batch146
public import Batch150
public import Batch155
public import Batch160
public import Batch166
public import Batch172
public import Batch179
public import Batch186
public import Batch193
public import Batch200
public import Batch208
public import Batch216
public import Batch225
public import Batch235
public import Batch246
public import Batch257
public import Batch269
public import Batch282
public import Batch296
public import Batch300
public import Batch304
public import Batch309
public import Batch319
public import Batch329
public import Batch339
public import Batch349
public import Batch359
public import Batch369
public import Batch381
public import Batch393
public import Batch405
public import Batch417
public import Batch429
public import Batch441
public import Batch455
public import Batch470
public import Batch484
public import Batch499
public import Batch519
public import Batch539
public import Batch559
public import Batch584
public import Batch609
public import Batch634
public import Batch667
public import Batch700
public import Batch740
public import Batch780
public import Batch820
public import Batch865
public import Batch910
public import Batch955
public import Batch1001
public import Batch1061
public import Batch1121
public import Batch1181
public import Batch1241
public import Batch1301
public import Batch1361
public import Batch1421
public import Batch1500
public import Batch1520
public import Batch1600
public import Batch1680
public import Batch1760
public import Batch1840
public import Batch1920
public import Batch2000
public import Batch2040
public import Batch2160
public import Batch2280
public import Batch2400
public import Batch2520
public import Batch2640
public import Batch2760
public import Batch2880
public import Batch3000
public import Batch3080
public import Batch3210
public import Batch3360
public import Batch3510
public import Batch3670
public import Batch3830
public import Batch4000
public import Batch4150
public import Batch4360
public import Batch4570
public import Batch4800
public import Batch5000
public import Batch5200
public import Batch5550
public import Batch5950
public import Batch6400
public import Batch6900
public import Batch7400
public import Batch8000
public import Batch8600
public import Batch9250
public import Batch10000
public import Batch10850
public import Batch11800
public import Batch12800
public import Batch13900
public import Batch15100
public import Batch16400
public import Batch17800
public import Batch19300
public import Batch20900
public import Batch22500
public import Batch24200
public import Batch26000
public import Batch27900

@[expose] public section

namespace TwoColours

/-- Join certificates at consecutive endpoints. The type checks adjacency. -/
private theorem join {a b c : ℕ}
    (left : ∀ {r : ℕ}, a ≤ r → r ≤ b → Weighted r)
    (right : ∀ {r : ℕ}, b + 1 ≤ r → r ≤ c → Weighted r)
    {r : ℕ} (hl : a ≤ r) (hu : r ≤ c) : Weighted r := by
  rcases le_or_gt r b with h|h
  · exact left hl h
  exact right h hu

open Cells

open Batch94 in
theorem block94Weighted {r : ℕ} (hl : 94 ≤ r) (hu : r ≤ 95) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch96 in
theorem block96Weighted {r : ℕ} (hl : 96 ≤ r) (hu : r ≤ 97) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch98 in
theorem block98Weighted {r : ℕ} (hl : 98 ≤ r) (hu : r ≤ 99) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch100 in
theorem block100Weighted {r : ℕ} (hl : 100 ≤ r) (hu : r ≤ 101) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch102 in
theorem block102Weighted {r : ℕ} (hl : 102 ≤ r) (hu : r ≤ 104) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch105 in
theorem block105Weighted {r : ℕ} (hl : 105 ≤ r) (hu : r ≤ 106) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch107 in
theorem block107Weighted {r : ℕ} (hl : 107 ≤ r) (hu : r ≤ 109) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch110 in
theorem block110Weighted {r : ℕ} (hl : 110 ≤ r) (hu : r ≤ 112) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch113 in
theorem block113Weighted {r : ℕ} (hl : 113 ≤ r) (hu : r ≤ 115) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch116 in
theorem block116Weighted {r : ℕ} (hl : 116 ≤ r) (hu : r ≤ 118) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch119 in
theorem block119Weighted {r : ℕ} (hl : 119 ≤ r) (hu : r ≤ 121) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch122 in
theorem block122Weighted {r : ℕ} (hl : 122 ≤ r) (hu : r ≤ 125) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch126 in
theorem block126Weighted {r : ℕ} (hl : 126 ≤ r) (hu : r ≤ 129) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch130 in
theorem block130Weighted {r : ℕ} (hl : 130 ≤ r) (hu : r ≤ 133) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch134 in
theorem block134Weighted {r : ℕ} (hl : 134 ≤ r) (hu : r ≤ 136) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch137 in
theorem block137Weighted {r : ℕ} (hl : 137 ≤ r) (hu : r ≤ 139) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch140 in
theorem block140Weighted {r : ℕ} (hl : 140 ≤ r) (hu : r ≤ 141) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch142 in
theorem block142Weighted {r : ℕ} (hl : 142 ≤ r) (hu : r ≤ 145) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch146 in
theorem block146Weighted {r : ℕ} (hl : 146 ≤ r) (hu : r ≤ 149) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch150 in
theorem block150Weighted {r : ℕ} (hl : 150 ≤ r) (hu : r ≤ 154) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch155 in
theorem block155Weighted {r : ℕ} (hl : 155 ≤ r) (hu : r ≤ 159) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch160 in
theorem block160Weighted {r : ℕ} (hl : 160 ≤ r) (hu : r ≤ 165) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch166 in
theorem block166Weighted {r : ℕ} (hl : 166 ≤ r) (hu : r ≤ 171) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch172 in
theorem block172Weighted {r : ℕ} (hl : 172 ≤ r) (hu : r ≤ 178) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch179 in
theorem block179Weighted {r : ℕ} (hl : 179 ≤ r) (hu : r ≤ 185) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch186 in
theorem block186Weighted {r : ℕ} (hl : 186 ≤ r) (hu : r ≤ 192) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch193 in
theorem block193Weighted {r : ℕ} (hl : 193 ≤ r) (hu : r ≤ 199) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch200 in
theorem block200Weighted {r : ℕ} (hl : 200 ≤ r) (hu : r ≤ 207) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch208 in
theorem block208Weighted {r : ℕ} (hl : 208 ≤ r) (hu : r ≤ 215) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch216 in
theorem block216Weighted {r : ℕ} (hl : 216 ≤ r) (hu : r ≤ 224) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch225 in
theorem block225Weighted {r : ℕ} (hl : 225 ≤ r) (hu : r ≤ 234) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch235 in
theorem block235Weighted {r : ℕ} (hl : 235 ≤ r) (hu : r ≤ 245) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch246 in
theorem block246Weighted {r : ℕ} (hl : 246 ≤ r) (hu : r ≤ 256) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch257 in
theorem block257Weighted {r : ℕ} (hl : 257 ≤ r) (hu : r ≤ 268) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch269 in
theorem block269Weighted {r : ℕ} (hl : 269 ≤ r) (hu : r ≤ 281) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch282 in
theorem block282Weighted {r : ℕ} (hl : 282 ≤ r) (hu : r ≤ 295) : Weighted r :=
  block.weighted (PriceAtlas.evidence (p := atlas) bookOK) checked hl hu

open Batch296 in
theorem block296Weighted {r : ℕ} (hl : 296 ≤ r) (hu : r ≤ 299) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch300 in
theorem block300Weighted {r : ℕ} (hl : 300 ≤ r) (hu : r ≤ 303) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch304 in
theorem block304Weighted {r : ℕ} (hl : 304 ≤ r) (hu : r ≤ 308) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch309 in
theorem block309Weighted {r : ℕ} (hl : 309 ≤ r) (hu : r ≤ 318) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch319 in
theorem block319Weighted {r : ℕ} (hl : 319 ≤ r) (hu : r ≤ 328) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch329 in
theorem block329Weighted {r : ℕ} (hl : 329 ≤ r) (hu : r ≤ 338) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch339 in
theorem block339Weighted {r : ℕ} (hl : 339 ≤ r) (hu : r ≤ 348) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch349 in
theorem block349Weighted {r : ℕ} (hl : 349 ≤ r) (hu : r ≤ 358) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch359 in
theorem block359Weighted {r : ℕ} (hl : 359 ≤ r) (hu : r ≤ 368) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch369 in
theorem block369Weighted {r : ℕ} (hl : 369 ≤ r) (hu : r ≤ 380) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch381 in
theorem block381Weighted {r : ℕ} (hl : 381 ≤ r) (hu : r ≤ 392) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch393 in
theorem block393Weighted {r : ℕ} (hl : 393 ≤ r) (hu : r ≤ 404) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch405 in
theorem block405Weighted {r : ℕ} (hl : 405 ≤ r) (hu : r ≤ 416) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch417 in
theorem block417Weighted {r : ℕ} (hl : 417 ≤ r) (hu : r ≤ 428) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch429 in
theorem block429Weighted {r : ℕ} (hl : 429 ≤ r) (hu : r ≤ 440) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch441 in
theorem block441Weighted {r : ℕ} (hl : 441 ≤ r) (hu : r ≤ 454) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch455 in
theorem block455Weighted {r : ℕ} (hl : 455 ≤ r) (hu : r ≤ 469) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch470 in
theorem block470Weighted {r : ℕ} (hl : 470 ≤ r) (hu : r ≤ 483) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch484 in
theorem block484Weighted {r : ℕ} (hl : 484 ≤ r) (hu : r ≤ 498) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch499 in
theorem block499Weighted {r : ℕ} (hl : 499 ≤ r) (hu : r ≤ 518) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch519 in
theorem block519Weighted {r : ℕ} (hl : 519 ≤ r) (hu : r ≤ 538) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch539 in
theorem block539Weighted {r : ℕ} (hl : 539 ≤ r) (hu : r ≤ 558) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch559 in
theorem block559Weighted {r : ℕ} (hl : 559 ≤ r) (hu : r ≤ 583) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch584 in
theorem block584Weighted {r : ℕ} (hl : 584 ≤ r) (hu : r ≤ 608) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch609 in
theorem block609Weighted {r : ℕ} (hl : 609 ≤ r) (hu : r ≤ 633) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch634 in
theorem block634Weighted {r : ℕ} (hl : 634 ≤ r) (hu : r ≤ 666) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch667 in
theorem block667Weighted {r : ℕ} (hl : 667 ≤ r) (hu : r ≤ 699) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch700 in
theorem block700Weighted {r : ℕ} (hl : 700 ≤ r) (hu : r ≤ 739) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch740 in
theorem block740Weighted {r : ℕ} (hl : 740 ≤ r) (hu : r ≤ 779) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch780 in
theorem block780Weighted {r : ℕ} (hl : 780 ≤ r) (hu : r ≤ 819) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch820 in
theorem block820Weighted {r : ℕ} (hl : 820 ≤ r) (hu : r ≤ 864) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch865 in
theorem block865Weighted {r : ℕ} (hl : 865 ≤ r) (hu : r ≤ 909) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch910 in
theorem block910Weighted {r : ℕ} (hl : 910 ≤ r) (hu : r ≤ 954) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch955 in
theorem block955Weighted {r : ℕ} (hl : 955 ≤ r) (hu : r ≤ 1000) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1001 in
theorem block1001Weighted {r : ℕ} (hl : 1001 ≤ r) (hu : r ≤ 1060) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1061 in
theorem block1061Weighted {r : ℕ} (hl : 1061 ≤ r) (hu : r ≤ 1120) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1121 in
theorem block1121Weighted {r : ℕ} (hl : 1121 ≤ r) (hu : r ≤ 1180) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1181 in
theorem block1181Weighted {r : ℕ} (hl : 1181 ≤ r) (hu : r ≤ 1240) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1241 in
theorem block1241Weighted {r : ℕ} (hl : 1241 ≤ r) (hu : r ≤ 1300) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1301 in
theorem block1301Weighted {r : ℕ} (hl : 1301 ≤ r) (hu : r ≤ 1360) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1361 in
theorem block1361Weighted {r : ℕ} (hl : 1361 ≤ r) (hu : r ≤ 1420) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1421 in
theorem block1421Weighted {r : ℕ} (hl : 1421 ≤ r) (hu : r ≤ 1499) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1500 in
theorem block1500Weighted {r : ℕ} (hl : 1500 ≤ r) (hu : r ≤ 1519) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1520 in
theorem block1520Weighted {r : ℕ} (hl : 1520 ≤ r) (hu : r ≤ 1599) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1600 in
theorem block1600Weighted {r : ℕ} (hl : 1600 ≤ r) (hu : r ≤ 1679) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1680 in
theorem block1680Weighted {r : ℕ} (hl : 1680 ≤ r) (hu : r ≤ 1759) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1760 in
theorem block1760Weighted {r : ℕ} (hl : 1760 ≤ r) (hu : r ≤ 1839) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1840 in
theorem block1840Weighted {r : ℕ} (hl : 1840 ≤ r) (hu : r ≤ 1919) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch1920 in
theorem block1920Weighted {r : ℕ} (hl : 1920 ≤ r) (hu : r ≤ 1999) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch2000 in
theorem block2000Weighted {r : ℕ} (hl : 2000 ≤ r) (hu : r ≤ 2039) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch2040 in
theorem block2040Weighted {r : ℕ} (hl : 2040 ≤ r) (hu : r ≤ 2159) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch2160 in
theorem block2160Weighted {r : ℕ} (hl : 2160 ≤ r) (hu : r ≤ 2279) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch2280 in
theorem block2280Weighted {r : ℕ} (hl : 2280 ≤ r) (hu : r ≤ 2399) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch2400 in
theorem block2400Weighted {r : ℕ} (hl : 2400 ≤ r) (hu : r ≤ 2519) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch2520 in
theorem block2520Weighted {r : ℕ} (hl : 2520 ≤ r) (hu : r ≤ 2639) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch2640 in
theorem block2640Weighted {r : ℕ} (hl : 2640 ≤ r) (hu : r ≤ 2759) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch2760 in
theorem block2760Weighted {r : ℕ} (hl : 2760 ≤ r) (hu : r ≤ 2879) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch2880 in
theorem block2880Weighted {r : ℕ} (hl : 2880 ≤ r) (hu : r ≤ 2999) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch3000 in
theorem block3000Weighted {r : ℕ} (hl : 3000 ≤ r) (hu : r ≤ 3079) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch3080 in
theorem block3080Weighted {r : ℕ} (hl : 3080 ≤ r) (hu : r ≤ 3209) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch3210 in
theorem block3210Weighted {r : ℕ} (hl : 3210 ≤ r) (hu : r ≤ 3359) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch3360 in
theorem block3360Weighted {r : ℕ} (hl : 3360 ≤ r) (hu : r ≤ 3509) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch3510 in
theorem block3510Weighted {r : ℕ} (hl : 3510 ≤ r) (hu : r ≤ 3669) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch3670 in
theorem block3670Weighted {r : ℕ} (hl : 3670 ≤ r) (hu : r ≤ 3829) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch3830 in
theorem block3830Weighted {r : ℕ} (hl : 3830 ≤ r) (hu : r ≤ 3999) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch4000 in
theorem block4000Weighted {r : ℕ} (hl : 4000 ≤ r) (hu : r ≤ 4149) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch4150 in
theorem block4150Weighted {r : ℕ} (hl : 4150 ≤ r) (hu : r ≤ 4359) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch4360 in
theorem block4360Weighted {r : ℕ} (hl : 4360 ≤ r) (hu : r ≤ 4569) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch4570 in
theorem block4570Weighted {r : ℕ} (hl : 4570 ≤ r) (hu : r ≤ 4799) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch4800 in
theorem block4800Weighted {r : ℕ} (hl : 4800 ≤ r) (hu : r ≤ 4999) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch5000 in
theorem block5000Weighted {r : ℕ} (hl : 5000 ≤ r) (hu : r ≤ 5199) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch5200 in
theorem block5200Weighted {r : ℕ} (hl : 5200 ≤ r) (hu : r ≤ 5549) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch5550 in
theorem block5550Weighted {r : ℕ} (hl : 5550 ≤ r) (hu : r ≤ 5949) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch5950 in
theorem block5950Weighted {r : ℕ} (hl : 5950 ≤ r) (hu : r ≤ 6399) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch6400 in
theorem block6400Weighted {r : ℕ} (hl : 6400 ≤ r) (hu : r ≤ 6899) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch6900 in
theorem block6900Weighted {r : ℕ} (hl : 6900 ≤ r) (hu : r ≤ 7399) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch7400 in
theorem block7400Weighted {r : ℕ} (hl : 7400 ≤ r) (hu : r ≤ 7999) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch8000 in
theorem block8000Weighted {r : ℕ} (hl : 8000 ≤ r) (hu : r ≤ 8599) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch8600 in
theorem block8600Weighted {r : ℕ} (hl : 8600 ≤ r) (hu : r ≤ 9249) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch9250 in
theorem block9250Weighted {r : ℕ} (hl : 9250 ≤ r) (hu : r ≤ 9999) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch10000 in
theorem block10000Weighted {r : ℕ} (hl : 10000 ≤ r) (hu : r ≤ 10849) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch10850 in
theorem block10850Weighted {r : ℕ} (hl : 10850 ≤ r) (hu : r ≤ 11799) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch11800 in
theorem block11800Weighted {r : ℕ} (hl : 11800 ≤ r) (hu : r ≤ 12799) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch12800 in
theorem block12800Weighted {r : ℕ} (hl : 12800 ≤ r) (hu : r ≤ 13899) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch13900 in
theorem block13900Weighted {r : ℕ} (hl : 13900 ≤ r) (hu : r ≤ 15099) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch15100 in
theorem block15100Weighted {r : ℕ} (hl : 15100 ≤ r) (hu : r ≤ 16399) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch16400 in
theorem block16400Weighted {r : ℕ} (hl : 16400 ≤ r) (hu : r ≤ 17799) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch17800 in
theorem block17800Weighted {r : ℕ} (hl : 17800 ≤ r) (hu : r ≤ 19299) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch19300 in
theorem block19300Weighted {r : ℕ} (hl : 19300 ≤ r) (hu : r ≤ 20899) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch20900 in
theorem block20900Weighted {r : ℕ} (hl : 20900 ≤ r) (hu : r ≤ 22499) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch22500 in
theorem block22500Weighted {r : ℕ} (hl : 22500 ≤ r) (hu : r ≤ 24199) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch24200 in
theorem block24200Weighted {r : ℕ} (hl : 24200 ≤ r) (hu : r ≤ 25999) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch26000 in
theorem block26000Weighted {r : ℕ} (hl : 26000 ≤ r) (hu : r ≤ 27899) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

open Batch27900 in
theorem block27900Weighted {r : ℕ} (hl : 27900 ≤ r) (hu : r ≤ 29999) : Weighted r :=
  block.weightedEntropy ns ls checked hl hu

theorem upperBlocksWeighted {r : ℕ} (hl : 94 ≤ r) (hu : r ≤ 29999) : Weighted r :=
  join
    (join
      (join
        (join
          (join
            (join
              (join block94Weighted block96Weighted)
              (join block98Weighted block100Weighted))
            (join
              (join block102Weighted block105Weighted)
              (join block107Weighted block110Weighted)))
          (join
            (join
              (join block113Weighted block116Weighted)
              (join block119Weighted block122Weighted))
            (join
              (join block126Weighted block130Weighted)
              (join block134Weighted block137Weighted))))
        (join
          (join
            (join
              (join block140Weighted block142Weighted)
              (join block146Weighted block150Weighted))
            (join
              (join block155Weighted block160Weighted)
              (join block166Weighted block172Weighted)))
          (join
            (join
              (join block179Weighted block186Weighted)
              (join block193Weighted block200Weighted))
            (join
              (join block208Weighted block216Weighted)
              (join block225Weighted block235Weighted)))))
      (join
        (join
          (join
            (join
              (join block246Weighted block257Weighted)
              (join block269Weighted block282Weighted))
            (join
              (join block296Weighted block300Weighted)
              (join block304Weighted block309Weighted)))
          (join
            (join
              (join block319Weighted block329Weighted)
              (join block339Weighted block349Weighted))
            (join
              (join block359Weighted block369Weighted)
              (join block381Weighted block393Weighted))))
        (join
          (join
            (join
              (join block405Weighted block417Weighted)
              (join block429Weighted block441Weighted))
            (join
              (join block455Weighted block470Weighted)
              (join block484Weighted block499Weighted)))
          (join
            (join
              (join block519Weighted block539Weighted)
              (join block559Weighted block584Weighted))
            (join
              (join block609Weighted block634Weighted)
              (join
                block667Weighted
                (join block700Weighted block740Weighted)))))))
    (join
      (join
        (join
          (join
            (join
              (join block780Weighted block820Weighted)
              (join block865Weighted block910Weighted))
            (join
              (join block955Weighted block1001Weighted)
              (join block1061Weighted block1121Weighted)))
          (join
            (join
              (join block1181Weighted block1241Weighted)
              (join block1301Weighted block1361Weighted))
            (join
              (join block1421Weighted block1500Weighted)
              (join block1520Weighted block1600Weighted))))
        (join
          (join
            (join
              (join block1680Weighted block1760Weighted)
              (join block1840Weighted block1920Weighted))
            (join
              (join block2000Weighted block2040Weighted)
              (join block2160Weighted block2280Weighted)))
          (join
            (join
              (join block2400Weighted block2520Weighted)
              (join block2640Weighted block2760Weighted))
            (join
              (join block2880Weighted block3000Weighted)
              (join block3080Weighted block3210Weighted)))))
      (join
        (join
          (join
            (join
              (join block3360Weighted block3510Weighted)
              (join block3670Weighted block3830Weighted))
            (join
              (join block4000Weighted block4150Weighted)
              (join block4360Weighted block4570Weighted)))
          (join
            (join
              (join block4800Weighted block5000Weighted)
              (join block5200Weighted block5550Weighted))
            (join
              (join block5950Weighted block6400Weighted)
              (join block6900Weighted block7400Weighted))))
        (join
          (join
            (join
              (join block8000Weighted block8600Weighted)
              (join block9250Weighted block10000Weighted))
            (join
              (join block10850Weighted block11800Weighted)
              (join block12800Weighted block13900Weighted)))
          (join
            (join
              (join block15100Weighted block16400Weighted)
              (join block17800Weighted block19300Weighted))
            (join
              (join block20900Weighted block22500Weighted)
              (join
                block24200Weighted
                (join block26000Weighted block27900Weighted))))))) hl hu

end TwoColours
