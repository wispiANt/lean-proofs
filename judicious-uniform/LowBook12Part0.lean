module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 115 leaves
def LowPriceR11B148I97S10P120Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 43017 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c0bba8000bb0c0b83082e082c203bbc20b0e0c820bc3ba8300e8082ec20b082e082c20bb082c820b2e8082e03b0c282c30e823086eeeee⟩

def LowPriceR11B148I97S10P120 : Quote := Quote.make 11 (Fr.frac 97 51) (Fr.frac 49 25) LowPriceR11B148I97S10P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 122 leaves
def LowPriceR11B148I97S8P120Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 17599 2500, Fr.frac 8280361 134217728, Fr.nat 0,
    0xbba80003bc0b082e0380a03bc32082cbba80c02e020bb03830ec320cb830e0c3b0c82ee8203b0280ec30e0c3b082e80e03b082c32823086eeeeee⟩

def LowPriceR11B148I97S8P120 : Quote := Quote.make 11 (Fr.frac 97 51) (Fr.frac 49 25) LowPriceR11B148I97S8P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 190 leaves
def LowPriceR11B205I129S10P112Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 479 125, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec20cbba800e00e00bbb00bc20c3b8203b0c280b082ee0380ec20b082e082c20bbbc20cb0e082c38320cbc20bba80f0082e80280eec30e0c3b082c20b8230ee0382c30e0bb0c832c820b2e80382e023b08c2830ec230e820b086eeeee⟩

def LowPriceR11B205I129S10P112 : Quote := Quote.make 11 (Fr.frac 129 76) (Fr.frac 26 15) LowPriceR11B205I129S10P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 206 leaves
def LowPriceR11B205I129S12P112Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 17709 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x30300eec2030ec0bba83028080eec203b0c0b820b082ee0c20b83082ec203b0c3830ee0c3830ec30e0c3bbb0820bc20b8320c3b082e0c3832c20bbc320cba8020b80ee0282f0280ec0e0b0c382e80e0b08c282ec20b08e08c3b082e823082e0b082c2836eeee⟩

def LowPriceR11B205I129S12P112 : Quote := Quote.make 11 (Fr.frac 129 76) (Fr.frac 26 15) LowPriceR11B205I129S12P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 321 leaves
def LowPriceR11B205I132S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 13119 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec20302ec202cbba802c30383082ee080ec20b00b83082ee080ec0b082e082c20bbbb0380a02c20bbc30e082c20bb820b082e082c20c3bb082c2820b082ee03830ec30e0c3b830e03b0c3832ec320cb082e082c20bbbc20cb202c8320bc3ba80e082f082c0e03b082c20b823082ee820b082c30e83082eec20b082e082c20bb082c238230ee0c382c320bb082c8232e8230382e03b0c282c3282309eeeee⟩

def LowPriceR11B205I132S11P107 : Quote := Quote.make 11 (Fr.frac 132 73) (Fr.frac 133 72) LowPriceR11B205I132S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 281 leaves
def LowPriceR11B301I199S6P109Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 82889 10000, Fr.frac 7527597 268435456, Fr.nat 0,
    0x3bba8000bc308302ee038080eec203b0832e0c0b80b082ec0b2082cbbba80c0e020bb020b83082ec20f082e0c20b83082ef082c820f2e830380ee0c0e03bb0c20b8308ec320cb830e0c3b0c832eee8200bb00e8082ec20b0380ee082c0e03bb0c3830ec20b830e0c3b082ee83082e0c20bb0c0e83082ec30e0c3b082e8308e03b082c32823086eeeeeee⟩

def LowPriceR11B301I199S6P109 : Quote := Quote.make 11 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR11B301I199S6P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 123 leaves
def LowPriceR11B301I199S7P120Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 81811 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbba8003c082e080ec30e082c3bba80200bb0380ec2082f0e80e0c3b082c820b2ee8203b0280ec30e0c3b0c830ee80e03b082c30e820b0286eeeeee⟩

def LowPriceR11B301I199S7P120 : Quote := Quote.make 11 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR11B301I199S7P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 122 leaves
def LowPriceR11B301I199S8P120Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 3507 500, Fr.frac 8280361 134217728, Fr.nat 0,
    0xbba80003bc0b082e0383082ec32082cbba80c02e020bb0c3830ec20f2830e0c3b0c82ee8203b0280ec30e0c3b082e80e03b082c32823086eeeeee⟩

def LowPriceR11B301I199S8P120 : Quote := Quote.make 11 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR11B301I199S8P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 533 leaves
def LowPriceR11B301I200S3P105Tree : PriceTree :=
  ⟨Fr.frac 18463 250000000, Fr.frac 23913 2500, Fr.frac 1153429 134217728, Fr.nat 0,
    0x3ba800c002ee00ec30383082ee080ec0b0830ee0380ec30e082c3bbbba80203b080ec302e0380ef038302ec20b0e082c3b83082e0380ef082c3820f0eee802e0c20bb00b83082ec0e03b0c832e0380ec320cbb83082e0c20bb0380ec320cb80e03b0c832eeee8200bb028082ec30380ee082c0e0c3bb0c20b80b082ec0e0c3b0c832e0c3830ec320cbb820b082e082c0e03bb0c3830ec320cb830e0c3b0c832eee83080ee02c0e00bbb082c3082e820b02830eec203b0c3830ee03830ec30e0c3bb0c3830ec320cb830e0c3b0c830eee820b0c0b83082ee082c3082e0c23bb082c30e820b082ec3082e0c20bb0c3830ee820b082e08c20bb02830ec20b0e80e0b0c28309eeeeeeeee⟩

def LowPriceR11B301I200S3P105 : Quote := Quote.make 11 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR11B301I200S3P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 433 leaves
def LowPriceR11B301I200S4P106Tree : PriceTree :=
  ⟨Fr.frac 6499 40000000, Fr.frac 93091 10000, Fr.frac 1710815 134217728, Fr.nat 0,
    0x3ba800c0802ee00ec0b0383082ee0380ec20b082e03830ec320cbbbba80200bb0380ec3082e038082ef0c38302ec320cb83082e0380ef0c832ee8082e0c203bb0c20b83082ec0e03b082e0380ec20bb83082e0c20bb0382c20b820b082eeee8200bb028082ec0b0380ee082c30e0c3bb0c20b83082ec20b082e082c20bb820b082e082c20bb082c20b820b082eee83080ee02c0e03bb082c302e820b0280eec20b080ee082c0e03bb0c832c20b830e0cb082ee820b0380ee082c30e0bb0c0e83082ec30e0c3b082e8308e0c3b082c32823086eeeeeeee⟩

def LowPriceR11B301I200S4P106 : Quote := Quote.make 11 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR11B301I200S4P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 370 leaves
def LowPriceR11B301I200S5P107Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 89091 10000, Fr.frac 5075105 268435456, Fr.nat 0,
    0xbba8003c08082ee0802ec03b0c80b0ee00b83082ec20b082e0830ec20bbbba800e00bb038082ec30380ee0c20b83082ef0c3830ec20b830e082f082ee83082e0c0e03bb0c20b83082ec20b0e082c3b83082e0c20bb082c3820b0eeee8200bb00e8082ec20b0380ee082c30e0c3bb0c20b83082ec20b0e082c3b83082e02c20bb082c3820b0eee83080ee0c0e03bb082c30e820b082ec23082e0c20bb082c3830ee820b082e0c23b0280ec20b0e80e0b0c2831eeeeeeee⟩

def LowPriceR11B301I200S5P107 : Quote := Quote.make 11 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR11B301I200S5P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 161 leaves
def LowPriceR11B385I248S11P115Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 13969 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec200ec0bba80c080ee02c082e0c20bbb0820bc20c3b820c3b0832e0c3830ec320cbbc20b20820bcba8208f02c20b082e8230280eec30e0b0c82e082c20bb08c832e83082e03b082c3282309eeeee⟩

def LowPriceR11B385I248S11P115 : Quote := Quote.make 11 (Fr.frac 248 137) (Fr.frac 249 136) LowPriceR11B385I248S11P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 178 leaves
def LowPriceR11B385I248S12P115Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 8967 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x30302ec2030ec0bba83028080eec0b0380b082ee0383082ec20b080ee082c30e0c3bbb0820bc20b820cb082e0c832c20bbc320cba80380ee0282f0280ec20b082e820b0c282ec20b08e08c3b082e82308e0b082c2836eeee⟩

def LowPriceR11B385I248S12P115 : Quote := Quote.make 11 (Fr.frac 248 137) (Fr.frac 249 136) LowPriceR11B385I248S12P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 465 leaves
def LowPriceR11B385I255S5P105Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 86199 10000, Fr.frac 5075105 268435456, Fr.nat 0,
    0xbba8003c30383082ee03802ec203b0c3820b02ee0c20b80b03830eec0e0c3b082e0c380b0ec20bbbba800e020bb020b83082ec20f0c383082ee02c0e03b820b0380eef082c20b820b082ec20cb820f082e0c3832f082ee830380ee02c0e03bb082c0e03b820b0380eec320cb08e0c832c3b820b082e082c20bb082c3820b0eeee8200bb00e8080eec20b0c3830ee080ec30e0c3bb082c20b820b082ec20b0e082c3b820b082e082c20bb082c3820b0eee830380ee02c0e03bb082c30e820b082ec20b082e082c20bb082c3820b0ee820b082e08c20bb0c2830ec20b0e80e0b0c2831eeeeeeee⟩

def LowPriceR11B385I255S5P105 : Quote := Quote.make 11 (Fr.frac 51 26) (Fr.frac 256 129) LowPriceR11B385I255S5P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 859 leaves
def LowPriceR11B385I256S0P104Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 101797 10000, Fr.frac 1 256, Fr.frac 125569663 134217728,
    0xba80000ee02c080ee02c082e0c0e03bbbba8003b02c0e082f02c302e0c20bb820f0c20b830380eeee80e03b080ec0b0380ee082c0e0c3bb80e03b082c30e0c3b820b0c3830eeeee800bb02802ec3082e02c203bb0c38302ec20b0c38302ee080ec3082e0c20bbb83082e02c20bb0380ec3082e0c20bb830e0c3b0c20b820b082eeee8082e02c0e00bbb0c30e80b0280eec20b03830ee080ec30e0c0bbb0c383082ec20b080ee082c0e0c3bb80b082e082c203bb0380ec30e0c3b830e0c3b0c38302eeee820b0c383082ee0380ec3082e082c203bbb082c3082e8203b0c283082eec203b0c3830ee0c3830ec30e0c20bbb0c38302ec0b082e082c20bb820b082e082c203bb080ec30e0c3b830e0c3b0c3830eeee80e0c3b02c20b820b082ee0c0b83082ec20b0380ee080ec30e0c0bbbb080ec20b082e80e0c3b0c0e80b082eec0e0c3b0c3830ee0c3830ec30e02c20bbb0c38302ec3082e082c20bb820b082e082c203bb082c0e0c3b830e0c3b0c3830eeee830e0c20bb082c20b820b080eee082c20b820b082ec203b0c3830ee03830ec302e02c20bbbb079c2709e9c1e71c79e71c79c71e79e9eeeeeeee⟩

def LowPriceR11B385I256S0P104 : Quote := Quote.make 11 (Fr.frac 256 129) (Fr.frac 257 128) LowPriceR11B385I256S0P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 549 leaves
def LowPriceR11B385I256S2P106Tree : PriceTree :=
  ⟨Fr.frac 33569 1000000000, Fr.frac 49347 5000, Fr.frac 1555281 268435456, Fr.nat 0,
    0x3ba800c00ee02c30802ee02c3080ee02c0e0c3bbbba80203b080ec0e080ef080ec30e0c20bb80e082f0c20b820f082eee80e00bb0380ec20b0c3830ee082c30e0c3bb80e0c3b082c30e0c3b820b0c3830eeeee8200bb028082ec3082e02c0e0c3bb0c20b83082ec20b0c3830ee0380ec30e0c3bb83082e082c203bb03830ec30e0c3b830e0c3b0c3830eeee8080ee0c0e00bbb0c302e820b0280eec20b03830ee03830ec30e0c3bb0c3830ec30e02c3b8302e02c20bb082c3820b02eee820b0c0b83082ee080ec3082e0c20bbb082c3082e820b0c2830eec20b082e082c203bb082c20b820c3b082ee820b0c3830ee082c30e03bb0c0e83082ec30e0c3b082e823082e0c3b082c30e820b086eeeeeeeee⟩

def LowPriceR11B385I256S2P106 : Quote := Quote.make 11 (Fr.frac 256 129) (Fr.frac 257 128) LowPriceR11B385I256S2P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 30 leaves
def LowPriceR11B46I30S7P200Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 14867 1000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3a8002e800e830283086eeeeee⟩

def LowPriceR11B46I30S7P200 : Quote := Quote.make 11 (Fr.frac 15 8) (Fr.frac 31 15) LowPriceR11B46I30S7P200Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 280 leaves
def LowPriceR11B79I49S12P109Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 8867 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x30300eec200b0ec0bba8300e8028082eec200bb0c0b820b0830eee0c20b820f0380eec0e0c20bb02c20b820b082ee0c20b83082ec20b082e082c20bbbb0820c3bc20cb820b0e082c3b082e082c3820b0ec20bbc32083cba8020b808ee02382f0c20b83082ec308e082f08c23830ee80e0b082c20b830eec320b082e08c3b082e823082e08f082c2836eeee⟩

def LowPriceR11B79I49S12P109 : Quote := Quote.make 11 (Fr.frac 49 30) (Fr.frac 50 29) LowPriceR11B79I49S12P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 261 leaves
def LowPriceR11B79I50S11P109Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 13711 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec20302ec20cbba80c08082ee080ec0b03802ee082c3082e0c20bbbb0820c3bc3202c0bb80b082e082c20bb082c2820b082ee082c20b820b082ec20b082e082c23bbc20cb20c820bcba80e082f082c20b0c20b8308ee820b08c0e8308eec20b082e08c23b082c3832e0c382c20bb082c832e8230382e03b0c82c3282309eeeee⟩

def LowPriceR11B79I50S11P109 : Quote := Quote.make 11 (Fr.frac 50 29) (Fr.frac 51 28) LowPriceR11B79I50S11P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 288 leaves
def LowPriceR11B79I50S12P109Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 17669 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x30300eec2080b0ec0bba8302802802eec203b0c20b820b0830eee0c20b80b0380eec0e0c20bb02c20b820b082ee0c20b83082ec20b082e082c20bbbb0c820c3bc20cb820b02e082c20bb0c832e082c20b820b0ec320bbc0b2083cba8020b808ee0282f0c0e8082ec308e0c3b082c23830ee80e0b082c2830eec230e0cb082e082c3b082e823082e03b082c2836eeee⟩

def LowPriceR11B79I50S12P109 : Quote := Quote.make 11 (Fr.frac 50 29) (Fr.frac 51 28) LowPriceR11B79I50S12P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 284 leaves
def LowPriceR11B79I51S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 13689 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec20302ec202cbba80c08082ee082c0b03802ee082c3082e0c20bbbb0380a0c0bbc30e082c20bb820b082e082c20bb082c2820b082ee082c20b820b082ec20b082e082c20bbbc20cb202c8320bc3ba80e082f082c20b0c20b83082ee820b082c30e83082eec20b082e082c20bb082c238230ee0c382c320bb082c8232e8230382e03b0c282c3282309eeeee⟩

def LowPriceR11B79I51S11P108 : Quote := Quote.make 11 (Fr.frac 51 28) (Fr.frac 52 27) LowPriceR11B79I51S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 272 leaves
def LowPriceR11B79I51S9P108Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 51841 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0xc202c0bbba8003b003b83028082ee082c3082e082c0e03bbbc0e02c20bb0832e03830ec320c3b830a0c3b02c3a0c3830ec320cbbc20b2082cbba8028082ec0e03b082c0e03b820b0382ee0380ec20b082e08c20bbb0c3830ec20b8320b082ec320b820b082e082c3b082ee8082e023b082c30e823082ec30e0cb082e830e0b08c28309eeeeee⟩

def LowPriceR11B79I51S9P108 : Quote := Quote.make 11 (Fr.frac 51 28) (Fr.frac 52 27) LowPriceR11B79I51S9P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 891 leaves
def LowPriceR11B79I52S0P103Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 21027 2000, Fr.frac 1 256, Fr.frac 62739723 67108864,
    0xba80000ee03c080ee02c080ee0c0e00bbbbba8003b02c3082c3082e0c0e03bba082c30c0e03ba02c03a0c20bbbb80e03b080ec20b0c20b83082ee082c3082e0c20bbb80e03b082c3082e0c20bb820b0c20b83082eeeee800bb02802ec3082e02c0e03bb0c383082ec20b0c20b83082ee0380ec3082e0c20bbb83082e02c20bb03830ec3082e0c20bb830e0c3b02c20b820b082eeee8082e02c0e00bbb0c30e80b0280eec20b03830ee080ec30e0c0bbb0c383082ec20b080ee082c0e0c3bb80b082e082c203bb0380ec30e0c3b830e0c3b0c38302eeee820b0c383082ee0380ec0b082e082c203bbb082c0f082e8203b0c383082eec203b0c3830ee0c3820bc30e0c20bbb0c38302ec0b082e082c20bb80b082e082c203bb080ec30e0c3b830e0c3b0c3830eeee80e0c3b02c20b820b082ee0c0b80b082ec20b0380ee080ec30e0c0bbbb080ec30e0c3b80e0c3b0c20b80b082eec0e082f0c3830ee082c20b820b03830eef0c38302ec302e082c20bb80b082e0c28302ef082c0e0c3b830e0c3b0c3830eeee830e0c20bb082c20b820b080eee082c20b820b082ec203b0c3830ee03830ec302e02c20bbbb079c71e79c709e709c71e9e79eeeeeeee⟩

def LowPriceR11B79I52S0P103 : Quote := Quote.make 11 (Fr.frac 52 27) (Fr.frac 53 26) LowPriceR11B79I52S0P103Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 344 leaves
def LowPriceR11B96I48S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3359 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300c0bbc02cba803f000ee800a00bb83020b83082eeec0e02c203bb0c3820c3b0832ee038302ec302e082c20bb80e03b0820bc20ba0380ec20b082e082c20bbbc0b02e082c20bb0c3820b0ee082c20b82082f082ec20b0e082c3bbb080b2c820b0e082c3b0ee83082c3082e0c20bb8230382ee008e0b80a0bf0380ec308e0c3b820b0382ec230e0cb0c3a082c20bb820b082e0c3b082c3832ec20b0e082f0e820f082e082f08c3831eeeee⟩

def LowPriceR11B96I48S12P105 : Quote := Quote.make 11 (Fr.nat 1) (Fr.frac 49 47) LowPriceR11B96I48S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 384 leaves
def LowPriceR11B96I48S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 6583 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3002c03bb00cbc0ba800b80383082eee002380ee00e0bb80282e0bf0380b080eec2080b02ef0820b082ee8203b0c0b80b082ee0383082ec20b082e082c20bbb082c20b8203b0830eec20b0ca0830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0cb082eeec202c3b082e0832c20b820b0a082c3bc320cbb0832e830e082f082c20b823082ee082c20b8308ef082c320b820b082ec20b082e082c23b830e08f0c82ee082c20b823f08c3832c20b820b0ec328320f09eeee⟩

def LowPriceR11B96I48S14P105 : Quote := Quote.make 11 (Fr.nat 1) (Fr.frac 49 47) LowPriceR11B96I48S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 353 leaves
def LowPriceR11B96I49S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 16861 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00c0bbc02cba80f000ee800a00bb83020b83082eeec0e02c203bb02c0b820c3b0832ee03830ec302e082c20bb80e03b0820bc20ba0380ec20b082e082c20bbbc20b082e082c20bb02c3820b0ee082c20b82082f082ec20b0e082c3bbb0c820b2c820cb0e0c82c3b0ee8302c3082e0c20bb830382ee008e0b80a0bf0380ec308e0c3b820b0382ec230e0c3b08c3a082c20bb820b082e0c3b082c23832ec20b0e082f0e820f082e082f08c3831eeeee⟩

def LowPriceR11B96I49S12P105 : Quote := Quote.make 11 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR11B96I49S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 397 leaves
def LowPriceR11B96I49S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3263 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x30c02c0c0bbb002cbc0ba800b8038082eee00380ee020bb8082e0bf0380b080eec20280b082ef0c3820b082ee8203b0c0b80b082ee0380ec20b082e082c20bbb082c20b8203b03830eec20b0c3a0c3830ec20cbb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e0c3b0c82eeec2082c0bb082e0832c20b820b0a082c23bc320cbb0c832e80e082f082c20b8308ee08c20b8308ef082c30e0b820b082ec20b082e082c23b830e08f0c82ee082c20b823f082c3832c20b820b08ec328320f09eeee⟩

def LowPriceR11B96I49S14P105 : Quote := Quote.make 11 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR11B96I49S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 362 leaves
def LowPriceR11B96I50S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 16917 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00c0bbc02cba80f002e80203b83020b83082eeec0e02c203bb02c0b820c3b0830eee03830ec302e082c20bb80e03b0820bc20ba0380ec20b082e082c20bbbc20b082e082c20bb082c3820b082ee0830ec20b82082f082ec20b082e082c23bbb0c820b0ec2820cb0e0c832c3b0ee830c3082e0c20bb830382ee00e0b820bf0380ec3082e0c3b820b0382ec20b08e0c3b08c3a0c82c20bb820b082e0c3b082c23832ec20b0e082f0e820f082e08f08c3831eeeee⟩

def LowPriceR11B96I50S12P105 : Quote := Quote.make 11 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR11B96I50S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 408 leaves
def LowPriceR11B96I50S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 6463 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x30c02c0c0bbb0202c3bc0ba800b8038082eee00380ee020bb808e0bf0380b080eec20280b082ef0c3820b082ee820b0c0b80b082ee0380ec20b082e082c20bbb082c20b8203b0c3830eec20b0c3a0c3830ec320c3bb80e0c3b0c3830ee0c380ec30e0c3bb0c3830ec30e0c3b830e0c3b0c82eeec32082c0bb0832e0c830ec20b820b0a082c20bbc0b208cbb0c820b2e80e082f082c20b8308ee08c20b808ef082c0e0b820b082ec20b082e082c23b830e08f0c382ee082c20b823f082c3832c20b820b08ec328320f09eeee⟩

def LowPriceR11B96I50S14P105 : Quote := Quote.make 11 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR11B96I50S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 345 leaves
def LowPriceR11B96I51S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 24261 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc030ec0bba8002ec0b00b80b08302eee00b80a020bbc0e0c20bb02c20b820b080eee0c20b820f082ec0e03b0c3830ee0380ec30e0c3bbbb02c28202c0bb0832ec0b2820b082e0832c20bb0c820b2e0c3830ec20b8320b082ec20b20cbb0c832ee80380ee020b820bf020b8082ec308e03b0820bc20ba0382c30e0c3bb808e03b082c20b82308eec20b082e08c3b0c82e082c28230ef0c832e820f0c382e0382f0c82c20b82309eeeee⟩

def LowPriceR11B96I51S11P105 : Quote := Quote.make 11 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR11B96I51S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
