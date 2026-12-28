module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 312 leaves
def LowPriceR10B115I72S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1442 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec200b02ec0cbba800ec0b00b80b080eee038082ec203b0c20b80b082ee03830ec20b082e082c20bbbb0c3830e02c20bbc32080bc0bb820b082e082c20bb082c3820b0ee082c20b820b082ec20b0e082c3bbc20cb20c820bcba8082e0282f0380ec30e082f082c20b823082ee80e0b082c20b823082eec20b082e082c23b08c3832e0c3823c20bb082c832e8230382e03b0c82c3282309eeeee⟩

def LowPriceR10B115I72S11P108 : Quote := Quote.make 10 (Fr.frac 72 43) (Fr.frac 73 42) LowPriceR10B115I72S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 342 leaves
def LowPriceR10B115I72S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 15039 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b00f0302eec2080b0ec0bba80f002e800e8082eec0e0c20bb02c20b820c0bb0c3820b082eee082c0e0c0bb82082f0c20b83082eec0b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbb0c383202c3bc20cb820b0e082c3b082e082c3820b0ec20bbc3208cba8020b8082ee00e82f082c20b823082ec20b082e082f082c23830ee8308e03b082c20b830eec320b082e08c3b082e823082e03b082c2836eeee⟩

def LowPriceR10B115I72S12P108 : Quote := Quote.make 10 (Fr.frac 72 43) (Fr.frac 73 42) LowPriceR10B115I72S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 338 leaves
def LowPriceR10B115I74S10P107Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 32881 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c2002ec202cbba8000ee0082e0c0e03bbb08203bc30e0820bc20c3bb83082e02c20bb082c20b80e0c3b0c3830eee082c0e03b820b03830eec30e0c3b0c3830ee0c3830ec30e0c3bbbc32082c3b02e0c820bc20b820b0e082c3bc20bba8082f00b0380ee830c0e83082eec20b0c380ee082c20bb0c3830ec320b8320b082ee082c20b830ec20b08e0c3bb082c8232c38320b0ee8302380ee023b082c2830ec20b0e820b086eeeee⟩

def LowPriceR10B115I74S10P107 : Quote := Quote.make 10 (Fr.frac 74 41) (Fr.frac 15 8) LowPriceR10B115I74S10P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 364 leaves
def LowPriceR10B115I74S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1153 500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec2080b02ec202cbba800ec300b80b080eee03802ec203b0c20b820b082ee038302ec20b0380ee082c0e03bbbb0c38302e082c20bbc30e0820bc20bb820b082e03830ec30e0c3bb082c20b820cb082ee0c3830ec30e0c3b830e0c3b0c3832ec320b082e082c20bbbc20cb20c820bc3ba8082e0282f0280ec308e0c3b082c20b820b082ee80e0b082c30e823082eec30e0b082e082c20bb082c38232e0c382c320bb082c832e8230382e03b0c82c3282309eeeee⟩

def LowPriceR10B115I74S11P107 : Quote := Quote.make 10 (Fr.frac 74 41) (Fr.frac 15 8) LowPriceR10B115I74S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 175 leaves
def LowPriceR10B115I75S10P115Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1789 500, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc00ec20cbba800e0200bbb00bc20c3b820b028302ee0380ec0b082e082c20bbbc20cb0e082c38320cbc20bba80f0082e80280eec0e03b08c23830ee0382c30e0bb0c82c820b2e8082e03b0c280ec230e820b086eeeee⟩

def LowPriceR10B115I75S10P115 : Quote := Quote.make 10 (Fr.frac 15 8) (Fr.frac 76 39) LowPriceR10B115I75S10P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 177 leaves
def LowPriceR10B115I75S8P115Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 11641 2000, Fr.frac 8280361 134217728, Fr.nat 0,
    0x3bba80080e020bbc203b0832e0c20b830a02c20bbc20b2082cbba802c30380ee0c0e03bb082c20b820b082ec20b20cb820b082e08c23b0c832ee80e023b00e83082ec30e0c3b0c832e8308e03b082c32823086eeeeee⟩

def LowPriceR10B115I75S8P115 : Quote := Quote.make 10 (Fr.frac 15 8) (Fr.frac 76 39) LowPriceR10B115I75S8P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1060 leaves
def LowPriceR10B115I76S0P103Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 44471 5000, Fr.frac 1 256, Fr.frac 15782403 16777216,
    0x3ba800c00ee03c303802ee02c30380ee02c0e0c20bbbbba80203b080ec20b083c30380ee0c0e03bba080ec20b0c0e83082ee082c3082e0c20bbbb80e00bb0380ec20b0c20b83082ee082c3082e0c20bbb80e0c3b082c3082e0c20bb80e03b0c20b83082eeeee8200bb028082ec3080ee02c0e0c3bb0c20b83082ec0e03b0c20b83082ee03830ec3082e0c20bbb83082e082c0e03bb0c3830ec0b082e082c20bb830e0c0bb082c20b820b0380eeeee83080ee02c0e0c20bbb02c302e820b0280eec20b0c3830ee03830ec30e0c20bbb0c20b80b082ec20b0c3830ee0380ec30e0c3bb820b080ee082c0e0c3bb0c3830ec30e0c3b830e0c3b0c20b80b082eeee820b0c20b83082ee03830ec20b082e082c0e0c3bbb082c20f082e80e03b0c20b83082eec0e0c3b0c3830ee0c3820bc302e082c20bbb0c0b80b082ec20b082e082c0e0c3bb820b082e080ec30e0c3bb03830ec30e0c3b830e0c3b0c38302eeee830e0c0bb082c20b820b080eee0c20b820b082ec20b03830ee03830ec302e0c20bbbb0380ec30a0c20bb830e0c3b02c20b820b082eec30e0c3b0c3830ee082c3082e8203b0c3830eef0c0b80b082ec20b082e082c203bb820b082e080bc30e0c3bb03830ec30e0c3b830e0c3b0c38302eeee83082e082c20bb082c20b820b03830eee082c20b820b080eec0e0c3b0c38302ee0c3830ec0b082e082c20bbbb1c79c71e79c2709e71c79c709e7a79eeeeeeee⟩

def LowPriceR10B115I76S0P103 : Quote := Quote.make 10 (Fr.frac 76 39) (Fr.frac 77 38) LowPriceR10B115I76S0P103Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 246 leaves
def LowPriceR10B148I92S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2029 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc00ec202cbba8002e002e0c203bbb0820bc203c0bb80e0c20bb082c20b820b082ee0c20b80b082ec20b082e082c20bbbc202c3b0e0820bc3820b20cbc3ba82082f030380ee83020b8082eec20b082e0c20bb082c20b820b08ee0c3820bc30e0cbb0c832c820b2e830382e023b08c23830ec230e820b086eeeee⟩

def LowPriceR10B148I92S10P110 : Quote := Quote.make 10 (Fr.frac 23 14) (Fr.frac 93 55) LowPriceR10B148I92S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 286 leaves
def LowPriceR10B148I92S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 381 250, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00f030eec200b0ec0bba80f002e8028082eec20c0bb02c20b8203b0830eee02c203b82082f0c3830eec302e02c20bb082c20b820b082ee082c20b823082ec20b082e082c23bbb0c820cbc20cb830e02c3b082e0c3832c20bbc320cba8020b8082ee00e82f08c20b83082ec30e082f0c3832e830e0b08c23832ec320b08e08c3b082e823082e03b082c2836eeee⟩

def LowPriceR10B148I92S12P110 : Quote := Quote.make 10 (Fr.frac 23 14) (Fr.frac 93 55) LowPriceR10B148I92S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 252 leaves
def LowPriceR10B148I96S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 16857 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc00ec202cbba8002e002e020bbb0820bc0e02c20bb80e0c20bb082c2820b082ee0c20b80b082ec20b082e082c20bbbc3202c3b02e082c3820b2082cbc20bba802f030380ee800e8082eec20b082e08c20bb082c20b820b082ee0c23830ec230e0c3bb08c832c38320b0ee830382e023b08c2830ec230e820b086eeeee⟩

def LowPriceR10B148I96S10P110 : Quote := Quote.make 10 (Fr.frac 24 13) (Fr.frac 97 51) LowPriceR10B148I96S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 276 leaves
def LowPriceR10B148I96S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 11779 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec20302ec20cbba802c30383082ee080ec20b0383082ee080ec3082e082c20bbbb0380a0c0bbc32082c0bb820b082e082c20bb082c2820b0ee082c20b820b082ec20b0e082c3bbc20cb20c820bcba802e0282f082c0e03b0c20b8308ee820b082c30e8308eec20b082e08c23b08c3832e0c382c20bb082c832e8230382e03b0c82c3282309eeeee⟩

def LowPriceR10B148I96S11P110 : Quote := Quote.make 10 (Fr.frac 24 13) (Fr.frac 97 51) LowPriceR10B148I96S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 698 leaves
def LowPriceR10B148I98S3P104Tree : PriceTree :=
  ⟨Fr.frac 18463 250000000, Fr.frac 41287 5000, Fr.frac 1153429 134217728, Fr.nat 0,
    0xbba8003c0800eee0820bc0b00b80b0832ee038302ec203b0c380b0ee0c383082ec20b0e082c20bbbbba800e00bb03802ec0e00bb0c20b80a00bbc20cb082e0c3830ec20bba0c20b83082ec3082e0c20bb082c2820b0ee0c20b83082ec20b0e082c3bbb83082e0c0e03bb0c20b83082ec3082e0c20bb082c3820b0ee0c20b83082ec20b0e082c3bb83082e082c203bb0c20b830ec20b2082cb830e0c3b0c832eeee8200bb00e8082ec20b03830ee080ec302e0c20bbb082c0e03b820b0380eec30e0c3b0c832e0c3830ec320cbb820b03830ee080ec30e0c3bb0c3830ec320cb830e0c3b0c832eee830380ee082c082e0c20bbb082c3082e820b0c283082eec0e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e0c20bb0c830eee8203b0c20b83082ee0380ec3082e0c23bb082c30e820b082ec20b082e083c20bb0c380b0ee820b082e08c20bb0c3830ec20f0e80e0b0c3831eeeeeeeee⟩

def LowPriceR10B148I98S3P104 : Quote := Quote.make 10 (Fr.frac 49 25) (Fr.frac 99 49) LowPriceR10B148I98S3P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 58 leaves
def LowPriceR10B205I127S12P150Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 20661 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c0cba802c0e0c20bb0820bc0ba80e08f0280ec20b0e820b086eeee⟩

def LowPriceR10B205I127S12P150 : Quote := Quote.make 10 (Fr.frac 127 78) (Fr.frac 128 77) LowPriceR10B205I127S12P150Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 133 leaves
def LowPriceR10B205I135S8P120Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 60421 10000, Fr.frac 8280361 134217728, Fr.nat 0,
    0x3bba800203bc0b082e0c380a0c3bc32082cbba802c082e0c20bb0c3830ec320cb830e0c3b0c82ee80e03b028082ec30e0c3b082e80e03b082c32823086eeeeee⟩

def LowPriceR10B205I135S8P120 : Quote := Quote.make 10 (Fr.frac 27 14) (Fr.frac 136 69) LowPriceR10B205I135S8P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 194 leaves
def LowPriceR10B301I199S6P115Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 75081 10000, Fr.frac 7527597 268435456, Fr.nat 0,
    0xbba8000bc080ee0820bc0b082e0830ec20cbbba80c0e00bb0380ec20b0ca082c20bb83082e0c20bb082c20b820b082eee8200bb00e8082ec3082e0c20bb082c20b820b082ee83082e0c20bb02830ec20b082e830e03b082c283086eeeeeee⟩

def LowPriceR10B301I199S6P115 : Quote := Quote.make 10 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR10B301I199S6P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 296 leaves
def LowPriceR10B301I199S7P109Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 2553 400, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800200bbc03b0820b02ee0c203b830c0ba02c0e03bbc30e0c3b082e082c20b82082f082ec20cbbba802c080ee0c0e03bb082c30e0c20bb820b0c20b830eec20b0e082c3b0ca082c3830ec20bb820b0c3830ee082c30e0c3bb0c832c238320cb0eee802e020bb0c0e83082ec20b0c382e082c20bb082c3820b0ee83082e0c23b0c2830ec20b0e80e0b0c2831eeeeeee⟩

def LowPriceR10B301I199S7P109 : Quote := Quote.make 10 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR10B301I199S7P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 193 leaves
def LowPriceR10B301I199S7P115Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 33669 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3bba80003bc0b0830ee00b80a020bbc20b0e0830ec20bbba802c02e0c203bb0c20b83082ec20b0a082c3b83082e0c20bb082c3820b0eee80e020bb00e8082ec3082e0c20bb082c3820b0ee83082e0c23b0280ec20b0e820b0c2836eeeeee⟩

def LowPriceR10B301I199S7P115 : Quote := Quote.make 10 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR10B301I199S7P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 690 leaves
def LowPriceR10B301I200S4P104Tree : PriceTree :=
  ⟨Fr.frac 6499 40000000, Fr.frac 196 25, Fr.frac 1710815 134217728, Fr.nat 0,
    0xbba8000bc30383080eee038203bc203b0c20b8203b0832ee0c0b830380eec30e0c0bb0c80b2e02c20b820b082ec20b2082cbbbba80c0e020bb00b83082ec30c3a0c0e03bb082c20c3b82082f0c3830eec20b2082cba0c0e03b80b0380eec20b082e082c20bb0823ca082c20b820b082ec320cbbb830380ee082c0e0c3bb082c0e03b820b0380eec20b082e082c20bb0c832e082c20b823082ec320cbb820b0380ee082c0e03bb0c3830ec320cb830e0c3b0c82eeee80e020bb00e83080eec20b0c383082ee0380ec3082e0c20bbb082c0e0c3b820b0c3830eec30e0c3b082e0c3830ec20bb820b0c3830ee082c30e0c3bb0c3830ec20b830e0c3b082eee830380ee082c082e0c23bb082c20b082e820b0c2830eec0e03b0c3830ee0c380ec30e0c3bb0c3830ec20b830e0c3b082ee820b0c3830ee082c30e03bb082c30e820b082ec30e0c3b082e83082e0c3b082c32823086eeeeeeee⟩

def LowPriceR10B301I200S4P104 : Quote := Quote.make 10 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR10B301I200S4P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 509 leaves
def LowPriceR10B301I200S4P106Tree : PriceTree :=
  ⟨Fr.frac 6499 40000000, Fr.frac 79907 10000, Fr.frac 1710815 134217728, Fr.nat 0,
    0xbba8003c0802ee08203bc0b0c380b082ee0383082ec203b0832e0c3830ec320cbbbba80c0e020bb038082ec03a020bb0c0b83082ec320cba0c20b83082ec0e0c3b0ca0c3830ec20bbb83082e0c0e03bb0c20b83082ec30e0c3b082e0c3830ec20bb83082e0c20bb0c3830ec20b830e0c3b082eeee8200bb00e8082ec20b03830ee080ec30e0c20bbb082c20b820b082ec320cb082e0c832c20bb820b082e082c203bb0c832c20b8320cb082eee830380ee082c0e023bb082c3082e820b0c2830eec20b0380ee082c30e0c3bb0c832c20b830e0c3b082ee820b0c3830ee082c30e0bb0c0e83082ec30e0c3b082e83082e0c3b082c32823086eeeeeeee⟩

def LowPriceR10B301I200S4P106 : Quote := Quote.make 10 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR10B301I200S4P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 462 leaves
def LowPriceR10B301I200S5P106Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 75747 10000, Fr.frac 5075105 268435456, Fr.nat 0,
    0x3bba8000bc30383082ee0380a03bc200bb0c3820b02ee0c20b80b03830eec20c3b082e0c3830ec20bbbba80c0e0203bb020b83080eec30c3a0c203bb02c3820f0ec20ba082c0e03b820b0380eec320cb0a0c832c3bb830380ee082c0e0c3bb082c0e03b820b082ec320b0e082c3b820b082e082c20bb082c3820b0eeee80e020bb00e83080eec20b0c3830ee0380ec30e0c3bb082c20b820b082ec20b0e082c3b820b082e082c20bb082c3820b0eee830380ee082c0e03bb082c30e820b082ec20b082e082c20bb082c3820b0ee820b082e08c23b0c2830ec20b0e80e0b0c2831eeeeeeee⟩

def LowPriceR10B301I200S5P106 : Quote := Quote.make 10 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR10B301I200S5P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 107 leaves
def LowPriceR10B385I254S8P125Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 12451 2000, Fr.frac 8280361 134217728, Fr.nat 0,
    0xbba80003bc0b082e03820bc320cbba802c02e020bb0380ec20b80e03b082ee8203b0280ec20b082e80e03b082c283086eeeeee⟩

def LowPriceR10B385I254S8P125 : Quote := Quote.make 10 (Fr.frac 254 131) (Fr.frac 51 26) LowPriceR10B385I254S8P125Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 636 leaves
def LowPriceR10B385I255S5P104Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 36633 5000, Fr.frac 5075105 268435456, Fr.nat 0,
    0x3bba8000bc300b80b0830eee03803a020bbc0e0c20bb082c3820c3b082ee02c0e0c3b80e082f0c20b80b082eec30e082c0bb082e082c20b820b082ec320cbbbba802c02e0c203bb0c203b830380eec20b0c283082ee082c3082e0c20bbb0832c20b820b0a082c3bc320cba0380ec3082e0c20bb80e03b0c20b83082eec20b0e082c3b082e082c3820b0ec20bbb820b038302ee082c3082e0c20bbb0380ec3082e0c3b80e03b0c3830eec230e0c3b082e0c832c3b80e03b0c3830ee0382c30e0c3bb0c832c38320b0eeee80e020bb00e830280eec0e03b0c20b83082ee03830ec3082e0c20bbb082c30e0cb820b082ec20b0e082c3b820b082e082c20bb082c3820b0eee80b0380ee082c0e03bb082c3082e820b0282ec20b082e082c20bb082c3820b0ee820b082e08c20bb0c2830ec20b0e80e0b0c2831eeeeeeee⟩

def LowPriceR10B385I255S5P104 : Quote := Quote.make 10 (Fr.frac 51 26) (Fr.frac 256 129) LowPriceR10B385I255S5P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 773 leaves
def LowPriceR10B385I256S1P105Tree : PriceTree :=
  ⟨Fr.frac 7629 500000000, Fr.frac 5336 625, Fr.frac 262137 67108864, Fr.nat 0,
    0x3ba800c00ee00bc303802ee080ec30380ee082c302e0c20bbbbba80203b080ec20b0380ec3082e02c20bba0380ec20b083c20ba082c3082e0c20bbbb802e0c20bb0380ec20b0c20b83082ee080ec3082e0c20bbb8302e0c20bb0380ec3082e0c20bb80e03b0c20b83082eeeee8200bb028082ec3080ee082c0e0c3bb0c20b83082ec0e0c3b0c20b83082ee0c3830ec3082e0c20bbb820b080ee082c0e0c3bb0c3830ec3082e0c20bb830e0c3b02c20b820b082eeee83080ee02c02e0c20bbb082c3082e820b028302eec203b0c3830ee0c3830ec302e0c20bbb0c20b820b082ec20b082e082c20bb820b082e082c203bb082c20b80e0c3b0832eee8203b0c20b83082ee0380ec20b082e082c20bbb082c20b082e80e03b0c0e83082eec0e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e0c3b0c830eee830e0c3b02c20b820b082ee0c3830ec20b082e08c23bb082c30e820b082ec0b02e082c20bb0c3820b0ee820b0380ee082c20bb0c2830ec20b02e830e03b0c28309eeeeeeeeee⟩

def LowPriceR10B385I256S1P105 : Quote := Quote.make 10 (Fr.frac 256 129) (Fr.frac 257 128) LowPriceR10B385I256S1P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 309 leaves
def LowPriceR10B46I30S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 69319 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800203bc03b0820b02ee0c203b830c0ba02c0e0c0bbbc30e02c3b082e082c20b82082f082ec320cbbba802c080ee0c0e03bb082c3082e0c20bb820b0c20b83082eec20b0e082c3b0ca082c3820b0ec20bb8203b0c23830ee0382c30e0c3bb08c3832c20b8320cb0eee80e020bb00e83082ec20b0c382e082c20bb082c3820b0ee83082e0c23b0c2830ec20b0e80e0b0c2831eeeeeee⟩

def LowPriceR10B46I30S7P108 : Quote := Quote.make 10 (Fr.frac 15 8) (Fr.frac 31 15) LowPriceR10B46I30S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 409 leaves
def LowPriceR10B79I50S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 289 125, Fr.frac 54039747 268435456, Fr.nat 0,
    0xeec2080b02ec202cbba800ec0b00b80b0802eee038082ec203b02c20b820b0380eee0c0b83082ec20b0c3830ee082c30e0c3bbbb0c38302e082c20bbc0b0e0820bc20bb8203b0830ee0c38302ec30e0c3bb082c20b8320cb082ee0c20b820b082ec20b0e08c3b8308e0c3b0c3830eec320cb082e082c20bbbc20cb20c820bcba8082e0282f02808ec3082e0c23b082c30e0b820b082ee80e03b082c308e823082eec30e0cb0c82e082c20bb082c38230ee08c382c320bb082c832e820b0c382e03b0c82c3282309eeeee⟩

def LowPriceR10B79I50S11P106 : Quote := Quote.make 10 (Fr.frac 50 29) (Fr.frac 51 28) LowPriceR10B79I50S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 441 leaves
def LowPriceR10B79I50S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14929 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b002f0302eec2080b02ec0bba80f002e800e8080eeec0e0c203bb082c203b80e02c20bb02c0b820b082eee082c0e0c20bb80e03b02c20b820b082eec20b082e082c30e0c3bb0830ec20c3b830e0c3b0c3830eee0380ec30e0c3b80e0b0c3830eec30e0c3b0c3830ee0c3830ec320bbbb03c380b0e082c20bbc3203c3b820b082e0c832c20bb0c832e0c82c20b820b082ec320cbbc0b2083cba800e0b8082ee00e82f082c3082e820b082ec20b082e08c23b082c20b82308ee83082e03b082c328230eec20b0e0cb082e082c3b082e823082e03b082c28309eeeee⟩

def LowPriceR10B79I50S12P106 : Quote := Quote.make 10 (Fr.frac 50 29) (Fr.frac 51 28) LowPriceR10B79I50S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
