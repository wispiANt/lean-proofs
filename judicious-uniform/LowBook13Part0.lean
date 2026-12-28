module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 197 leaves
def LowPriceR12B115I72S12P112Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10081 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec2030ec0bba808082ec0b00b80b082ee00b83082ec20b03830ee0380ec30e0c3bbb0820bc20cb830e0c3b082e0c3830ec20bbc32083cba80380ee02382f0280ec0e0b0c382e820b08c280eec320b082e08c3b082e823082e08f082c2836eeee⟩

def LowPriceR12B115I72S12P112 : Quote := Quote.make 12 (Fr.frac 72 43) (Fr.frac 73 42) LowPriceR12B115I72S12P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 221 leaves
def LowPriceR12B115I72S13P112Tree : PriceTree :=
  ⟨Fr.frac 196151773 1000000000, Fr.frac 11939 10000, Fr.frac 59443723 134217728, Fr.nat 0,
    0xbb002f00eec2032c0bba80f002e8300e83080eeec0e0c20bb02c0b820b082ee082c203b820b0380eec0e0c3b0c830ee0c3830ec30e0cbbb0820bc0b820b0e082c3bc20ba830c20b8082ee020b82f08c28308ec20b082e80e0b0c282ec20b0e0cb082e82308e08f08c2836eeee⟩

def LowPriceR12B115I72S13P112 : Quote := Quote.make 12 (Fr.frac 72 43) (Fr.frac 73 42) LowPriceR12B115I72S13P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 556 leaves
def LowPriceR12B115I76S0P107Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 7674 625, Fr.frac 1 256, Fr.frac 249551093 268435456,
    0x3a8000e0c0e0c0e03bbba800b0c0f0c20b830380eee8203b02c03a0c20bb820b0c20b83082eeee803b080ec0e0c20bb0380ec3080ee082c0e03bb830e0c0bb082c0e0c3b8203b0c3830eeee802e0c203bb00e83082ec3082e082c0e0c3bb03830ec302e0c20bb830e0c20bb082c20b820b03830eeee80b0380ee082c3082e02c20bbb02c30e820b0380eec20b080ee0820bc30e0c3bb03830ec30e0c0bb830e0c20bb02c20b820b03830eeee8203b0c383082ee038302ec20b082e082c0e03bbb082c203b820b0c3830eec20b080ee0c30e820b082ef03830ec30e0c3b830e02c20bb02c20b820b0830eeee80e0c3b0c20b80b082ee0c0b83082ec20b080ee082c30e0c3bbb09c279c70a7079c71e7a79eeeeeeee⟩

def LowPriceR12B115I76S0P107 : Quote := Quote.make 12 (Fr.frac 76 39) (Fr.frac 77 38) LowPriceR12B115I76S0P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 113 leaves
def LowPriceR12B148I97S10P120Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 48693 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c0bba8003b00b8303a02c20bbc20b0e0c830ec20bba8028082ec20b0382e082c20bb082c2820b0ee808e03b0282c230e820b086eeeee⟩

def LowPriceR12B148I97S10P120 : Quote := Quote.make 12 (Fr.frac 97 51) (Fr.frac 49 25) LowPriceR12B148I97S10P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 117 leaves
def LowPriceR12B148I97S8P120Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 40011 5000, Fr.frac 8280361 134217728, Fr.nat 0,
    0xbba8000bc0b082e038302ec32082cbba800e020bb0380ec20f2830e0c3b0c832ee8203b0280ec30e0c3b082e80e03b082c32823086eeeeee⟩

def LowPriceR12B148I97S8P120 : Quote := Quote.make 12 (Fr.frac 97 51) (Fr.frac 49 25) LowPriceR12B148I97S8P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 117 leaves
def LowPriceR12B205I132S11P120Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8301 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c02c0bba8002e00e00bbb02c20b820b0c3a082c20bbc0b2082cba80f0082e80282ec20b082e082c23b08c832e8082e03b082c3282309eeeee⟩

def LowPriceR12B205I132S11P120 : Quote := Quote.make 12 (Fr.frac 132 73) (Fr.frac 133 72) LowPriceR12B205I132S11P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 133 leaves
def LowPriceR12B205I132S12P120Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1061 500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec202c0bba800ec30802ee080ec3082e082c20bbb082c0b820b0a082c20bbc320cba8082e08f082c23082e820b082ec20b08e0c3b082e8308e0b082c2836eeee⟩

def LowPriceR12B205I132S12P120 : Quote := Quote.make 12 (Fr.frac 132 73) (Fr.frac 133 72) LowPriceR12B205I132S12P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 247 leaves
def LowPriceR12B205I135S7P109Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 42343 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8000bc0b080b02ee00b8303830eec20c3b082e02c0b820b082ec320cbbba8002e0203bb0c0e03b80b0380eec2082f082e082c3830ef0c832e820b0380ee082c0e03bb0c3832c20b8320cb08eee8200bb00e8082ec20b082e082c20bb082c3820b0ee83082e0c23b0c280ec20b0e80e0b0c2831eeeeeee⟩

def LowPriceR12B205I135S7P109 : Quote := Quote.make 12 (Fr.frac 27 14) (Fr.frac 136 69) LowPriceR12B205I135S7P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 90 leaves
def LowPriceR12B205I135S8P125Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 83221 10000, Fr.frac 8280361 134217728, Fr.nat 0,
    0xbba8003c3082e080ec20cbba800e03b082c32820b082ee8203b080ec20b082e80e03b082c283086eeeeee⟩

def LowPriceR12B205I135S8P125 : Quote := Quote.make 12 (Fr.frac 27 14) (Fr.frac 136 69) LowPriceR12B205I135S8P125Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 404 leaves
def LowPriceR12B205I136S4P106Tree : PriceTree :=
  ⟨Fr.frac 6499 40000000, Fr.frac 106913 10000, Fr.frac 1710815 134217728, Fr.nat 0,
    0x3ba800002ee00ec30383082ee080ec20b082e0380ec320cbbbba80203b080ec302e0280ef0c3830ec320cb83082e0c20bb0c832ee802e0c20bb020b83082ec0e03b0ca0380ec20bb83082e0c20bb0382c20b820b082eeee803b028082ec3080ee082c0e0c3bb0c20b83082ec20b082e082c20bb83082e082c20bb082c20b820b082eee8082e0c0e03bb02c30e820b0280eec20b082e082c0e03bb0832c20b830e0c3b082ee820b0380ee082c0e0bb0c0e83082ec30e0c3b082e8308e0c3b082c32823086eeeeeeee⟩

def LowPriceR12B205I136S4P106 : Quote := Quote.make 12 (Fr.frac 136 69) (Fr.frac 137 68) LowPriceR12B205I136S4P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 319 leaves
def LowPriceR12B301I199S6P107Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 92769 10000, Fr.frac 7527597 268435456, Fr.nat 0,
    0x3bba8003c30380b082ee038080eec203b0c80b2e0c20b820b080eec20b2082cbbba800e020bb020b80380eec20b0c3830ee082c30e820b082ef0c832c8320b2e830380ee0c0e03bb082c20b820b082ec20b208cb820b082e082c20bb0c832eee8200bb00e8082ec20b0380ee082c0e03bb0c3830ec320cb830e0c3b0c82ee83082e0c20bb0c0e83082ec30e0c3b082e8308e03b082c32823086eeeeeee⟩

def LowPriceR12B301I199S6P107 : Quote := Quote.make 12 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR12B301I199S6P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 179 leaves
def LowPriceR12B301I199S7P113Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 87739 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3bba8003c30830ee0383082ec20b082e03830ec20bbba800e020bb020b83082ec30e082f082e83082e0c20bb082c3820b0eee8203b028082ec3082e0c20bb082c3820b0ee8082e023b0280ec20b0e820b0c2831eeeeeee⟩

def LowPriceR12B301I199S7P113 : Quote := Quote.make 12 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR12B301I199S7P113Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 499 leaves
def LowPriceR12B301I200S1P107Tree : PriceTree :=
  ⟨Fr.frac 7629 500000000, Fr.frac 29051 2500, Fr.frac 262137 67108864, Fr.nat 0,
    0xba80002e0c00ee0c0e0c203bbbba800b02c202f0c0e03b820b0c3830eee8203b082c30c20ba0c0e03bb80e03b02c0e03b820b0380eeeee803b080ec02e0c203bb03830ec20b0380ee082c0e0c3bb83082e0c20bb082c30e0c3b80e0c3b0c3830eeee8082e0c0e03bb0c0e83080eec20b080ee082c30e0c3bb0c3830ec30e0c20bb830e02c20bb082c20b820b082eee820b038302ee082c3082e0c20bbb082c302e820b02830eec20b082e080ec30e0c3bb0830ec20cb830e0c3b0c832ee820b0c383082ee0380ec3082e0c23bb082c30e820b082ec30e0c3b0c380b0ee820b082e082c20bb02830ec20b02e830e03b0c28309eeeeeeeeee⟩

def LowPriceR12B301I200S1P107 : Quote := Quote.make 12 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR12B301I200S1P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 347 leaves
def LowPriceR12B301I200S5P107Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 101603 10000, Fr.frac 5075105 268435456, Fr.nat 0,
    0xbba800c08082ee00ec0b080b0ee0383082ec20b082e0830ec20bbbba80200bb03802ec3080ee00e83082ef0c3830ec20b830e0c3b082ee8082e0c20bb0c20b83082ec20b0a082c3b83082e0c20bb082c3820b0eeee8203b028082ec0b0380ee082c0e0c3bb0c20b83082ec20b0e082c3b83082e0c20bb082c3820b0eee8082e0c0e03bb0c30e820b082ec3082e0c20bb082c380b0ee820b082e0c23b0280ec20b0e80e0b0c2831eeeeeeee⟩

def LowPriceR12B301I200S5P107 : Quote := Quote.make 12 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR12B301I200S5P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 219 leaves
def LowPriceR12B385I255S6P111Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 12029 1250, Fr.frac 7527597 268435456, Fr.nat 0,
    0xbba800c0802ee080ec0b082e03830ec3202cbbba80200bb03802ec3082e0280ef082c820b2e8082e0c20bb0c3830ec320b830e0c3b082eee8203b028082ec3082e02c20bb0c3830ec20b830e0cb082ee8082e0c20bb0c2830ec20c3b082e830e03b082c32823086eeeeeee⟩

def LowPriceR12B385I255S6P111 : Quote := Quote.make 12 (Fr.frac 51 26) (Fr.frac 256 129) LowPriceR12B385I255S6P111Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 398 leaves
def LowPriceR12B385I256S3P107Tree : PriceTree :=
  ⟨Fr.frac 18463 250000000, Fr.frac 27753 2500, Fr.frac 1153429 134217728, Fr.nat 0,
    0xba80000ee02c0802ee02c3082e02c20cbbbba8003b082c0e082f080ec30e0c3b80e03b0c3830eee80e00bb0380ec20b0c3a082c20bb80e03b082c20b820b082eeee803b02802ec3082e02c0e03bb0c383082ec20b082e082c20bb83082e02c20bb080ec20cb80e03b0c832eee8082e0c0e03bb0c30e820b0280eec20b080ee080ec30e0c3bb0c3830ec320cb830e0c3b0c832ee820b0380ee082c30e0c3bb082c30e820b082ec30e0c3b0c3830ee820b082e08c20bb0280ec0b0e80e0b0c28309eeeeeeeee⟩

def LowPriceR12B385I256S3P107 : Quote := Quote.make 12 (Fr.frac 256 129) (Fr.frac 257 128) LowPriceR12B385I256S3P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 189 leaves
def LowPriceR12B79I50S10P112Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 22581 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c20cbba802003bb03c203b820b0283082ee080ec20b082e082c20bbbc20c3b02e082c3820b2082cbc20bba83002e80280eec0e03b082c20b820b082ee0382c30e0cbb08c832c38320b0ee8082e082f08c2830ec20b0e820b086eeeee⟩

def LowPriceR12B79I50S10P112 : Quote := Quote.make 12 (Fr.frac 50 29) (Fr.frac 51 28) LowPriceR12B79I50S10P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 205 leaves
def LowPriceR12B79I50S12P112Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 20377 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec2030ec0bba80802ec0b00b80b082ee038082ec20b03830ee0380ec3082e0c23bbb0820bc20cb830e02c3b082e082c3830ec20bbc0b2083cba80380ee0382f0280ec0e0b0c380ee820b08c280eec30e0b082e082c23b0c82e823082e08f082c2836eeee⟩

def LowPriceR12B79I50S12P112 : Quote := Quote.make 12 (Fr.frac 50 29) (Fr.frac 51 28) LowPriceR12B79I50S12P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 200 leaves
def LowPriceR12B79I51S11P112Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 15991 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec200ec20cbba80080ee0c082e0c203bbb080ec202c3b80e0c20bb0820bc20ba0c20b820b082ec20b082e082c23bbc20cb20c832c3ba80f0c0b0380ee8302808eec23082e0c3b082c3832e0c382c20bb082c8232e83082e03b0c282c3282309eeeee⟩

def LowPriceR12B79I51S11P112 : Quote := Quote.make 12 (Fr.frac 51 28) (Fr.frac 52 27) LowPriceR12B79I51S11P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 213 leaves
def LowPriceR12B79I51S12P112Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2537 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec2030ec0bba80802ec0b0280b082ee038082ec20b038302ee0380ec3082e0c20bbbb0830ec20cb830e082c0bb03c3a082c23820b0ec320bbc0b2082cba8082e0282f0280ec0e0b0c380ee820b08c280eec30e0cb082e082c23b0c82e823082e0b082c28309eeeee⟩

def LowPriceR12B79I51S12P112 : Quote := Quote.make 12 (Fr.frac 51 28) (Fr.frac 52 27) LowPriceR12B79I51S12P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 184 leaves
def LowPriceR12B79I51S9P112Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 60921 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0x20c3bba80300b803a0c0e020bbbc20c0bb0832e082c20b80e082f0c832ec32082cbba8080ec0b0c20b83082ee082c3082e0c3bb082c20b820b082ec32820b08e0c3b082ee80e03b0c0e83082ec320b082e80e0b0c28309eeeeee⟩

def LowPriceR12B79I51S9P112 : Quote := Quote.make 12 (Fr.frac 51 28) (Fr.frac 52 27) LowPriceR12B79I51S9P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 696 leaves
def LowPriceR12B79I52S0P104Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 121233 10000, Fr.frac 1 256, Fr.frac 124737055 134217728,
    0x3a80002e0c00ee0c02e0c203bbbba800b02c202f0c0e0c0bb820f0c20b83082eee8203b082c30280ee0c0e03bb8203b02c0e03b820b0380eeeee803b080ec02e0c203bb0380ec20b0c3830ee082c30e0c3bb8302e0c20bb080ec30e0c0bb80e0c3b0c20b83082eeee8082e0c0e03bb0c0e83080eec0b080ee082c30e0c3bb0c3830ec0b082e082c203bb83082e02c20bb082c0e0c3b80e0c3b0c3830eeee820b038302ee080ec3082e02c20bbb082c302e820b03830eec20b03830ee03820bc30e0c3bb0c3830ec302e02c20bb8302e082c20bb082c203b820c3b0c3830eeee80e03b0c20b80b082ee0c383082ec20b080ee082c0e0c3bbb082c0e0c3b8203b0c383082eec20f03830ee082c20b820b080eef0c3830ec30e0c20bb8302e0c2830ef082c20b8203b0c3830eeee830e0c3b02c20b820b082ee0c20b820b082ec20b03830ee080ec30e0c0bbbb09c1e79c71e709c71e9e79eeeeeeee⟩

def LowPriceR12B79I52S0P104 : Quote := Quote.make 12 (Fr.frac 52 27) (Fr.frac 53 26) LowPriceR12B79I52S0P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 333 leaves
def LowPriceR12B96I48S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 749 400, Fr.frac 80153899 268435456, Fr.nat 0,
    0x302ec02cba80f002e80203b83038082eeec20c0bb0c3820b082ee080ec30e02c20bb820b083c20ba0380ec20b082e08c20bbbc0b02e082c20bb02c3820b02ee082c20b82082f082ec20b082e082c23bbb00bc3820cb0e0c832c3bc0ba830c082e023b830382ee008e0b80a0bf0382c3082e0c3b820b0c382ec20b082e08c3b083c3a0c382c20bb820b082e0c3b082c23830eec20b0e0c82f0e820f082e082f08c3831eeeee⟩

def LowPriceR12B96I48S12P105 : Quote := Quote.make 12 (Fr.nat 1) (Fr.frac 49 47) LowPriceR12B96I48S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 374 leaves
def LowPriceR12B96I48S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7231 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c03bb00f0ec0ba80380802eee00380ee020bb8082e0bf083082ec2080ef080b02ee820b0383082ee0380ec0b082e082c20bbb02c20b820b080eec20b0ca0830ec20bb8203b0c3830ee0380ec30e0c3bb0c3830ec320cb830e0c3b0c832eeec202c3b082e0832c20b820b0a082c20bbc320cbb00bca80e082f082c20b83082ee082c20b8308ef0382c30e0b820b082ec30e0b082e082c20bb8308e082f08c382ee082c30e0b823f082c38230ec20b820b08ec32830e0f09eeee⟩

def LowPriceR12B96I48S14P105 : Quote := Quote.make 12 (Fr.nat 1) (Fr.frac 49 47) LowPriceR12B96I48S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 337 leaves
def LowPriceR12B96I49S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 18809 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x302ec02cba80f002e8020b8038082eeec20c0bb0c38203b0832ee080ec30e02c20bb820b083c20ba0380ec0b082e0c20bbbc0b02e082c20bb02c3820b082ee082c20b82082f082ec20b082e082c20bbbb0820bc3820cb0e0c832c3bc20ba830c082e023b830382ee00e0b80a0bf0382c3082e0c3b820b0c382ec20b082e08c3b083c3a0c382c20bb820b082e0c3b082c20b830eec320b0e0c82f0e820f082e082f08c3831eeeee⟩

def LowPriceR12B96I49S12P105 : Quote := Quote.make 12 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR12B96I49S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 386 leaves
def LowPriceR12B96I49S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 287 400, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c03bb00f0ec0ba8038080eee0082e020bb808e0bf083082ec208302ef080b082ee820b0383082ee080ec0b082e082c20bbb02c20b820b080eec20b0c3a0830ec20cbb8203b0c3830ee0380ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3832eeec202c0bb0832e0830ec20b820b0a082c20bbc0b2082c3bb0820bca80e082f082c20b83082ee08c20b808ef082c30e0b820b082ec30e0b082e082c20bb8308e082f08c382ee082c30e0b823f082c238230ec20b8320b08ec232830e0f09eeee⟩

def LowPriceR12B96I49S14P105 : Quote := Quote.make 12 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR12B96I49S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 342 leaves
def LowPriceR12B96I50S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 9441 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x302ec02cba80f002e8020b803802eeec20c20bb0c0b820c3b0830eee080ec30e0c20bb820b082c20ba082c30a0c20bbbc0b082e082c20bb082c0b820b082ee080ec20cb80e0b0c82ec20b082e082c20bbbb0820bc0b8320cb02e0c832c23bc20ba830c082e03b830382ee00e0b820bf082c3082e0c3b820b0382ec20b0a08c23b082c23a0c382c20bb820b082e0c3b082c20b830eec320b0e0c82f082e820f082e082f082c3831eeeee⟩

def LowPriceR12B96I50S12P105 : Quote := Quote.make 12 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR12B96I50S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 401 leaves
def LowPriceR12B96I50S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7113 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c03bb002f02ec0ba8038080eee0082e020bb808e0bf083082ec208302ef0820b082ee820b0383082ee080ec3082e02c20bbb082c20b820b080eec20b0c3a03830ec320c3bb8203b0c3830ee0380ec30e0c3bb0c383082ec30e0c3b830e0c3b0c3830eeeec2082c0bb0832e0c830ec20cb8320cb0ca082c20bbc20b0e082c3bb0820bca80e082f0c20b8308ee08c20b808ef082c30e0b820b082ec30e0b0c82e082c20bb8308e082f08c382ee082c0e0b823f082c20b8230ec320b8320b08ec232830e0f09eeee⟩

def LowPriceR12B96I50S14P105 : Quote := Quote.make 12 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR12B96I50S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 330 leaves
def LowPriceR12B96I51S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 27257 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec02c0bba800ec0b0380b080eee0380a00bbc203b0c20b820b082ee0c20b83082ec20b03830ee082c30e0c3bbbb08202c0bbc203c3b820b082e0832c20bb02c820b0ee0c3830ec20b830e0c3b082ec20b0e082c3bbc0b20820bcba8082e03820bf020b8082ec0a03b082c0e0ba0382c30a0c3bb80e03b082c20b823082eec20b082e082c23b08c832e082c28230ef0c832e820f0c382e0382f0c82c20b820f09eeeee⟩

def LowPriceR12B96I51S11P105 : Quote := Quote.make 12 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR12B96I51S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 342 leaves
def LowPriceR12B96I51S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1184 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0x302ec02cba83002e8020b80380eeec20c20bb0c0b820c3b0830eee080ec0e0c20bb820b082c20ba082c30a0c20bbbc0b082e082c20bb082c0b820b082ee080ec20c3b80e0b0c382ec20b082e082c20bbbb0820bc0b8320cb082e082c832c20bbc20cba80c0e03b830382ee00e0b823f082c3082e0c3b820b0382ec20b0a08c23b082c23a0c382c20bb823082e0c3b082c20b8230eec320b0e0c82f082e820f082e082f082c3831eeeee⟩

def LowPriceR12B96I51S12P105 : Quote := Quote.make 12 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR12B96I51S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 412 leaves
def LowPriceR12B96I51S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1409 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3002c00bbb002f02ec0ba8038080eee0082e020bb808e0bf083082ec208302ef03820b082ee820b038302ee082c3082e0c20bbb082c20b820b080eec20b0c3a0c3830ec30a0c3bb820b0c3830ee082c30e0c3bb0c0b820b082ec0b0e082c3b8308e0c3b08c3830eeeec32082c20bb080b2e0c380b0ec20cb8320cb0ca0c82c20bbc20b0e082c3bb0820bca82082f0c20b8308ee0c20b808ef082c0e0b820b082ec30e0b0c82e082c20bb830e082f08c382ee08c0e0b823f082c20b820b0ec320b8320b082ec20f2830e0f09eeee⟩

def LowPriceR12B96I51S14P105 : Quote := Quote.make 12 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR12B96I51S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 337 leaves
def LowPriceR12B96I52S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 27511 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec030ec0bba800ec0b0380b080eee0380a03bc203b0c20b820b082ee0c0b83082ec20b03830ee082c30e0c3bbbb08202c0bbc203c3b820b082e0830ec20bb082c820b0ee0c3830ec320cb830e0c3b0c82ec20b0e082c3bbc0b20820bcba8082e03823f020b8082ec0a03b082c0e0ba0382c230a0c3bb80e03b082c20b823082eec320b082e082c23b08c832e082c2820b0ef0c832e820f0c382e0382f0c82c20b820f09eeeee⟩

def LowPriceR12B96I52S11P105 : Quote := Quote.make 12 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR12B96I52S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 361 leaves
def LowPriceR12B96I52S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 9497 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x30302ec02cba83002e8020b80380eeec20c20bb02c0b820c3b0830eee082c0e0c20bb820b082c20ba082c30a0c20bbbc0b082e082c20bb082c20b820b082ee080ec30e0c3b80e0b0c3832ec320cb082e082c20bbbb0820cbc0b832082c3b082e082c38230ec20bbc20cba80c0e03b830382ee00e0b823f082c3082e0c3b820b0382ec20b0a082c20bb082c20ba0c382c320bb823082e0c23b082c20b8230eec320b08e0c82f082e820f082e08f082c3831eeeee⟩

def LowPriceR12B96I52S12P105 : Quote := Quote.make 12 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR12B96I52S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
