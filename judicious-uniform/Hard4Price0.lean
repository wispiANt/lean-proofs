module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 878 leaves
def LowPriceR3B115I68S9P115Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 1147 5000, Fr.frac 383805 4194304, Fr.nat 0,
    0x2f0c00bb080c0bb0380c3b0832eee800ee002e83020b808eef0c203b8203b0c20b820b03830eeec20c3b0c380b0830eee038302ec30e082f0c380f082ee80b082e082c203bb03830ec30e0c0bb830e0c3b0c20b820b082eeef02c0b80e0c3b0c3830eec0b0e0832c3b80b02e082c20bb02c0b820b082ee0c3820bc30e0c3b820b082e082c20bbc320c3b082e0c3820bc320cbbb0c3830ec3820b0e082c3b082eee802e0c20bb080ec3082e0c20bb80e0c3b082c20b820b082eee0c20b80e0bc30e0c3b082c20b820b082ee0c383c308e0bbb080ec30e0c3b80e0c3b0c3830eec302e0c20bb082c20b820b082ee02c20b820b082ec20b082e082c20bbb830e0c3b0c3830ee0c3830ec30e0c3bb082c20b820b082ec20b082e082c20bb823082e0c23b082c20b820b082eeec20b082e082c20bb082c0b820b0ee082c20b820b082ec20b0e082c3bb083c38320cbc20ba082c20b820b082ec20b0e082c3b820b082e082c23b0c3830eec320b0e082c3bb830e0c3b0c3830ee0382c30e0bb0c3830ec30e0c3b830e0b0c3830eee08c2380ec23082e0c3bb0c3830ec30e0cb830e0cb0c82ec20b0e082c3b820b082e0c3b082c38309eeeeee⟩

def LowPriceR3B115I68S9P115 : Quote := Quote.make 3 (Fr.frac 68 47) (Fr.frac 3 2) LowPriceR3B115I68S9P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 731 leaves
def LowPriceR3B115I69S8P120Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 1491 5000, Fr.frac 8280361 134217728, Fr.nat 0,
    0xf003b0803b0380b0832eee802e00e8080eef00b83038302eec0b0830ee082c0f0830ee80e03b02c20b820b080eeef0c380b0830eec0b0e0830ec20bb830e0c3b0c380b082ee0c0b830a0c3bc20b082e03830ec30e0c3bbb0c380b0ec20cb820b02e0832c20bb0c832eee8203b0c203b820b03830eee03820bc20b0c3830ee082c30e03bbb0c0b83082ec20b0c3830ee0380ec30e0c3bb820b082e082c0e03bb0c3830ec302e0c20bb830e0c3b0c20b80b082eeec30e0c20bb082c30e820b082ee02c20b820b082ec20b082e082c20bbb0c830ec20b820b0a082c3bc320cba082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b0e082c3b082e082c38230ec20bbb820b0380ee082c0e0bb0c3830ec308e0c3b830e0c3b0c3830eee082c20b830ec30e0b0c382e08c23bb082c20b8308ec20b082e08c23b830e0c3b0c3830eec30e0c3b082e0c3832c20bb830e03b0c3830ee08c23b0c82c20b820b086eeeeee⟩

def LowPriceR3B115I69S8P120 : Quote := Quote.make 3 (Fr.frac 3 2) (Fr.frac 14 9) LowPriceR3B115I69S8P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 690 leaves
def LowPriceR3B115I69S9P120Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 1199 5000, Fr.frac 383805 4194304, Fr.nat 0,
    0x2f0c00bb080c3b03803b0832eee802e002e8300b808eef0c203b820b0c0b80b080eeec20c3b0c38302ee03830ec202f0c3830ee8302e02c20bb082c0a0c3b80e03b0c3830eeef0c0b820c3b0830eec0b0e0832c3b830e02c20bb0c3820b02ee082c20b830c3a082c20bbc20b082e0832c20bbb0c830ec3830e0c3b02eee80e0c0bb082c30e0c20bb80e03b0c20b83082eee0c20b80a0bc0e03b0c20b83082ee0382c30e0bbb082c203b820b03830eec30e0c3b0c0b83082ee0c3830ec3082e0c20bbb820b0c3830ee082c30e0c3bb0c3830ec3082e0c23b830e0c3b0c3830eeec20b082e082c20bb02c2820b0ee082c20b820b082ec20b0e0c3bb0c3820bc20ba082c20b820b08ec30e0c3b830e0c3b0c3832ec20b0e082c3bb820b0c380ee082c20bb0c3830ec30e0c3b80e0b0c382ee08c2382c2308e0c3bb0c3830ec320cb830e0b082ec20b0e082c3b820b082e0c3b08c38309eeeeee⟩

def LowPriceR3B115I69S9P120 : Quote := Quote.make 3 (Fr.frac 3 2) (Fr.frac 14 9) LowPriceR3B115I69S9P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 806 leaves
def LowPriceR3B115I71S8P118Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 2987 10000, Fr.frac 8280361 134217728, Fr.nat 0,
    0xf003b0803b0380b0830eeee80e00e8080eef00b8303802eec0b0830ee082c0b0830ee80e03b02c30e820b02830eeef0c0b80b0830eec0b0e0c830ec20bb830e0c3b0c0b820b082ee02c20b820b03830eec20c3b0830ee0c3830ec30e0c3bbb02c3820b02ec320cb820cb082e0c3830ec20bb0c832eee8203b0c203b820b03830eee03830ec20b0c38302ee082c30e03bbb0c20b83082ec203b0c3830ee03830ec302e0c20bbb820b080ee082c0e03bb0c3830ec20b082e082c20bb830e0c23b082c20b820b082eeec30c3a082c20bb0c3830ec30e0c3ba082c20b820b082ec20b0c3a082c20bbb0c3830ec20b830e0c3b0c832ec320cba082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b0a082c3b0ca082c3820b0ec20bbb820b0380ee082c0e03bb0c3830ec20b082e08c20bb830e0c3b0c23830eee082c20b830ec30e0b0c382e08c23bb082c20b820b082ec20b082e082c20bb823082e0c3b082c20b830eec20b0e0c3b082e0c3830ec20bb830e0c3b0c3830ee08c23b0c3832c20b820b086eeeeee⟩

def LowPriceR3B115I71S8P118 : Quote := Quote.make 3 (Fr.frac 71 44) (Fr.frac 72 43) LowPriceR3B115I71S8P118Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 783 leaves
def LowPriceR3B115I71S9P118Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 473 2000, Fr.frac 383805 4194304, Fr.nat 0,
    0x2f0c03b080c0bb03803b0832eee802e002e80280eef0203b80b0c0b80b080eeec20c3b0c380b080eee02830ec0e0c3b0c38302ee83082e02c20bb082c20b080ee80e0c3b0c30e83082eeef02c0b80e0c3b0c3830eec0b0e0832c3b8302e082c20bb02c0b820b082ee0830ec0e0c3b830e0c3b0c3830eec20c3b082e0c3830ec20cbbb0c3830ec0b820b0e082c3b082eee80e00bb082c30e0c20bb8203b0c20b83082eee0c20b8308ec0e03b0c20b83082ee038c30e0bbb082c0e03b820b0c3830eec30e0c3b02c20b820b082ee0c0b83082ec20b082e082c20bbb820b0c3830ee0380ec30e0c3bb0c20b8308ec20b082e082c20bb830e0c3b082c20b83082eeec20b0c3a082c20bb0c3830ec320cba082c20b820b082ec20b0ca082c3bb082c3820b0ec20ba082c20b820b082ec20b0e082c3b820b082e082c23b0c3830eec320b0a082c3bb80e0b0c3830ee082c20bb0c3830ec30e0c3b830e0b0c382ee08c2382c2308e0c3bb0c3830ec30e0cb830e0b082ec20b0e082c3b820b082e0c3b082c38309eeeeee⟩

def LowPriceR3B115I71S9P118 : Quote := Quote.make 3 (Fr.frac 71 44) (Fr.frac 72 43) LowPriceR3B115I71S9P118Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 553 leaves
def LowPriceR3B115I73S7P130Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 253 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0xb00b08302eee820802ef0802ec302e080bc30e0c20bbb03830ec30e082c20bb80b080ee03830ec30e0c0bbb0c3830ec320cb8302e082c20bb0c80b2eee8303802ee082c3082e0c20bbb082c303a0c20bb80e03b082c20b820b0380eeec30e0c20bb02c20b820b080eee0c3830ec20f0c3830ee830e0c3b082c20b820b082eef082c20b830e0c3b0c832ec20b0e082c3b830e0c3b0c830ee0c3820bc30e0c3bb082c3820b0eee8302e0c20bb082c30e0c3b820b0c3830eee0c20b830ec20b0c380ee08c23bb0c20b83082ec20b082e082c20bb8308e0c3b082c20b823082eec20b082e082c20bb083c3a082c20b820b082ec320cbb830e0c3b0c3830ee0382c30e0bb08c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR3B115I73S7P130 : Quote := Quote.make 3 (Fr.frac 73 42) (Fr.frac 74 41) LowPriceR3B115I73S7P130Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 503 leaves
def LowPriceR3B115I73S8P130Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 419 1250, Fr.frac 8280361 134217728, Fr.nat 0,
    0x300b0803b0380b082eee80e028082ef0283080eec3080ee03820bc302e082c0e0c3bbb0383082ec0b0e082c0bb8203b0c3830ee0c3830ec302e082c20bbb0c3830ec20b80b0e082c0bb0c832eee80b00b83082ee080ec0b0380ee08c0e0bbb0380ec0b0c3a082c203bb83082e0c20bb082c0e0c3b820b0c3830eeec0b082e083c20bb082c20b8203b0832ee0c3830ec30e0f0c832e830e0c3b0c20b830eef082c20b820b082ec320cb820b082e083c20bb0c832ee83082e0c20bb082c30e0c3b820b0c380eee0c2380ec20b082e0c3bb0c3830ec30e0c3b830e0c3b0c3830eec320cb0ca0c832c20bb820b0c382e08c23b082c20b820b086eeeeee⟩

def LowPriceR3B115I73S8P130 : Quote := Quote.make 3 (Fr.frac 73 42) (Fr.frac 74 41) LowPriceR3B115I73S8P130Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 587 leaves
def LowPriceR3B115I75S6P129Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 2417 5000, Fr.frac 7527597 268435456, Fr.nat 0,
    0x30308302eee800bb0802ec0e02c0e0c3bb080ec30e02c20bb83082e080ec30e0c3bb03830ec320c3b830e02c20bb082c3820b0eeee8080ee02c02e0c20bbb02c3080ee8203b0c20b83082eec30e0c3b0c20b820b082ee0c20b830a0c3bc203b0c3830ee03830ec30e0c3bbb082c203b80e0c3b0c3830eec20cb082e0c830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082eee80e03b082c203b820b0380eee0c3830ec20b0380ee082c0e0bbb0c0b83082ec20b0c3a082c20bb83082e0c20bb082c20b820b082eec30e0c3b0c3830ee082c30e820b082ef0c3830ec20b830e0c3b082ee83082e0c20bb082c20b820b082ee0c2380ec23082e0c3bb082c20b820b082ec20b0a082c20bb820b082e0c3b082c20b823086eeeeeee⟩

def LowPriceR3B115I75S6P129 : Quote := Quote.make 3 (Fr.frac 15 8) (Fr.frac 76 39) LowPriceR3B115I75S6P129Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 56 leaves
def LowPriceR3B148I83S9P300Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 2909 5000, Fr.frac 383805 4194304, Fr.nat 0,
    0xee802f02c0f0830ee80e080ef082c20c3b8203b0c383086eeeee⟩

def LowPriceR3B148I83S9P300 : Quote := Quote.make 3 (Fr.frac 83 65) (Fr.frac 21 16) LowPriceR3B148I83S9P300Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 988 leaves
def LowPriceR3B148I93S8P115Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 359 1250, Fr.frac 8280361 134217728, Fr.nat 0,
    0xf003b0803b03803b0830eeee80e00e8080eef00e8303802eec0b038302ee0c380e0c0bbc20b03830ee0c3820bc302e082c20bbbb0c0b8203b03830eec20b02e0c3830ec20cbb830e0c0bb02c20b820b0830eee082c20c3b80e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb082c0b820cb082ec320cb830e0c3b082e0c3830ec320cbb0c832eee8203b0c203b820b03830eee03830ec20b0c20b83082ee082c308e03bbb0c20b80b082ec0e03b0c30e83082ee0c3830ec20b082e082c20bbb820b0380ee082c0e0c3bb0c20b83082ec20b082e082c20bb83082e0c20bb082c20b820b082eeec30e0c3b0c3830ee082c3082e820b0c3830eef0c0b820b082ec0b0e082c20bb820b082e083c20bb082c20b820b082eee080ec30e0c3b80e03b0c3830eec30e0c3b083c20ba0c3830ec30e0c3bb80e03b0c3830ee082c30e0bb0c3830ec320cb830e0cb082eef0c3830ec320cb830e0c3b0c832ec0b2082cb830e0c3b0c832e082c32820b08ef0c832ee820b0c3830ee082c30e0c3bb0c20b83082ec20b082e082c20bb83082e0c3b082c20b82308eee082c0e0b830ec30e0b0c3830ee08c23bb082c20b820b082ec20b082e082c20bb820b082e08c20bb082c20b820b08eec20b0e082c3b082e08c3830ec20bb830e0c3b0c3830ee08c23b0c3832c20b820b086eeeeee⟩

def LowPriceR3B148I93S8P115 : Quote := Quote.make 3 (Fr.frac 93 55) (Fr.frac 47 27) LowPriceR3B148I93S8P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 809 leaves
def LowPriceR3B148I95S7P120Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 369 1000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xb080b080b080eeee820203bb028080eec300ee0820bc302e02c20c3bbb038302ec0b02e0830ec20cbb8203b0c3830ee0c38302ec0b082e082c20c3bbb0c380b082ec3202cb8203b0832e0c3830ec30e0c3bb082c3820b0eeee80b0383082ee080ec3080ee082c0e03bbb0380ec0b0c3a082c0a03bb8302e0c20bb082c30e0c3b80e03b0c0b83082eeec20b080ee080ec30e0c3bb03830ec30e0c3b830e0c3b0c3830eee082c30e820b082ec30e0c3b0c383082ee820b082e082c20bb082c20b082e820b0c2830eeef0c3830ec30e0c3b830e02c0bb0c3830eec320cb0e0c832c3b820b082e082c20bb0c3830ee082c20b820b082ec30e0c3bb0c832c38320cb0eee83082e0c20bb0380ec3082e0c20bb80e03b0c20b83082eee082c20b8308ec0e03b0c20b830ee08c0e0bbb082c20b820b082ec0e0b0c3830ee082c30e0bb820b082e082c20bb082c20b820b082eec30a0c3b0c3a0c82c20bb0c832c3a082c20b820b082ec20b20cbb820b082e08c23b082c20b82308ee0c382c30e0bb082c20b820b082ec320c3b830e03b0c38309eeeeeee⟩

def LowPriceR3B148I95S7P120 : Quote := Quote.make 3 (Fr.frac 95 53) (Fr.frac 24 13) LowPriceR3B148I95S7P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 991 leaves
def LowPriceR3B205I128S8P115Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 2793 10000, Fr.frac 8280361 134217728, Fr.nat 0,
    0xf003b0803b03803b0830eeee802e00e8080eef00e830383082eec0b038302ee0c380e0c0bbc20b03830ee0c3820bc302e083c20bbbb0c0b8203b03830eec20b02e0c3830ec20bb830e0c0bb0c20b820b080eee082c203b80e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb082c0b820b082ec320cb830e0c3b082e0c3830ec320cbb0c832eee8203b0c203b820b038302eee038308ec20b0c20b83082ee0382c308e03bbb0c20b80b080eec0e03b0c0b83082ee0c38302ec20b082e082c20bbb820b0380ee082c30e0c3bb0c20b83082ec20b082e082c20bb83082e082c20bb082c20b820b082eeec30e082f0c3830ee082c0a03b820b0c3830eef0c0b820b082ec0b0e082c0bb820b082e0c2830ef082c20b820b082eee080ec30e0c3b80e03b0c3830eec30e0c3b0c2830ee0c3830ec30e0cbb80e03b0c3830ee082c30e0bb0c3830ec320cb830e0cb082eef0c3830ec320cb830e0c3b0c832ec320cb830e082f0c832e082c20b820b0ef0c832ee820b0c3830ee082c30e0c3bb0c20b83082ec20b082e082c20bb83082e0c3b082c20b82308eee082c0e0b8308ec30e03b0c3830ee08c23bb082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b08eec20b0e082c3b082e08c3830ec20bb830e0c3b0c3830ee08c23b0c3832c20b820b086eeeeee⟩

def LowPriceR3B205I128S8P115 : Quote := Quote.make 3 (Fr.frac 128 77) (Fr.frac 129 76) LowPriceR3B205I128S8P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 523 leaves
def LowPriceR3B205I130S8P130Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 637 2000, Fr.frac 8280361 134217728, Fr.nat 0,
    0x300b0803b0380b082eee80e028082ef0283080eec0b080ee03820bc302e082c0e0c3bbb038302ec30e082c0bb8203b0c3830ee0c3830ec302e082c20bbb0c3830ec20b80b0e082c3b0c832eee820b0c20b83082ee0380ec20b0380ee08c0e0bbb03830ec20b0c3a082c203bb83082e0c20bb082c30e0c3b820b0c3830eeec0b082e083c20bb082c20b820c3b0832ee0c3830ec30e082f0c3830ee830e0c3b082c20b8308eef082c20b820b082ec320cb820b082e083c20bb0c832ee83082e0c20bb082c30e0c3b820b0c3830eee0c20b830ec20b082e0c3bb0c3830ec30e0c3b830e0c3b0c3830eec30e0cb0ca0c832c20bb80e0b0c382e08c23b0c82c20b820b086eeeeee⟩

def LowPriceR3B205I130S8P130 : Quote := Quote.make 3 (Fr.frac 26 15) (Fr.frac 131 74) LowPriceR3B205I130S8P130Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 333 leaves
def LowPriceR3B205I133S7P150Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 4551 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x30308302eee800bb0802ec0e02c0e0c3bb080ec0e0c0bb8302e02c203bb082c20b830e0c3b0c832eee83080ee02c02e0c20bbb02c3082e820b0c0b83082eec0e0c3b0c3830ee0c3820bc30e03c20bbb0c38302ec320cb820b082e082c20bb0c832ee80e03b0c20b80b082ee0380ec20b082e0c23bb082c30e0c3b820b0c3830eec20f082e0c3830ef0c3830ee820b0c3830ee08c20bb0c3830ec320cb80e0b0c3831eeeeeee⟩

def LowPriceR3B205I133S7P150 : Quote := Quote.make 3 (Fr.frac 133 72) (Fr.frac 134 71) LowPriceR3B205I133S7P150Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 647 leaves
def LowPriceR3B205I135S5P130Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 5281 10000, Fr.frac 5075105 268435456, Fr.nat 0,
    0x308302eee803b00ec0e0c203bb080ec0e0c20bb8302e02c203bb080ec0e0c3b830e0c0bb0c0b820b082eeee8082e0c0e020bbb0c302e820b0283082eec203b0c383082ee0c38302ec20b082e082c0e0c3bbb02c20b820b03830eec203b082e0c3830ec320cbb80e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e02c20bb0c832eee8203b0c20b820b080eee0380ec20b0380ee082c0e03bbb03830ec0e082f0c3830ee8302e0c20bb082c203b820b0380eeec30e02c20bb02c20b820b082ee083c20b830e0c3bc20b082e083c20bbb082c20b820b082ec320cb820b082e082c20bb0c820b0eee83082e0c20bb082c30e0c3b820b0380eee0c20b830ec20b0380ee08c23bb0c3830ec30e0c3b830e0c3b0c3830eec20f082e0c3830ef082c3820f0ee830e0c3b0c3830ee08c20bb0c3830ec320cb830e0b0c3831eeeeeeee⟩

def LowPriceR3B205I135S5P130 : Quote := Quote.make 3 (Fr.frac 27 14) (Fr.frac 136 69) LowPriceR3B205I135S5P130Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
