module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 475 leaves
def LowPriceR4B115I68S10P115Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2413 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x30c00bb080c03bb0c820c3b082eee802e020b80382ef0c203b820b0c20b80b0380eeec0e0c0bb0c0b820c3b03830eee0c0e83082ec30e0c20bb0c0b820b082ee80b082e082c203bb0c2830ec20b082e830e0c3b0c2830eeef082c0b830e0c3b0832ec3202cb80b0e082c0bb0c3830ee082c20b820b08ec30e0c3bb082c820b2ee80e03b082c30e0c3b820b0c3830eee082c20b0c382e8230282ef082c0e03b820b082ec30e0c3b0c3830ee0c3830ec30e0cbb820b082e08c20bb0382c20b820b082eec320cb0ca082c20bb08ca082c23820b0ec20bb830e0c3b08c23830ee08c23b0c3830ec20b820b086eeeee⟩

def LowPriceR4B115I68S10P115 : Quote := Quote.make 4 (Fr.frac 68 47) (Fr.frac 3 2) LowPriceR4B115I68S10P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 340 leaves
def LowPriceR4B115I74S8P125Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 4477 5000, Fr.frac 8280361 134217728, Fr.nat 0,
    0x300b0283082eee802f0802ec302e00ec30e0c20bbb038302ec0b0e082c20bb820b03830ee03830ec302e0c20bbb0c3830ec20b80b0e082c3b082eee8080ee0c0e023bb082c20f03830ee8203b0c20b83082eec30e0c3b082c20b820b082ee0c20b820bc20b082e083c20bbb082c3820b0ec320cb820b0e08c3b0c82ee80e03b0c20b83082ee0382c308e03bb082c0e0b820b082ec30e082f082e823082e0c3b082c20b823086eeeeee⟩

def LowPriceR4B115I74S8P125 : Quote := Quote.make 4 (Fr.frac 74 41) (Fr.frac 15 8) LowPriceR4B115I74S8P125Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 321 leaves
def LowPriceR4B115I74S9P125Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 7169 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0xb0803b0280b0832eee8080ef028080eec3080ee03830ec3082e082c0e0c3bbb0c0b820b082ec0b2082c3b80e0c3b0c3830ee0c38302ec30e082c3bb0c832c38320cb0eee8300b8082ee082c3082e0c23bb0380ec0e082f0c3830ee80e03b082c20b820b082eec3082e0c23b082c3830ee0c3820bc30e0c3bb0c832c38320cb0ee80e03b0c20b830ee08c0e0bb082c20b82308ec20f0e830e0b0c3831eeeeee⟩

def LowPriceR4B115I74S9P125 : Quote := Quote.make 4 (Fr.frac 74 41) (Fr.frac 15 8) LowPriceR4B115I74S9P125Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 222 leaves
def LowPriceR4B115I75S7P140Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 12113 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eee8302c0e0c203bb02c0e0c0bb830e0c20bb082c20b80e0c3b0832eee802e0203bb00e830280eec20b03830ee03820bc30e0c3bb0c3830ec320cb830e0c3b0c832ee820b0380ee082c30e03bb082c30e820b082ec30e082f0c832e820b082e0c23b082c30e820b086eeeeee⟩

def LowPriceR4B115I75S7P140 : Quote := Quote.make 4 (Fr.frac 15 8) (Fr.frac 76 39) LowPriceR4B115I75S7P140Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 489 leaves
def LowPriceR4B148I89S10P115Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2383 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bb0280c03bb0c2820c3b082eee802e00e80382ef0c302e820b0c20b80b0380eeec0e0c0bb0c0b820c3b03830eee083c0e0c3b80b082e082c0e03bbc30e02c20bb02c0b820b082ee083c20b830e0c3bc20b082e083c20bbbb082c20b830e0c3b0832ec3202cb80b0e082c20bb0c3830ee082c20b820b082ec30e0c3bb082c820b2ee80e03b082c30e0c3b820b0c3830eee0c3823c20b0c382e0c23bb082c0e03b820b0382ec30e0c3b0c3830ee0c3830ec30e0c3bb820b082e082c20bb0c382c320b820b082eec20f0e0c82f0c3832e082c20b820b0ef082c832e8308e0c3b08c23830ee08c23b0c3830ec20b820b086eeeee⟩

def LowPriceR4B148I89S10P115 : Quote := Quote.make 4 (Fr.frac 89 59) (Fr.frac 45 29) LowPriceR4B148I89S10P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 369 leaves
def LowPriceR4B148I91S10P120Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4993 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3003b080c0bb0820c3b082eee802e00e8082ef0302e80b00b83082eec20c3b0c0b80b0830eee0c203b83082e0c20bbc0e0c3b0c3830ee0c3820bc302e082c20bbbb02c0b820c3b082ec320cb830e0c3b0c832e0c3830ec320cbb082c820b2ee8203b082c0e03b820b0380eee03823c20b0382e0c3bb0c20b83082ec20b0c82e082c20bb83082e0c23b082c20b820b082eec30e082f0c832e082c23820b0ef08c832e830e03b0c23830ee08c23b0c3832c20b820b086eeeee⟩

def LowPriceR4B148I91S10P120 : Quote := Quote.make 4 (Fr.frac 91 57) (Fr.frac 23 14) LowPriceR4B148I91S10P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 395 leaves
def LowPriceR4B148I91S9P120Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 3257 5000, Fr.frac 383805 4194304, Fr.nat 0,
    0xb0803b02803b0832eee8202802ef00e8303802eec0b038302ee0c380e03bc0b0830ee03820bc30e0c3bbb0c0b8203b0830eec0b2082c3b830e0c3b0c3830ee02c20b820b082ec20b0e082c20bbb0c832c38320cb0eee80b0c20b83082ee0823c3082e0c23bb0c3830ec20b0280ee082c0e03bb830e0c3b082c20b820b082eec20b082e0c2830ef082c23820b0ee0c3830ec20b820b082ef0c832c3832082f0ee830e0c3b082c20b8308ee0382c30e0bb082c20b820b082ec320cb830e03b0c3831eeeeee⟩

def LowPriceR4B148I91S9P120 : Quote := Quote.make 4 (Fr.frac 91 57) (Fr.frac 23 14) LowPriceR4B148I91S9P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 555 leaves
def LowPriceR4B205I130S9P115Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 3139 5000, Fr.frac 383805 4194304, Fr.nat 0,
    0xb0803b028203b0832eee8202802ef00e8303802eec0b038302ee0c380a0c0bbc203b0c38302ee0c3830ec3082e082c203bbbb02c20b80e0c3b0c3830eec20b0e0c832c3b80b082e082c20bb082c20b820b082ee080ec0e0c3b830e0c3b0c3830eec320c3b082e0c3830ec20bbb0c3820b0ec3820b0e082c3b082eee80b0c20b83080eee0823c0b0380ee0c23bb0c20b83082ec203b082c0e0c3ba0380ec303a0c3bb83082e0c20bb0380ec30e0c3b820b0c3830eeec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b8320b082ee082c2830ec20b082e830e0c3b0c832ef082c3830ec238320cb0ee83082e0c23b082c0e0b823082ee0382c30e0bb0c382c20b820b082ec20b208c3b830e03b0c3831eeeeee⟩

def LowPriceR4B205I130S9P115 : Quote := Quote.make 4 (Fr.frac 26 15) (Fr.frac 131 74) LowPriceR4B205I130S9P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 651 leaves
def LowPriceR4B205I135S5P118Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 497 400, Fr.frac 5075105 268435456, Fr.nat 0,
    0x802eee8302c0e0c203bb080ec302e02c20c3bb8302e02c0e03bb03830ec30e02c20bb8302e02c20bb082c20b80e0c3b0832eeee802e0203bb030e830280eec203b0c383082ee0c38302ec20b080ee082c0e0c3bbb082c0e0c3b80e03b0c3830eec30e0c3b0c832e0c3830ec320cbb830e0c3b0c3830ee0c3830ec3082e082c20bbb0c20b820b082ec320cb820b082e082c20bb0c832eee820b0c20b83082ee080ec3082e08c20bbb0380ec0e082f0c3830ee830e0c0bb082c20b820b080eeec3082e02c20bb082c20b820b082ee082c20b830a0c3bc20b082e082c20bbb082c20b820b082ec320cb820b082e082c20bb0c832ee83082e0c20bb082c0e03b820b082ee0c23830ec20b082e08c23bb0c3830ec30a0c3b830e0c3b0c3830eec20b082e0c2830ef0c3830ee80e03b0c3830ee08c20bb0c3830ec20cb80e0b0c3831eeeeeeee⟩

def LowPriceR4B205I135S5P118 : Quote := Quote.make 4 (Fr.frac 27 14) (Fr.frac 136 69) LowPriceR4B205I135S5P118Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1240 leaves
def LowPriceR4B205I136S3P111Tree : PriceTree :=
  ⟨Fr.frac 18463 250000000, Fr.frac 537 400, Fr.frac 1153429 134217728, Fr.nat 0,
    0x2eee802c200bb02c302e02c203bb80e0c203bb080ec302e02c20bb8302e0c20bb080ec30e0c3b830e0c3b0c38302eeeee80e0203bb00e83080eec20b0c38302ee03830ec3082e082c0e0c3bbb082c0e0c3b8203b0c3830eec30e0c0bb02c20b820b082ee02c20b820b082ec20b082e080ec20bbb830e0c3b0c20b80b082ee0c38302ec20b082e082c0e03bbb082c203b80e03b0c3830eec30e0c3b0c832e0c3830ec320cbb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e0c3b0c832eeee80b00b83082ee082c3080ee082c0e03bbb080ec203b0c3830ee80e0c3b082c302e820b0280eeec3082e082c20bb080ec30e0c3b80e0c3b0c3830eee082c0e03b8203b0c3830eec30e0c3b0c3830ee0c3830ec302e0c20bbbb0c3830ec30e0c3b830e0c0bb0c380b082eec30e0c3b0c832e0c3820b082ec320cbb83082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb082c20b820b082ec320cb820b082e082c20bb0c832eee83082e0c20bb082c30e0c3b80e03b0c0b83082eee0c20b83082ec0e03b0c20b83082ee0382c308e0c3bbb082c30e820b082ec30e0c0bb082c20b820b082ee820b082e082c20bb0380ec20f082e80e0c3b0c3830eeec20b082e082c20bb082c20b820b082ee082c20b820f0380eec20b082e0c830ec20bbb082c20b820b082ec3202cb820b082e082c20bb082c3820b0eee820b082e082c20bb0c3830ec30e0c3b80e03b0c3830eee082c20b82308ec20b0c380ee08c23bb0c20b83082ec30e0f082e8308e0c3b0c3830eec20b082e083c20bb082c3820b0ee830e0c3b0c3830ee082c0e0bb0c3830ec20f0e830e0b0c3831eeeeeeeee⟩

def LowPriceR4B205I136S3P111 : Quote := Quote.make 4 (Fr.frac 136 69) (Fr.frac 137 68) LowPriceR4B205I136S3P111Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 560 leaves
def LowPriceR4B301I190S9P115Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 6163 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0x3b0803b02803b0832eee82028082ef00e8303802eec03b038302ee0c380a0c0bbc203b0c38302ee0c3830ec3082e082c203bbbb02c20b80e0c3b0c3830eec20b0e0c832c3b80b082e082c20bb082c20b820b082ee080ec20c3b830e0c3b0c3830eec20c3b082e0c3830ec20bbb0c380b0ec3820b0e082c3b02eee80b0c20b830380eee0823c20b0380ee0c23bb0c20b83082ec0a03b082c0e0c3ba0380ec303a0c23bb83082e02c20bb0380ec30e0c3b820b0c3830eeec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b8320b082ee082c2830ec20b082e830e0c3b0c832ef082c3830ec38320cb0ee823082e0c23b082c0e0b820b082ee0c382c30e0bb0c382c20b820b082ec20b208c3b830e03b0c3831eeeeee⟩

def LowPriceR4B301I190S9P115 : Quote := Quote.make 4 (Fr.frac 190 111) (Fr.frac 191 110) LowPriceR4B301I190S9P115Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 2151 leaves
def LowPriceR4B301I200S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 14557 10000, Fr.frac 1 128, Fr.frac 255078919 268435456,
    0x2eee80c203b02c0e0c203bb80e0c0bb02c0e0c0bb80e0c3b0c203b820b03830eeeee80e020bb00e8082ec3080ee080ec30e0c20bbb0c0b83082ec203b0c383082ee0c3830ec3082e082c203bbb820b03830ee080ec30e0c0bbb0c0b83082ec20b03830ee080ec30e0c3bb820b082e082c0e03bb03830ec30e0c3b830e0c3b0c20b83082eeeee8303802ee082c3082e02c203bbb082c0b080ee8203b0c30e83082eec30e0c3b0c20b820b082ee0c0b80b082ec20b03830ee080ec30e0c3bbb080ec30e0c3b80e0c3b0c3830eec30e0c0bb082c20b820b082ee0c20b820b082ec20b080ee082c30e0c3bbb830e0c3b0c0b83082ee0c38302ec20b082e082c20bbb082c20b820b080eec0e0c3b0c3830ee0c3830ec30e0c3bb820b0c3830ee03830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c20b80b082eeeee80e0c3b082c203b820b03830eee0c20b80b082ec203b0c383082ee03830ec3082e082c20bbbb0c283082ec30e0c3b0c38302ee83082e082c20bb082c0f082e8203b0c3830eeec0b082e082c20bb082c0e0c3b80e0c3b0c3830eee082c0e0c3b80e082f0c3830eec30e0c3b0c3830ee0c3830ec30e0c20bbbb0c3830ec30e0c3b830e0c3b0c383082eec302e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c0e0c3bbb830e0c20bb082c20b820b082ee082c20b820b082ec20b082e080ec0e0c3bbb082c20b820b03830eec0e0c3b0c3830ee0c3830ec30e0c3bb80e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c383082eeeee820b082e082c203bb03830ec302e0c20bb830e0c3b02c20b820b082eee082c30e0c3b80e03b0c38302eec3082e02c20bb082c20b820b080eee082c20b820b082ec20b03830ee0380ec30e0c3bbbb082c20b820b082ec30e02830ef082c20b820b082ee820b080ee082c0e0c3bb0c3830ec30a0c20bb830e0c3b02c20b820b082eeec20b080ee080ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b820b0c3a082c20bbc30e0c3b0c38302ee0c380f082ec20b082e082c20bbbb0c3830ec30e0c3b830e0c3b0c0b820b082eec302e02c20bb082c20b820b082ee082c20b820b082ec20b082e082c20c3bbb80b082e082c20bb082c20b820b082ee082c20b820b080eec20b0830ee03830ec30e0c3bbb082c20b8203b0c3830eec0e0c3b0c3830ee0c3830ec30e0c3bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c38302eeeee80e03b0c3830ee0c3830ec30e0c20bbb0c20b80b082ec20b082e082c20bb820b082e082c20bb082c20b820b080eeee0c3830ec0b082e082c20bb83082e02c20bb082c20b820b082eec20b082e082c20bb080ec30e0c3b80e0c3b0c3830eee082c0e0c3b8203b0c3830eec30e0c3b0c383082ee0c38302ec0b082e082c20bbbbb09c279c71e709c27a79c271c79e71c79c71e79e71c79c71e79c71e709c279e79e9eeeeeee⟩

def LowPriceR4B301I200S0P110 : Quote := Quote.make 4 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR4B301I200S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
