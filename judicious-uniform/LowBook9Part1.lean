module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 463 leaves
def LowPriceR8B301I190S12P107Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10159 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c20c0bbbc2080b0ec0bba82082f030802ee830c3080ee820b0c20b83082eeec302e080ec0e0c20bbb080ec20c3b80b02e082c20bb02c0b820b082eee0c383082ec20b082e082c0e0c3bb83082e0280ef082c30e0c3b820b082eec203b0830ee0c3830ec30e0c3bb082c20b8320cb082ee0c3830ec30e0c3b820b082ec320b082e082c20bbbb082c283202c3b082ec32820b0e082c3b082e08c3832c20bb082ee820b082c3082e0c20bb8230382ee008e80ef0382c30a0c3b820b082ec20b082e082f08c3832e823082e0c3b08c23832ec320b0e08c3b082e82308e03b08c2836eeee⟩

def LowPriceR8B301I190S12P107 : Quote := Quote.make 8 (Fr.frac 190 111) (Fr.frac 191 110) LowPriceR8B301I190S12P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 311 leaves
def LowPriceR8B301I195S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 22819 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbc20302ec202cbba802c0802ee02c3080ee082c302e0c20bbbb02c30e820c3b0c2820b082eec3202c3b0e83082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb0c832c8320cb2ee802e0280ef082c20b0c20b83082ee820b08c30e83082eec20b082e082c20bb082c20b820b0ee08c23830ec30e0cbb0c82c820b2e8230c2380ee0c23b08c2830ec230e820b086eeeee⟩

def LowPriceR8B301I195S10P110 : Quote := Quote.make 8 (Fr.frac 195 106) (Fr.frac 28 15) LowPriceR8B301I195S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 338 leaves
def LowPriceR8B301I195S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 16043 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bbc2080b02ec20cbba8308080eec03b0c0b820b038302eee0c20b83080eec0e0c0bb02c20b820b082ee0c20b83082ec20b082e082c20bbbb082c30e830e082c20bb0c832ec20b2820b082e082c20bb082c3820b0ee082c20b820b082ec20b0e0cbb082c820b2ee80380ee00e80ef0c0e83082ec3082e0c3b082c20b8308ee808e03b082c30e82308eec20b08e0c3b0c82e0c82c20bb0c832e820b082e03b082c3282309eeeee⟩

def LowPriceR8B301I195S11P110 : Quote := Quote.make 8 (Fr.frac 195 106) (Fr.frac 28 15) LowPriceR8B301I195S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 112 leaves
def LowPriceR8B301I198S8P130Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 11097 2500, Fr.frac 8280361 134217728, Fr.nat 0,
    0xbba800b0c0b02e8203b082c2820b082eee83080ec082e0c20bb082c20b820b082ee80e023b0280ec20b082e80e03b08c28309eeeeee⟩

def LowPriceR8B301I198S8P130 : Quote := Quote.make 8 (Fr.frac 198 103) (Fr.frac 199 102) LowPriceR8B301I198S8P130Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 110 leaves
def LowPriceR8B301I198S9P130Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 451 125, Fr.frac 383805 4194304, Fr.nat 0,
    0xc0bba8003b02c0b0e802e0c20bb082c2820b0eee80f02802ec3082e0c20bb082c3820b0ee8082e03b0280ec20b0e820b0c286eeeee⟩

def LowPriceR8B301I198S9P130 : Quote := Quote.make 8 (Fr.frac 198 103) (Fr.frac 199 102) LowPriceR8B301I198S9P130Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 429 leaves
def LowPriceR8B301I199S6P109Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 3047 625, Fr.frac 7527597 268435456, Fr.nat 0,
    0xbbba8030c03b0c380b082ee80e00bb02802ec30e0c0bb0c832e83082e0c0e03bb0c28302ec20b280b082e082c20bb0c832eeee8080ec30380ee02c0e0c20bbb082c0e0c3b820b0c20b83082eec20b082e082c20bb0c832e082c20b820b082ec320cbb8203b0c20b83082ee0380ec3082e0c3bb082c20b820b082ec320cb820b0e082c3b0c82eee8082e0203bb02c3082e820b0280eec0e03b0c3830ee0380ec30e0c3bb0c3830ec20b830e0c3b082ee820b0380ee08c0e0bb082c30e823082ec30e0c3b082e8308e0c3b082c32823086eeeeeee⟩

def LowPriceR8B301I199S6P109 : Quote := Quote.make 8 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR8B301I199S6P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1295 leaves
def LowPriceR8B301I200S2P103Tree : PriceTree :=
  ⟨Fr.frac 33569 1000000000, Fr.frac 56551 10000, Fr.frac 1555281 268435456, Fr.nat 0,
    0x3bba80030383080eee80b02c203b0c20b8203b0c38302eee80e03b080ec0e0c3b082c20b8203b082ee80e020bb0280ec30e0c3b0c832e80e0c3b082c32820b082eeeeee802c02e0c203bb020b83080eec3082e0c203bb0c20b83082ec20b082e0380ec20bb83082e0c20bb03830ec20b830e0c3b082eee0c0e03b820b0380eec3082e0c20bb0c3830ec20b830e0c3b082ee0c20b820b082ec30e0c3b082e0c3830ec20bbbb80b0380ee082c30e0c0bbb082c0e0c3b820b0c3830eec20b082e082c20bb0c3830ec20b830e0c3b082ee082c20b820b082ec30e0c3b082e0c3830ec20bbb820b0c3830ee080ec30e0c3bb082c20b820b082ec30e0c3b082e0c832c20bb820b082e082c20bb082c20b820b082eeeee802e0203bb030e830280eec203b0c20b83082ee03830ec0b082e082c0e03bbb0380ec30e0c3b80e0c3b0c0b83082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb830e0c3b0c20b83082ee0c3830ec3082e082c20bbb082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eeee820b00b83082ee082c3082e02c20bbb080ec20b0c3830ee80e03b082c30e820b082eec30e0c0bb082c20b820b082ee0c20b820b082ec20b082e082c0e0c3bbb082c20b820b082ec20b082e0832c20bb820c3b0c3830ee0c3830ec30e0c3bb0c832c20b8320c3b082eee830e0c20bb082c20b820b0380eee0c20b8308ec20b0380ee082c0e0bbb0c2830ec0e03b0c3830ee830e0c3b082c30e820b082eec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee830e0c3b082c20b820b082ee0c380ec23082e0c3bb082c30e820b082ec30e0c3b0832e820b082e0c23b082c32823086eeeeeeeee⟩

def LowPriceR8B301I200S2P103 : Quote := Quote.make 8 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR8B301I200S2P103Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 927 leaves
def LowPriceR8B301I200S4P104Tree : PriceTree :=
  ⟨Fr.frac 6499 40000000, Fr.frac 26841 5000, Fr.frac 1710815 134217728, Fr.nat 0,
    0x3bba8000b0380b0830eee8203b080ec0e0c0bb082c20b80e0c3b0c832ee802e0c20bb00e83082ec302e082c20bb0c820b2e83080ee0c0e03bb0c283082ec20b2820b082e082c20bb0c832eeeee802c082e0c0e03bb0c0e03b820b038302eec20b03830ee082c30e0c20bbb082c20b820b082ec320cb820b082e082c20bb0c832ee082c3082e0c20bb8203b0c20b83082eec20b082e082c20bb0c832e082c20b820b082ec320cbbb820b0c20b83082ee0380ec3082e0c20bbb0380ec3082e0c20bb80e03b0c20b83082eec20b082e082c20bb0c832e082c20b820b082ec320cbb80e03b0c20b830ee03830ec30e0c3bb082c20b820b08ec320cb820b0e082c3b0c82eeee802e0203bb0c3082e80b028082eec0e0c3b082c20b820b082ee0c38302ec20b080ee082c0e03bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082eee820b0c20b83082ee082c3082e0c20bbb0280ec20b0c3830ee80e03b0c30e823082eec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee80e03b0c20b83082ee0382c30e03bb082c30e820b082ec30e0c3b082e823082e0c3b082c32823086eeeeeeee⟩

def LowPriceR8B301I200S4P104 : Quote := Quote.make 8 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR8B301I200S4P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 509 leaves
def LowPriceR8B385I244S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 959 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x30003bbc2080b02ec20cbba80f02802802eec200bb02c203b820c0bb0c0b820b082eee02c0e03b82082f0c20b83082eec0b082e082c203bb080ec30e0c3b830e0c3b0c3820b082eee082c30e0c3b820b0c3830eec30e0c3b082c20b820b08ee0c3830ec30e0c3bbbb0830ec0f0e820b082e082c20bb02c820b0eec20cb2830e0c3b0832e0c380b0ec320cbb082c3820b0ee08c3830ec320cb830e0c3b082ec20b0e082c3bb082c820b2ee8020b8082ee00e80ef082c0a03b820b082ec20b0382e0c2830ef0c382c30e0b820b082ee83082e0c23b082c20b820b082eec20b082e08c3b0c832e0c3823c20bb0c832e820b0c382e0c3b0c82c3282309eeeee⟩

def LowPriceR8B385I244S11P106 : Quote := Quote.make 8 (Fr.frac 244 141) (Fr.frac 7 4) LowPriceR8B385I244S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 389 leaves
def LowPriceR8B385I254S7P109Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 10827 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8003b02c20c0bb0c820b0ee802e0c0e03bb0c30e80b080eec30e02c3b082e820b0c3830ee0380ec3082e0c20bbb0c830ec280b0e082c3b082eeee83028082ec0b00b83082ee080ec3082e0c20bbb0380ec0b082e082c20bb830e0c3b082c20b820b082eec20b0e08c3b0e0c832c3b830e0c3b0c3830ee0c3830ec30e0c3bb0c832c38320cb0eee8082e00e03bb082c3082e820b0280eec30e03b0c3832e082c20bb082c3820b0ee820b0382e0c23b0c2830ec20b0e80e0b0c2836eeeeee⟩

def LowPriceR8B385I254S7P109 : Quote := Quote.make 8 (Fr.frac 254 131) (Fr.frac 51 26) LowPriceR8B385I254S7P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 541 leaves
def LowPriceR8B385I255S5P107Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 12899 2500, Fr.frac 5075105 268435456, Fr.nat 0,
    0x3bba80300b0380b0832ee8203b080ec0e0c20bb02c3820b0ee802e0c20bb0283082ec320c3b02e83082e0c20bb082c2820b0eeeee8080ec080ee0c0e0c0bbb0c0e03b820b03830eec20b082e082c203bb082c3820b0ee082c0e03b820b0380eec20b0e082c3bb820b0c38302ee0380ec3082e0c20bbb082c0e0b820b082ec20b0e082c3b820b082e082c20bb082c3820b0eeee8082e0203bb0c3082e820b02802eec0e0c3b0c20b83082ee0c3830ec3082e0c20bbb082c20b820b082ec20b2082cb820b082e082c20bb082c820b0eee820b0c20b83082ee082c3082e0c3bb082c3082e820b0282ec20b082e082c20bb082c38230ee820b082e08c23b0c2830ec20b0e80e0b0c2831eeeeeeee⟩

def LowPriceR8B385I255S5P107 : Quote := Quote.make 8 (Fr.frac 51 26) (Fr.frac 256 129) LowPriceR8B385I255S5P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1179 leaves
def LowPriceR8B385I256S1P104Tree : PriceTree :=
  ⟨Fr.frac 7629 500000000, Fr.frac 57873 10000, Fr.frac 262137 67108864, Fr.nat 0,
    0xbba800308300eee80b0c03b0c0b830380eee8203b082c203b0c0b83082ee80e03b082c0b082e820b0c3283082eeeeee802c0e0c203bb0383082ec0e00bb0380ec3082e0c20bb80e03b082c20b820b082eee0c20b83082ec0e0c3b082c20b820b082ee0c3830ec20b082e082c20bbbb83080ee02c0e03bb0c20b83080eec30e0c3b082c20b820b082ee0c3830ec20b082e082c20bbb820b0380ee082c0e03bb0c20b83082ec20b082e082c20bb83082e0c20bb082c20b820b082eeeee80e0203bb00e83080eec20b0c38302ee03830ec3082e02c20bbb082c30e0c3b820b0c3830eec3082e0c20bb082c20b820b082ee0c20b820b082ec20b082e082c20bbb80e03b0c3830ee0c3830ec302e0c20bbb082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eeee820b0383082ee082c3082e0c20bbb082c20b0380ee80e03b0c30e820b082eec30e0c3b0c20b820b082ee0c0b83082ec20b082e082c0e0c3bbb082c203b8203b0c3830eec0e0c3b082e0c3830ec320cbb80e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e0c3b0c832eee80e0c3b082c20b820b0380eee0c20b83082ec20b0380ee082c0e03bbb0c2830ec0e03b0c3830ee830e0c20bb082c30e820b082eec30e0c3b0c3830ee0c38302ec30e082c20bbb0c3830ec320cb830e082c20bb0c3830eee83082e0c20bb082c20b820b082ee0c20b8308ec20b082e08c23bb02830ec20b082e830e03b0c2830eec20b082e082c20bb082c3820b0ee80e03b0c3830ee082c30e0bb0c2830ec20b02e830e03b0c28309eeeeeeeeee⟩

def LowPriceR8B385I256S1P104 : Quote := Quote.make 8 (Fr.frac 256 129) (Fr.frac 257 128) LowPriceR8B385I256S1P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 993 leaves
def LowPriceR8B385I256S3P104Tree : PriceTree :=
  ⟨Fr.frac 18463 250000000, Fr.frac 55483 10000, Fr.frac 1153429 134217728, Fr.nat 0,
    0x3bba80030383080eee803b02c203b0c20b8203b0c830eee80e00bb0280ec30e0c0bb02c3820b0ee802e0c20bb0280ec20b0e830e0c20bb082c2820b0eeeeee802c02e0c0e03bb0c20b830380eec3082e0c203bb0c20b83082ec20b0e082c3b83082e0c20bb082c3820b0eee082c0e03b820b0380eec3082e0c20bb082c3820b0ee082c20b820b082ec20b0e082c3bbb80b03830ee082c302e0c20bbb082c30e0c3b820b0c3830eec20b082e082c20bb082c3820b0ee082c20b820b082ec20b0e082c3bb820b0c3830ee0380ec30e0c3bb082c20b820b082ec20b2082cb820b082e08c20bb082c820b2eeee802e0203bb0c302e830280eec0e03b0c20b83082ee0c3830ec20b082e082c0e03bbb0380ec30e0c3b80e0c3b0c3830eec3082e0c20bb082c8232e0c20b83082ec320cbb830e0c3b0c3830ee0c3830ec30e0c3bb0c20b83082ec320cb83082e082c20bb0c832eee820b0c20b83082ee082c3082e0c20bbb080ec20b0c3830ee80e03b082c30e820b082eec30e0c3b0c383082ee0c383082ec20b082e082c20bbb082c20b820b082ec320cb820b082e082c20bb0c380b0eee830e0c3b082c20b820b082ee0c380ec20b082e0c23bb0280ec20b082e80e0b0c2830eec20b082e082c20bb082c3820b0ee820b0c3830ee08c20bb0c2830ec20b0e830e0b0c2831eeeeeeeee⟩

def LowPriceR8B385I256S3P104 : Quote := Quote.make 8 (Fr.frac 256 129) (Fr.frac 257 128) LowPriceR8B385I256S3P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 898 leaves
def LowPriceR8B46I30S6P103Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 12799 2500, Fr.frac 7527597 268435456, Fr.nat 0,
    0xbbba8030c00bb0c0b820c0bb0832ee80e0203bb00e8303802eec20b0830ee0c38302ec30e02c0bbb082c8320cb2e80b0c20b83080eee080ec0b0380ee082c30e0c20bbbb03830ec20a02c3b83082e0c20bb082c0b820b082eec320832f0e820b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb0c832c8320cb2eeee80802ec30383082ee082c3082e0c203bbb0380ec20b0c20b83082ee0380ec3082e0c20bbb830e0c20bb0380ec3082e0c20bb80e03b0c20b83082eeec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb0c832c8320b2e082c20b820b082ec20b08e082c3b820b082e082c20bb082c3820b0eec20b2082cbb83082e0c20bb0380ec3082e0c3b80e03b0c3830eee0c20b83082ec0e0b0c3830ee082c30e03bbb082c20b820b08ec30e0c3b830e0c3b0c832ec20b2082cb830e0c3b0c82e0c3832c20bb0c832eee8082e00e03bb082c20b0380ee820b0c0e83082eec308e0c3b082c20b820b082ee0c3820bc20b082e0c23bb082c20b820b082ec320cb820b0e08c3b0c82ee820b0c23830ee082c30e0bb082c30e820b082ec30e082f082e823082e0c3b082c32823086eeeeeee⟩

def LowPriceR8B46I30S6P103 : Quote := Quote.make 8 (Fr.frac 15 8) (Fr.frac 31 15) LowPriceR8B46I30S6P103Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 50 leaves
def LowPriceR8B79I48S11P160Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 24079 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc0ba80203b0c820b0ee820f080ec20b0e820b0c2836eeee⟩

def LowPriceR8B79I48S11P160 : Quote := Quote.make 8 (Fr.frac 48 31) (Fr.frac 49 30) LowPriceR8B79I48S11P160Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 50 leaves
def LowPriceR8B79I48S12P160Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 641 400, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbc0ba8300ec0e0c3b0c832e80e08f082c32820b086eeee⟩

def LowPriceR8B79I48S12P160 : Quote := Quote.make 8 (Fr.frac 48 31) (Fr.frac 49 30) LowPriceR8B79I48S12P160Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 865 leaves
def LowPriceR8B79I49S11P103Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3899 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3020c200bbbc2080b02ec20cbba80f00e8028082eec0e0c20bb02c20c0bb80e02c20bb082c20b820c3b0c380b082eeee02c0e0c20bb80e082f02c203b820b0380eeec20b038302ee03830ec3082e082c20bbb0c20b820b082ec20b082e082c20bb820b080ee080ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeee0c383082ec20b082e082c20bb83082e0c23b082c20b820b082eec0e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0382c30e03b820b082ec30e0b0c82e082c20bbbbb0380b02ec0f0e820b082e0c3820b082ec320c3bb082c3820b0eec20cb2820b082e082c20bb082c3820b02ee0c830ec20b830e0c3b082ec20b082e082c20bbb0c832c20b8320cb082ee0c3830ec20b8320b082ec20b0e082c3b820b082e082c23b08c3832ec320b0e082c3bb082c820b2ee8020b8082ee008e80ef082c303a0c20bb820b0c2380eec30e0c3b08c20b830ee082c30e823082ef082c20b82308ec20b082e0c3b830e0b0c382ee820b082e0c20bb0c382c30a0b820b082eec230e0c3b0c82e082c23b08c3832e0c3820bc20bb08c832e80e0b0c382e0c23b0c82c3282309eeeee⟩

def LowPriceR8B79I49S11P103 : Quote := Quote.make 8 (Fr.frac 49 30) (Fr.frac 50 29) LowPriceR8B79I49S11P103Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
