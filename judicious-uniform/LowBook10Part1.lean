module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 914 leaves
def LowPriceR9B301I200S2P104Tree : PriceTree :=
  ⟨Fr.frac 33569 1000000000, Fr.frac 1401 200, Fr.frac 1555281 268435456, Fr.nat 0,
    0xbba8000bc0800eee08203bc0b0c0b830830eee038203bc203b0c383082ee03830ec20b082e080ec20bbbbba80c0e020bb038082ec0e00bb0280ec0e0c3b0c832e80e03b082c32820b082eee0c20b83082ec0e03b082c20b820b082ee0c3830ec20b082e082c20bbbb83082e0c0e03bb0c20b83082ec30e0c3b082c20b820b082ee0c3830ec20b082e082c20bbb80b0380ee082c0e03bb0c3830ec20b082e082c20bb830e0c3b082c23820b0eeeee80e020bb00e83080eec20b03830ee080ec3082e0c20bbb082c0e03b820b0c3830eec30e0c3b082c3820b0ee0c3830ec20b0e082c3bb8203b0c3830ee0380ec30e0c3bb0c383082ec20b0e082c3b83082e02c20bb082c3820b0eeee80b03802ee082c3082e0c20bbb082c20b082e8203b0c0e83082eec30e0c3b0c383082ee0c3830ec0b082e082c20bbb082c20b820b082ec20b0e082c0bb820b082e082c20bb082c20b820b082eee80e03b02c20b820b082ee03830ec20b082e08c20bbb0280ec20b082e830e0c3b0c0e83082eec20c3b0c3830ee0c3830ec30e0c3bb0c830ec20b830e0c3b082ee830e0c3b0c20b83082ee0c382c308e0c3bb082c30e820b082ec30e0c3b0832e820b082e0c3b082c32823086eeeeeeeee⟩

def LowPriceR9B301I200S2P104 : Quote := Quote.make 9 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR9B301I200S2P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 286 leaves
def LowPriceR9B385I241S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3879 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc200b02ec0cbba830802ec0b00b80b080eee00b83082ec203b0c0b820b082ee0c3830ec20b082e082c20bbbb082c3280e0c3b0832ec20b2820b082e082c20bb0c832e082c20b820b082ec320cbb082c820b2ee80380ee0280ef020b808ec30e082f082c20b830ee80e0b082c20b8308eec20b0e0c3b0c82e083c23b0c832e823082e03b082c3282309eeeee⟩

def LowPriceR9B385I241S11P110 : Quote := Quote.make 9 (Fr.frac 241 144) (Fr.frac 22 13) LowPriceR9B385I241S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 308 leaves
def LowPriceR9B385I241S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6367 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c203bbc2080b0ec0bba80f002e800e830380eeec0e02c20bb02c20b820c3b0c3830eee082c0e0c0bb80e082f0c20b8308eec0b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e08c3bbb082c2820cb082ec328320cb082e0c832c20bb082ee830c0e03b83082ee00e82f082c20b823082ec30e082f0c382e8308e0b08c382ec20b0e0c3b082e82308e0b08c2836eeee⟩

def LowPriceR9B385I241S12P110 : Quote := Quote.make 9 (Fr.frac 241 144) (Fr.frac 22 13) LowPriceR9B385I241S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 294 leaves
def LowPriceR9B385I244S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1216 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc200b02ec0cbba83002ec0b00b80b080eee00b83082ec203b0c0b80b082ee0c3830ec20b082e082c20bbbb082c32830e02c0bb0832ec20b2820b082e082c20bb02c820b0ee082c20b820b082ec20b0e0cbb082c820b2ee80380ee0282f02808ec30e0c3b082c20b830ee80e0b082c30e8308eec20b08e0c3b0c82e0c82c20bb0c832e823082e03b082c3282309eeeee⟩

def LowPriceR9B385I244S11P110 : Quote := Quote.make 9 (Fr.frac 244 141) (Fr.frac 7 4) LowPriceR9B385I244S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 312 leaves
def LowPriceR9B385I244S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 507 400, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c203bbc2080b0ec0bba80f002e800e80280eeec0e0c20bb02c20b820c3b0c380b0eee082c0e0c3b80e03b0c20b8308eec0b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c23bbb082c2820cb082ec32830e0c3b082e0c3832c20bb082ee830c0e0b83082ee00e82f082c30e823082ec30e0c3b0c3832e8308e0b08c282ec20b08e08c3b082e82308e0b08c2836eeee⟩

def LowPriceR9B385I244S12P110 : Quote := Quote.make 9 (Fr.frac 244 141) (Fr.frac 7 4) LowPriceR9B385I244S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 279 leaves
def LowPriceR9B385I251S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1399 500, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec2002ec202cbba8000ee0c082e0c0e03bbb08203bc30e080bc20bb8302e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbc3202c3b0e0820bc3820b208cbc20bba82082f0c20b03830ee830c0e83082eec20b082e082c20bb082c20b820b08ee0c23830ec230e0cbb0c832c3820b0ee830382e023b08c2830ec230e820b086eeeee⟩

def LowPriceR9B385I251S10P110 : Quote := Quote.make 9 (Fr.frac 251 134) (Fr.frac 36 19) LowPriceR9B385I251S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 461 leaves
def LowPriceR9B385I255S5P107Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 63327 10000, Fr.frac 5075105 268435456, Fr.nat 0,
    0x3bba80003bc30383082ee0380e00bbc0e0c0bb0c3820b0ee0c20b8303a0c20bbc20cb02e0c3830ec20bbbba802c02e0c0e03bb0c20b830380eec3082e0c20bb082c2820b0ee082c20b820b082ec20b0e082c3bb80b0380ee082c30e0c3bb082c20b820b082ec20b0e082c3b820b082e082c20bb082c3820b0eeee802e020bb0302e830280eec203b0c3830ee03830ec30e0c3bb082c20b820b082ec20b0e082cb820b082e082c20bb082c820b0eee820b0380ee082c0e03bb082c30e820b082ec20b082e082c20bb082c3830ee820b082e08c23b0c2830ec20b0e80e0b0c2831eeeeeeee⟩

def LowPriceR9B385I255S5P107 : Quote := Quote.make 9 (Fr.frac 51 26) (Fr.frac 256 129) LowPriceR9B385I255S5P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 824 leaves
def LowPriceR9B385I256S3P104Tree : PriceTree :=
  ⟨Fr.frac 18463 250000000, Fr.frac 68089 10000, Fr.frac 1153429 134217728, Fr.nat 0,
    0xbba8000bc30383080eee038203bc203b0c20b80b0832ee0c0b80a03bc0e0c3b0c3820b0ee0c20b83082ec20b0e0832c20bbbbba802c0e0203bb00b83082ec3082e0c20bb00e83082ec320c3b082e83082e0c20bb082c2820b0eee0c20b83080eec3082e0c20bb082c3820b0ee0c20b83082ec20b0e082c3bbb830380ee082c0e0c3bb02c0e03b820b0380eec3082e0c20bb082c3820b0ee0c20b83082ec20b0e082c3bb820b0380ee082c0e0c3bb0c20b83082ec20b2082cb83082e0c20bb082c8232eeee80e020bb00e83080eec20b0c383082ee0380ec3082e02c20bbb082c30e0c3b8203b0c3830eec3082e0c3b0c832e0c3830ec320cbb80e03b0c3830ee03830ec30e0c3bb0c3830ec320cb830e0c3b0c832eee80b038082ee082c3082e0c20bbb082c20b080ee8203b0c0e83082eec30e0c3b0c3830ee0c3830ec30e0c0bbb0c383082ec320cb80b082e082c20bb0c830eee80e03b02c20b820b082ee0380ec20b082e0c23bb082c0b082e820b0280eec20b082e082c20bb02c3820b0ee820b080ee08c20bb0c2830ec20b0e830e0b0c2831eeeeeeeee⟩

def LowPriceR9B385I256S3P104 : Quote := Quote.make 9 (Fr.frac 256 129) (Fr.frac 257 128) LowPriceR9B385I256S3P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 766 leaves
def LowPriceR9B46I30S6P103Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 62393 10000, Fr.frac 7527597 268435456, Fr.nat 0,
    0xbbba800200bbc03b0c0b8203b0832ee0c0e00bb8300b8082ee02c3082e0c0e03bbbc0b082e080ec30e0c3bb082c8320cb2e0c0b80a0c3bc20b082e082c20bb83082e0c20bb082c2820b082ee02c20b820b082ec20b082e082c20bbbc32082cb0e082c8320cbc3bbba800ec0380ee02c02e0c20bbb082c0b0380ee082c30e0c3bb80e03b082c30e0c3b820b0c3830eeec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb0c832c8320cb2e082c20b820b082ec20b082e082c20bb820b082e082c20bb082c3820b0eec320b2082cbb80e03b082c30e0c3b820b0c3830eee0c3830ec20b0c380ee082c0e0bbb082c20b823082ec20b0e0c3b830e0c3b0c3832ec20b2082cb830e0c3b0c82e0c382c20bb082c832eee802e0203bb0c3082e820b0280eec30e0c3b082c20b823082ee0c3830ec3082e0c23bb082c20b820b082ec320cb820b08e08c3b0c832ee820b0380ee08c0e0bb082c30e820b082ec30e0c3b082e823082e0c3b082c32823086eeeeeee⟩

def LowPriceR9B46I30S6P103 : Quote := Quote.make 9 (Fr.frac 15 8) (Fr.frac 31 15) LowPriceR9B46I30S6P103Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 2753 leaves
def LowPriceR9B79I52S0P100Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 36977 5000, Fr.frac 1 512, Fr.frac 130547895 134217728,
    0xbba8003c0800eee080bc0b00b83038302eee038203bc203b0c0e03b80b0c0b83080eeee038302ec0e03b0c0e03b80b0c38302eee03830ec20b0c20b83080eee0380ec30380ee0c0e03bbbbbbba80c0e00bb03802ec0e03b0380ec30e0280ef0380ec20b0c3830ee082c30e0c3bb830e0c3b082c302e0c20bb8203b0c20b83082eeee80e03b0380ec20b0383c3082e0c20bba082c30380ee0c0e03bbb80e03b082c30380ee082c0e03bb8203b082c0e03b820b0380eeeeee00b83082ec0e00bb0380ec0e03b082c0e03b820b0380eee0380ec20b0380ee082c0e03bbb80e03b0380ec20b0380ee082c0e03bb80e03b082c0e03b820b0380eeeee0c20b83082ec0e03b0380ec20b0380ee082c0e03bb80e03b0c0e03b830380eeee0380ec0e03b0c0e03b830380eee0382c30380ee0c20bbbbbb83082e0c203bb0c20b83082ec3082e0c20bb0380ec20b0c20b83082ee082c3082e0c20bbb80e03b082c3082e0c20bb820b0c20b83082eeee0c20b83082ec0e03b082c308e0c3b820b0c3830eee0380ec20b0c3830ee082c0e03bbbb83082e0c0e03bb0c20b83082ec0e03b082c0e03b820b0380eee0380ec20b0380ee082c20bbb83082e0c20bb0380ec3082e0c20bb80e03b0c20b83082eeeeee80e020bb00e8082ec20b03830ee080ec302e0c20bbb082c0e03b820b03830eec3082e0c20bb0380ec3082e0c20bb80e03b0c20b83082eee0c20b83082ec0e03b0c20b83082ee0380ec30e0c3bbb820b0c3830ee0380ec30e0c3bb02c20b820b082ec0e0c3b0c3830ee0c3830ec30e0c3bb820b082e082c0e03bb0c3830ec30e0c0bb830e0c3b0c20b83082eeeee830380ee082c3082e0c20bbb082c0f082e820b0c20b83082eec30e0c3b0c20b83082ee0c38203bc20b082e082c0e03bbb082c0e0c3b8203b0c3830eec30e0c3b0c20b83082ee0c3830ec20b082e082c20bbb80e0c3b0c3830ee0c3830ec30e0c0bbb0c0b83082ec20b082e082c20bb820b082e082c20bb082c0e0c3b80e03b0c3830eeeee80e03b02c20b820b080eee0c0b83082ec20b03830ee080ec302e0c20bbbb03830ec30c3a082c20bb830e0c20bb082c20b820b080eeec30e0c3b02c20b820b082ee0280ec20b080ee830e0c3b0c30e820b082eef082c203b8203b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb830e0c3b0c3830ee0c3830ec30e0c0bbb0c3830ec3082e082c20bb83082e082c20bb082c20b820b080eeeee83082e082c20bb082c0e0c3b8203b0c3830eee082c20b820b03830eec30e0c3b0c20b80b082ee0c383082ec20b082e082c20bbbb0c383082ec20b082e082c20bb80b082e082c20bb082c203b820b03830eeec20b02c20ba0380ec30a0c3bb082c20b8203b03830eec0e0c3b0c3830ee0c3830ec30e0c3bba0c3830ec30e0c20bb830e0c3b02c20b820b082eec20b0c3a082c20bb0c3830ec30e0c20bba082c20b820b080eec203b082c20ba0c3830ec30a0c3bbbb820b082e082c203bb0380ec30e0c3b830e0c3b0c0b80b082eee082c30e0c3b80e0c3b0c38302eec30e0c20bb082c20b820b082ee02c20b820b082ec20b082e082c0e0c3bbbb0c20b820b082ec20b082e082c20bb820b082e082c20bb082c0e03b8203b0c3830eeec20b03830ee03830ec30e0c3bb0c3830ec302e02c20bb8302e0c20bb082c20b820b082eee0c3830ec30e0c20bb830e0c0bb082c20b820b082eec20b082e082c20bb082c20b820b080eee082c20b820b082ec203b0c3830ee0c3830ec30e0c3bbbb820b080ee082c30e0c3bb0c3830ec30e0c0bb830e0c3b02c20b820b082eee03830ec30e0c3b830e0c3b0c20b80b082eec3082e082c20bb082c20b820b082ee082c20b820b082ec20b080ee080ec30e0c3bbbb1c279c2709e79c27039e70c39c302e79e79eeeeeeeee⟩

def LowPriceR9B79I52S0P100 : Quote := Quote.make 9 (Fr.frac 52 27) (Fr.frac 53 26) LowPriceR9B79I52S0P100Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 410 leaves
def LowPriceR9B96I47S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12677 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c0bbc02cbaa0300f083082ee803b080ec3082e082c0e03bb80e03b082c0e0c3b820b0c3830eeeec302e0830ec20c3bb02c3820c3b082ee03c20b8302e02c20bbc20b082e0820bc20bb820b082e082c20bb082c20b820b082ee08c20b830ec20b08e0c3bbc20b0e082c20bb0c832e083c20b8320cbc320cbbb0832c820b208cb2ea03820bc20b0380ec20b0382e082c20bba082c20b0c23a0c20bbb0c3830ec30e0b820b082ec20b08e082c3b82308e0c3b0c82ec3208f0ea0c08e0b80a0bc230a0b0ca08c27bbbb⟩

def LowPriceR9B96I47S12P105 : Quote := Quote.make 9 (Fr.frac 47 49) (Fr.nat 1) LowPriceR9B96I47S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 451 leaves
def LowPriceR9B96I47S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 5183 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2ec00ec02c0bbb00cbc0baa03c0200bba002c203ba0c0b0c0ba082c0a0bbbb02c20b8203b0c380b082eec30e02c0b820b082ef0c382082f082ee83082e082c20bb082c203b80e0c3b0c3830eee082c203b820b082ec30e0c3b0c3830ee0c380ec30e0c3bbb0830ec20b830e0c3b0c830eec20b082e082c20bb830e0c3b0c3832e0c3832c320bb082c20b820b08eeec20c3b02e083c38320cbc20bb082ea0c308c20b83082ee0c08e0bb80282e0bc30a0c3b082c20ba0382c30a0bb082c20b8230ec230e0cba082c20b830ec20b0a0cbb082c3832c32a08c20b823c230a0dbbbb⟩

def LowPriceR9B96I47S14P105 : Quote := Quote.make 9 (Fr.frac 47 49) (Fr.nat 1) LowPriceR9B96I47S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 420 leaves
def LowPriceR9B96I48S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12711 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c0bbc02cba80e03820bf00f08302ee80b082c3082e082c0e03bb80e03b082c0e0c3b820b0c380eeeec302e0830ec0e0c0bbb02c0b8320c3b0832ee03c20b83082e02c20bbc20b082e0820bc20bb820b082e082c20bb082c20b820b082ee08c20b8308ec20b082e08c3bbc20b02e082c20bb0c830ee0823c20b830e0cbc30e0cbbb080b2c820b2082cb0ee80e082f0380ec20b0382e08c20bb820f0c2380eee0c08e0b80a0bf0c3830ec30e0cb820b082ec20b082e082c3b82308e0c3b0c82ec32082f0e82308e08f0c836eeee⟩

def LowPriceR9B96I48S12P105 : Quote := Quote.make 9 (Fr.nat 1) (Fr.frac 49 47) LowPriceR9B96I48S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 452 leaves
def LowPriceR9B96I48S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 641 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f002ec00ec02c0bbb002cbc0ba830200bb80f02c203b820f0c3830eeee0c30c20b83082ee0c08e0bb80282e0bf02c20b8203b0c380b082eec30e02c0b820b082ef0c382082f082ee83082e082c20bb082c20c3b80e0c3b0c3830eee082c20b820b082ec30e0c3b0c3830ee0c380ec30e0c3bbb0830ec20c3b830e0c3b0c3830eec20b082e0832c20bb830e0c3b0c3830ee0c3832c320bb082c20b820b082eeec202c3b082e083c38320cbc20bb0832e823082e082f082c20b82308ee082c20b830ef082c20b8230ec20b0e0cb820f08ee08c20b823f082c38232c32820f09eeee⟩

def LowPriceR9B96I48S14P105 : Quote := Quote.make 9 (Fr.nat 1) (Fr.frac 49 47) LowPriceR9B96I48S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 395 leaves
def LowPriceR9B96I49S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1111 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bbc030ec0bba803f00e8038082eec20c0bb02c0b820c0bb0c380b082eee080bc0e0c0bb820b0280ee082c0e03bbc0b082e082c20c3bb082c20b830e0c3b0c832ee082c30e0c3b820b0c3a082c20bbc30e0c3b0c832e0c382c20bbbb02c383202c3b082ec32820b0e082c20bb0832e082c23820b0ec20bb082ee83020b8082ee00e0b80a0bf082c0e03b820b082ec308e0c3b08c2830ee0c382c320bb83082e0c3b082c20b8230eec30e082f082e08c832f082e80e0f0c382e0382f082c382309eeeee⟩

def LowPriceR9B96I49S11P105 : Quote := Quote.make 9 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR9B96I49S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 425 leaves
def LowPriceR9B96I49S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6369 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c0bbc02cba8203820bf00f08302ee80b082c3082e082c203bb80e03b082c0e03b820b0380eeeec302e0830ec0e02c0bbb02c0b830e02c3b0832ee02c20b830a02c20bbc20b082e0830ec20c3bb820b082e082c20bb082c30e820b082ee08c20b8308ec20b082e082c23bbc20b082e082c20bb0c3830ee082c20b8230a0cbc30e0cbbb0c80b2c820b2082cb0ee80e082f0380ec20b0382e08c20bb820f0c2380eee0c08e0b80a0bf0c3830ec30e0cb820b082ec320b082e082c3b82308e0c3b0c82ec32082f0e82308e08f0c836eeee⟩

def LowPriceR9B96I49S12P105 : Quote := Quote.make 9 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR9B96I49S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
