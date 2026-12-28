module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 580 leaves
def LowPriceR4B64I28S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 679 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0xeec0803b08302eef082032c0bb032eea03802e020bbc302c0e0c0bba080ec20b03c20c3ba080ec3082e02c20bbbb0c0b8203b0c38302eec20c3b0830ee02c0b820b082ec20b02e082c20bbb830e0c0bb02c203b820b03830eee0c20b80e03bc20b0c3830ee083c30e0c3bbb03830ec30e0c3b830e0c3b0c3830eec20cb082e0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0cbb0c3832c20b820b082eeec20cb0ca0c3820b0ec20bb02ca082c3820b0ec20b820b0e08c3b082ec320cbba0380ec0e03b082c20b823082ee0382c308e0c3bb820b083c0e0ba08c23bc0e03b0c3830ee082c30e0bb0c83c20b830e0c3bc20b08e08c3ba082c20b8308ec20b082e08c23bb0c3832c20b820f08ec320cba0c382c30e0b8308ec20b0ca08c27bbbb⟩

def LowPriceR4B64I28S12P108 : Quote := Quote.make 4 (Fr.frac 7 9) (Fr.frac 29 35) LowPriceR4B64I28S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 670 leaves
def LowPriceR4B64I29S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2201 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c002ef002c0c3bb0820c3b02eeea00bc03a0203bb00ec30e02c203bb802e0c20bb080ec30e0c20bb830e0c3b082c20b820b0380eeeec203b03c20c3ba0c383082ec20b082e0830ec20c3bbb082c0b830e082f0832ec20cba082c0e0c3b80e03b0c3830eec30e0c3b0c3830ee0c380b02ec30e0c3bb830e0c3b0c3830ee0c3830ec30e0c3bb082c20b820b082ec30e0c3b820b08e08c3b0c3830eeec20cb0e0c832c20bb0ca0c832c20b8320cb0ec20bbba0c02e020bb8020ba00e0bbc02e0c20bb0c20b80a03bc20b0380ee082c0e0bba0c20b83082ec0e0b0c2830ee082c30e0bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0cbb80e0b0c382e0c2830ef0c382c20b820b082eec20b0e082c3b082e082c3830ec20bba0c3830ec20b082e082c20bb80e0f0c382ec20b082e082c20bb0c3820bc20ba08c23830ec230e0c27bbbbb⟩

def LowPriceR4B64I29S10P108 : Quote := Quote.make 4 (Fr.frac 29 35) (Fr.frac 15 17) LowPriceR4B64I29S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 623 leaves
def LowPriceR4B64I29S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3557 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0300eef082030ec20c3bb080b2eea08203bc00ba0c03a0c203bbb038302ec0b080ee03830ec302e02c20bbb820b03830ee03820bc30e0c0bbb0c0b80b082ec203b0c3830ee03830ec30e0c3bb820b080ee082c0e03bb0c3830ec30e0c3b830e0c3b0c3830eeeec30e0c3b083c0ba082c20b820c3b0832ec20b0e082c0bbb0c80f0ec3a0c3830ec30e0c3b830e0c3b0c3830eec20cb082e0c832c20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c832c20b820b08eec320cb20c832cbba02c30380ee0c0e03bb830c0e0ba0c0e0bbc20b082e082c20bb082c20b830a0c3bc30e03b0c3830ee082c20bba082c20b820b082ec0e0b0c280ee082c20bbb0c3830ec320b820b082ec20b0e08c3b820b08e082f0c3832ec20b2082cba0c23830ec23082e0c3b82308ec20b08e0c3b083c3a0c382c21bbbbb⟩

def LowPriceR4B64I29S11P108 : Quote := Quote.make 4 (Fr.frac 29 35) (Fr.frac 15 17) LowPriceR4B64I29S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 607 leaves
def LowPriceR4B64I29S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2691 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xeec0803b08302eef082030ec0bb032eea03802e020bbc302c20c0bba080ec20b03c203ba082c3082e02c20bbbb0c0b8203b0c38302eec20c3b0830ee02c20b820b082ec20b082e082c20bbb830e0c0bb02c203b820b03830eee0c20b80a03bc203b0c3830ee0382c30e0c3bbb03830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec320cbb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320b830e0cb082eeec20c3b0ca0c3820b0ec20cbb02ca082c3820b0ec320cb820b0e082c3b0c82ec320cbba0380ec0e03b082c20b823082ee0382c308e0c3bb820b083c0e0ba08c23bc0e03b0c0e830ee082c30e03bb0c382c320b830a0c3bc20b082e08c3ba082c20b8308ec20b082e08c23bb0c3830ec20b8320f08ec320cba0c382c30e0b8308ec320b0ca08c27bbbb⟩

def LowPriceR4B64I29S12P108 : Quote := Quote.make 4 (Fr.frac 29 35) (Fr.frac 15 17) LowPriceR4B64I29S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 689 leaves
def LowPriceR4B64I30S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4447 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c002ef002c0c3bb0820c3b02eeea00bc0a0203bb00ec0e02c203bb80e0c20bb080ec30e0c20bb830e0c3b082c20b820b0380eeeec203b00ec20c3ba0c383082ec20b0c3a0830ec320c3bbb0832c0b830e0c3b0832ec320cba082c0e0c3b8203b0c3830eec30e0c3b0c3830ee0c0b820b082ec30e02c3bb830e0c3b0c3830ee0c3830ec30e0c3bb082c20b820b082ec20b0e082c3b820b082e082c20bb08c3830eeec320cb0ca0c832c20bb0ca0c832c20b8320cb082ec20bbba002e020bb8020ba00a0bbc03a020bb0c20b83082ec20b0380ee082c0e0bba0c20b83082ec0e0b083c20ba082c30e03bbb0c3830ec30e0c3b830e0c3b0c3830eec230e0c3b0c3830ee0c3830ec30e0cbb80e0b0c382e083c20bb0c382c20b820b082eec320b0e082c3b082e082c3830ec20bba0c23830ec20b082e082c20bb80e0b0c382ec20b08c3a082c20bb0c3832c20ba08c23830ec230a0c27bbbbb⟩

def LowPriceR4B64I30S10P108 : Quote := Quote.make 4 (Fr.frac 15 17) (Fr.frac 31 33) LowPriceR4B64I30S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 634 leaves
def LowPriceR4B64I30S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3559 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0300eef082030ec20c3bb080b2eea0203bc00ba0c03a020bbb038302ec3080ee0830ec302e02c203bbb820b03830ee080ec30e0c3bb0c0b80b082ec203b0c3830ee03830ec30e0c3bb820b080ee082c0e03bb0c3830ec30e0c3b830e0c3b0c3830eeeec30a0c0bb0832c0ba082c20b820c3b0830eec20b0ca082c20bbb0c820b0ec3a0c3830ec30e0c3b830e0c3b0c3830eec320cb082e0c832c20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c832c20b8320b082eec320cb20c832cbba02c30380ee0c0e03bb830c0e0ba0c0a0bbc20b0c3a082c20bb082c20b820f082ec30e03b0c3830ee082c30e0bba082c20b820b082ec0e0b083c20ba082c20bbb0c3830ec320b8320b082ec20b0e082c3b820b08e0c3b0c3830eec320b2082c3ba0c23830ec20b082e0c3b82308ec20b0ca0c3b082c3a0c382c21bbbbb⟩

def LowPriceR4B64I30S11P108 : Quote := Quote.make 4 (Fr.frac 15 17) (Fr.frac 31 33) LowPriceR4B64I30S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 708 leaves
def LowPriceR4B64I31S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4493 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c002ef002c0c3bb0820c3b02eeea00bc0a0203bb02c0e02c203bb80e0c20bb080ec30e0c20bb80e0c3b02c20b820b0380eeeec203b00ec20c3ba0c383082ec20b0c3a03830ec30a0c3bbb0832c0b830e02c3b0832ec320cba082c0e0c3b8203b0c3830eec30e0c3b0c3830ee02c20b820b082ec20b0e082c3bb830e0c3b0c383082ee0c3830ec3082e0c20bbb082c20b820b082ec20b0e082c3b820b082e082c20bb082c3820b0eeec320cb0ca0c830ec20bb0ca0c3832c20b8320cb082ec20bbba00e020bb8020ba00a0bbc0a020bb0c0b83082ec20b0380ee082c0e0bba020b8082ec20b082c20ba082c30a03bbb0c3830ec30e0c3b830e0c3b0c3830eec20b082e08c3b0c3830ee0c3830ec30e0c3bb80e0b0c382e082c20bb0c3832c320b820b082eec320cb08e082c3b082e082c3830ec20bba02380ec20b082e082c20bb80e0b0c382ec0a0b08c23a082c20bb0c3830ec20ba08c2380ec230a0c27bbbbb⟩

def LowPriceR4B64I31S10P108 : Quote := Quote.make 4 (Fr.frac 31 33) (Fr.nat 1) LowPriceR4B64I31S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 671 leaves
def LowPriceR4B64I31S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3559 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec08300eef082030ec20c3bb080cb0eeea020bc00ba0c03a020bbb038302ec3080ee080ec302e02c203bbb80b03830ee080ec30e0c3bb0c0b83082ec203b0c3830ee03830ec30e0c3bb820b080ee082c0e03bb0c3830ec3082e0c20bb830e0c3b0c3830eeeec30a0c0bb0832c20ba082c20b820c3b0830eec20b0ca0832c20bbb0c3820b0ec3a0c3830ec30e0c3b830e082c20bb0c3830eec320c3b082e0c3830ec20bb820b082e082c20bb0c3830ee08c3830ec30e0c3bb0c3830ec20b8320cb082eec320cb20c832c3bba02c30380ee0c0e03bb830c0e0ba0c0a0bbc20b0c3a082c20bb082c20b820b082ec30e0c3b0c3830ee0382c30e0bba082c20b820b082ec0a03b082c20ba082c0a0bbb0c3830ec30e0cb830e0b082ec20b08e082c3b820b082e08c3b0c3830eec320b0e082c3ba0c23830ec20b082e0c3b82308ec20b0ca0c3b082c3a0c382c21bbbbb⟩

def LowPriceR4B64I31S11P108 : Quote := Quote.make 4 (Fr.frac 31 33) (Fr.nat 1) LowPriceR4B64I31S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 647 leaves
def LowPriceR4B64I31S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 263 1000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xeec0280b08302eef0820830ec0cbb0832eea03802e020bbc302c20c3ba082c0b02c203ba082c30c3a0c20bbbb0c0b8203b038302eec20c3b0c3830ee02c20b820b080eec20b082e0830ec20bbb830e0c0bb02c203b820b03830eee0c20b83082ec203b0c3830ee0382c30e0c3bbb03830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c82eeec320c3b0c3a082c3820b082ec320cbb082ca082c20b820b082ec320cb820b082e082c23b0c832ec320cbba0380ec20b0c20b83082ee082c3082e0c3bb820b082c0e0ba0c23bc0a03b082c30e0ba082c30a03bb0c3830ec30e0b820b082ec320b082e082c23ba082c20b82308ec320b0c3a082c20bbb082c3830ec320b8320b082ec320cba0c382c30e0b8308ec320b0ca08c21bbbbb⟩

def LowPriceR4B64I31S12P108 : Quote := Quote.make 4 (Fr.frac 31 33) (Fr.nat 1) LowPriceR4B64I31S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 733 leaves
def LowPriceR4B64I32S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4539 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3f02c0c03bb0802c0c3bb0c820c3b02eee80802ee00e020bb83020b808eef02c0e0c203bb80e0c20bb080ec30e0c20bb80e0c3b02c20b820b080eeeec302e0c383082ef00ec20c3b830e03830ef0c3820f082eee082c0e0c3b8203b0c3830eec30e0c0bb0c380b0ee082c20b820b082ec20b02e082c20bbb830e0c3b0c0b83082ee0c3830ec3082e0c20bbb082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b0eeef0832c0b830e02c3b0c832ec320cb820f02e0c3830ef0c830ee0c3830ec20b830e0cb082ef0c832ee83082e020b8082ef0c383082ec20b0380ee082c0e0bb830e082f082c20b823082eee02380ec20b082e082c20bb80e0b0c382ef0c3830ec3082e0c3b830e0c3b0c3830eec20b082e082c23b082c3830ee0c3830ec30e0c3bb80e0b0c380ee082c20bb0c3830ec320b820b082eec320cb082e0c82c23b082e082c38230ec20bb82308e082f082c23830ee08c2380ef0c3830ec20b8320f0836eeeee⟩

def LowPriceR4B64I32S10P108 : Quote := Quote.make 4 (Fr.nat 1) (Fr.frac 33 31) LowPriceR4B64I32S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 697 leaves
def LowPriceR4B64I32S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 889 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x20bf00ec03c0c0bbb082030ec20c3bb0820cb0eee8300b830380eee02c3080ee0c0e03bb820f0c20b8308eef08302ec3080ee080ec302e02c203bbb80b080ee082c30e0c3bb0c0b83082ec20b0c3830ee03830ec30e0c0bbb820b082e082c20bb0c3830ec3082e0c20bb830e0c3b0c20b830eeeec20f0830ee082c20b80e0c3b0c3830eef0830ec20b830e0832f0c3830eee0c3830ec30e0c3b80b082e082c20bb082c3820b0eec30e0c3b082e0c3830ec20bb820b082e082c20bb082c3820b0ee082c20b830ec30e0c3bb0c3830ec20b830e0cb082eef02c3820b0ec38320f0e0c832f082ee80e082f0c3830ee082c20b823082ef082c20b820b082ec30e0c3b0c3830ee0382c30e0c3bb823082e082f082c20b8308eee0c23830ec20b082e0c3b82308ef0c3830ec30e0c3b830e0cb0c82ec320b082e082c3b820b082e08c3b08c3830eec320cb0e082c3b830e08f0c82e0c382f082c3831eeeee⟩

def LowPriceR4B64I32S11P108 : Quote := Quote.make 4 (Fr.nat 1) (Fr.frac 33 31) LowPriceR4B64I32S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 661 leaves
def LowPriceR4B64I32S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1297 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x380a020bbf000eec00bc203c0c3bbb0820830ec0cbb0832ee82082f02c203b82082f0c20b820f03830eeee0380ec20b0c20b83082ee082c308e0c3bb80e0f08c20b830eef0c0b820b038302eec20c3b0c38302ee02c20b820b080eec20b082e0830ec20c3bbb80e0c3b02c20b820b03830eee0c20b83082ec203b0c3830ee0382c30e0c3bbb03830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3832eeec20f02e082c0b820b082ef02c3820f0ee0c832c20b8320cb082ec320cb8320cb082e082c20bb0c832ef0832c83208f0ee83082e082f082c30e03b820f082ee082c20b823082ef0c3830ec30e0c3b820b082ec30e0b082e082c20bb82308e082f0c3830eee0c382c30e0b8308ef082c3830ec320b830e0b082ec320cb8230e08f0c831eeeee⟩

def LowPriceR4B64I32S12P108 : Quote := Quote.make 4 (Fr.nat 1) (Fr.frac 33 31) LowPriceR4B64I32S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 872 leaves
def LowPriceR4B64I32S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 6839 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3b003b080b0830eeee80e038082ef0383080eec0f038302ee02c0e0c0bb8203b0c20b80b080eeef0c0b8203b0c3830eec203b082e0c380b082ec320cbb830e080ef02c20b820f0c3830eee0c3830ec3082e0c20bb830e0c3b082c20b820b082eef0830ec20cb830e0c3b0c3830eec20b2082cb830e082f0c3830ee082c20b80e03b082ef0c832c38320f0eeee820f0c20b83080eee082c3082e0c20bb820b0c20b83082eef03830ec20b03830ee082c30e0c3bb83082e0c20bb080ec30e0c3b80e03b0c3830eeec3082e0c20bb082c20b820b082ee02c20b820b082ec20b082e082c20bbb0c3830ec20b830e0c3b082ec320cb830e0cb082e082c20bb0c832ee082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b082e082c20bb0c832e082c20b820b082ec320cbbb83082e0c3830ef03830ec30e0c3b830e082f0c3830eee0c380ec20b082e082c20bb80e0b08c20b830eef082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b082e082c20bb0c832e082c23820b0ec320cbb830e082f0c3830ee082c20b8308ef0c3830ec320cb830e08f0c831eeeeeee⟩

def LowPriceR4B64I32S7P108 : Quote := Quote.make 4 (Fr.nat 1) (Fr.frac 33 31) LowPriceR4B64I32S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 746 leaves
def LowPriceR4B64I33S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 917 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3f02c0c03bb08202c0c3bb0c820c3b02eee8080ee00e00bb83020b80eef02c0e0c203bb80e0c0bb082c30e0c0bb80e0c3b0c20b820b080eeeec302e0c383082ef00ec20c3b830e02830ef0c3820b082eee082c0e0c3b8203b0c3830eec30e0c0bb0c2820b02ee082c20b820b082ec20b082e082c20bbb80e0c3b0c20b83082ee0c3830ec3082e0c20bbb082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eeef0830ec20b830e082c3b0c832ec320cb820b082e0c2830ef0c3830ee0c3830ec20b830e0c3b082ef02c8232ee83082e020b8082ef0c3830ec20b0380ee082c0e0bb830e082f082c20b823082eee0380ec20b082e082c20bb80e0b0c382ef0c3830ec3082e0c20bb830e0c3b0c3830eec20b082e082c20bb082c38230ee08c23830ec30e0c3bb80e0b0c3830ee082c20bb0c3830ec320b820b082eec30e0cb082e0c82c23b082e082c3820b0ec20bb82308e082f082c23830ee08c2380ef0c3830ec20b8320f0836eeeee⟩

def LowPriceR4B64I33S10P108 : Quote := Quote.make 4 (Fr.frac 33 31) (Fr.frac 17 15) LowPriceR4B64I33S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
