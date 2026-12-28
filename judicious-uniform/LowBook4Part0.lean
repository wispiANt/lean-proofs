module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 573 leaves
def LowPriceR3B48I19S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 126 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ec0302ef0030ef080f0eeea03802e020bbc0c0ba02c02e0c20bbb0830ec30e02c20c3bb83082e0c0b83082ef03830ec30e0c3b830e0380ef02c20b820f082eeec0b082e03830ec30e0c3bb082c8320cb0ee0c380b082ec0b02e082c20bb820b082e082c203bb082c20b8320cb082eec320c3b0e0c3830ec3bba0820bc30380ee082c0e03bb820b0c0e83082ee082c3082e03bbc3082e02c20bb0380ec30e0c3b830e0c3b0c3830eee082c20b820b082ec30e0c3b0c3830ee0c380ec30e0c3bbb083c30e0c3b830e0c3bc320cb082e083c20bb830e0c3b0c3830ee0c3830ec30e0cbbc30e0c3b0e0c3820bc3ba082c20b83082ec20b082e082c20bb80a0b08c23a08c23bc20b082e082c20bb082c820b0ee08c23830ec230e0c27bbbbb⟩

def LowPriceR3B48I19S10P114 : Quote := Quote.make 3 (Fr.frac 19 29) (Fr.frac 5 7) LowPriceR3B48I19S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 540 leaves
def LowPriceR3B48I19S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 104 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x30300eec080b00eef020830ef032eea00b8082e0203bbc303c203ba080ec3080ee082c0e0c0bbbb0c380b02ec302e0830ec0e0c3bb82082f0c3830ee082c20b820b03830eef0c3830ec30e02c20bb80f082e0c3830ef082c20b820f082eeec20b02e0c3830ec20cbb0c832e02c3820b02ec30e0c3b820b082e082c20bb0c3830eec20b2082cbba03820bc20b0c20b83082ee0380ec3082e0c20bbb8203b082c30e820b082ee082c308e0bbc20b0c3830ee082c30e03bb0c3830ec30e0c3b830e0c3b0c3830eee082c20b820b082ec20b082e082c20bbb083c238320cbc30e0c3b820b082e082c23bc20b2083cba082c20b830ec20b082e0c3b820b0c3a0c3bc20b0e0c3b082e0c382c320dbbbbb⟩

def LowPriceR3B48I19S11P114 : Quote := Quote.make 3 (Fr.frac 19 29) (Fr.frac 5 7) LowPriceR3B48I19S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 724 leaves
def LowPriceR3B48I19S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 693 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2c00ef002f00f02eeea0203bc0a00bb0c03b820f0c383082eec30e0c203bb02c20b80e0c3b0c3830eee080ec30e0c3b830e0c3b0c20b80b082eec30e02c20bb02c3820b02ee082c203b80e0c3b0c3830eec20c3b082e0c3830ec20bbbba0c0e03b80280ee0c0e00bbbc20b0c383082ee080ec3082e0c20bbb0c380e03bc20b0380ee083c30e0c3bb80e0c3b0c20b83082ee0c3830ec20b082e082c20bbbc30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee0c3820bc30e0c3b820b082e082c20bbc30e0c3b082e0c3820bc320cbbba03830ec20b080ee082c0e0c3bb820b082c30e0c3ba082c30c3a0c23bbc30e0c3b082c20b820b082ee0c20b83082ec20b082e082c20bbb082c20b820b082ec20b0e082c3b820b082e0c832c20bb082c3820b082eee0c20b83082ec20b082e082c20bb8308e0c3b082c20b82308eec30e0c3b082e0c382c20bb082c20b820b082ee082c20b82308ec20b082e082c20dbbbbbbb⟩

def LowPriceR3B48I19S7P114 : Quote := Quote.make 3 (Fr.frac 19 29) (Fr.frac 5 7) LowPriceR3B48I19S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 611 leaves
def LowPriceR3B48I20S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1009 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ec0302ef0030ef080b0eeea0380e020bbc00ba0c02e0c20bbb0830ec30e02c203bb83082e0c0b83082ef03830ec30e0c3b830e0280ef02c20b820b082eeec0b082e03830ec30e0c3bb082c28320cb0ee0c0b820b082ec20b082e082c20bb820b080ee080ec30e0c3bb0c832c20b830e0c3b082eec30e0c3b0e082c3820b0ec0bbba082c30380ee082c0e03bb820b083c0e03ba082c3082e03bbc3082e02c20bb03830ec30a0c3b830e0c3b0c3830eee082c20b820b082ec30e0c3b0c3830ee0c380ec30e0c3bbb0c3830ec30e0c3b830c3a0c3bc30e0c3b082e0c832c20bb830e0c3b0c2830ee0c3830ec30e0cbbc20b0e08c3b082e0c3820bc20bba082c20b83082ec0e0b0c382e082c20bb8308e08f08c23830eec20b082e082c20bb082c3820b0ee08c20b830ec20b0e0c27bbbbb⟩

def LowPriceR3B48I20S10P114 : Quote := Quote.make 3 (Fr.frac 5 7) (Fr.frac 7 9) LowPriceR3B48I20S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 557 leaves
def LowPriceR3B48I20S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 823 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000eec080b00eef020830ef0832eea00b8082e0203bbc30c203ba080ec3080ee082c0e0c0bbbb0c380b02ec302e0830ec30e0c3bb82082f0c3830ee082c20b820b03830eef0c38302ec302e082c20bb820b082e0c2830ef082c20b820b082eeec20b082e0c3830ec320c3bb0c80b2e082c0b820b082ec30e0c3b820b082e082c20bb0c3830eec20b2082cbba0380ec20b0c20b83082ee080ec3082e0c20bbb820b03820bc308e0c3ba082c308e0bbc20b0c3830ee082c30e0c3bb0c3830ec30a0c3b830e0c3b0c3830eee082c20b820b082ec0e0b0c382e082c20bbb082c20b830a0cbc30e0c3b820b082e082c20bbc20b2083cba082c20b830ec20b082e0c3b830e0f0c382ec20b0e0c3b0c832e0c382c320dbbbbb⟩

def LowPriceR3B48I20S11P114 : Quote := Quote.make 3 (Fr.frac 5 7) (Fr.frac 7 9) LowPriceR3B48I20S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 756 leaves
def LowPriceR3B48I20S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 2839 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2c00ef002f00b02eeea020bc0a00bb0c03b820f0c383082eec0e0c203bb02c30e80e0c3b0c3830eee080ec30e0c3b80e0c3b0c20b80b082eec30e02c20bb082c3820b082ee082c20c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bbbba0c0e03b8020ba0c0e03bbc20b0c383082ee080ec3082e02c20bbb0c380a03bc20b03830ee080ec30e0c3bb80e0c3b0c30e820b082ee0c3830ec20b082e082c20bbbc30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b0832ee0c3830ec30e0c3b820b0c3a082c20bbc30e0c3b0c832e0c3830ec320cbbba03830ec20b0380ee082c0e0c3bb830e082f082c30e0c3b820f0380eeec30e0c20bb082c20b820b082ee0c20b83082ec20b082e082c203bbb082c20b8320c3b082ec20b0ca082c20bb830e0c3b082e0c3830ec320cbb082c20b820b082eee0c20b83082ec20b0380ee082c20bb83082e0c3b082c20b82308eec30e0c3b0c832e0c382c20bb082c20b820b082ee082c20b82308ec20b082e082c21bbbbbbb⟩

def LowPriceR3B48I20S7P114 : Quote := Quote.make 3 (Fr.frac 5 7) (Fr.frac 7 9) LowPriceR3B48I20S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 651 leaves
def LowPriceR3B48I21S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2019 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ec0302ef00830ef080cb0eeea0380e020bbc03a0c0e0c20bbb080ec30e02c203bb83082e0c0e83082ef03830ec30e0c0bb830e0c20bb082c20b820b082eeec0b080ee03830ec30e0c0bbb082c28320c3b0ee0c0b820b082ec20b082e0832c20bb820b03830ee03830ec30e0c3bb0c3830ec20b830e0c3b0c832eec30e082c3b02e082c3820b0ec20bbba082c3080ee02c0e03bb820b083c0e03ba082c3082e03bbc3082e02c20bb02830ec20b03830ee830e0c3b0c30e830eee082c20b820b082ec30e0c3b0c3830ee0c380ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c832e0c3830ec20bb830c3a0c3b0c82c20ba0c3830ec30a0c3bbc20b0e082c3b082e08c3830ec20bba082c20b823082ec0e0b0c382e082c20bb8308e08f08c23830eec30e0b0c82e082c20bb082c2820b0ee08c20b830ec20b0e0c27bbbbb⟩

def LowPriceR3B48I21S10P114 : Quote := Quote.make 3 (Fr.frac 7 9) (Fr.frac 11 13) LowPriceR3B48I21S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 583 leaves
def LowPriceR3B48I21S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 13 80, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000eec08300eef020830ef080b2eea00b8082e020bbc30c203ba082c3080ee082c0e0c0bbbb0c380b02ec302e0830ec30e0c3bb8203b0c3830ee082c302e820b02830eef0c38302ec3082e082c20bb820b082e082c20bb082c20c3b80e03b0c3830eeeec20b082e0c380b0ec320c3bb0c820b2e082c20b820b082ec30e082c3b820b082e0c82c20bb082c3820b0eec20b2082cbba0380ec20b0c20b83082ee082c3082e0c20bbb820b03820bc308e0c3ba082c308e0bbc20b0c3830ee082c30e0c3bb0c2830ec20b0c82e830e0c3b0c2830eee082c0e0b820b082ec30e03b0c3830ee082c20bbb082c20b820b082ec30e0c3b8320b0c3a082c20bbc20b2082c3ba082c20b830ec20b082e0c3b830e0f0c382ec20b08e0c3b0c832e0c382c320dbbbbb⟩

def LowPriceR3B48I21S11P114 : Quote := Quote.make 3 (Fr.frac 7 9) (Fr.frac 11 13) LowPriceR3B48I21S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 796 leaves
def LowPriceR3B48I21S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 2913 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2c02f002f080b030eeeea020bc200bb0c03b820f0c383082eec0e0c203bb02c30e80e0c3b0c3830eee082c30e0c3b80e0c3b0c20b80b080eeec302e082c20bb082c0b820c3b082ee080ec0e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bbbba0203b800ba0c0e03bbc20b00e83082ee080ec3082e02c20bbb0c383082ec20b03830ee080ec30e0c3bb80a0c3b0c3830ec30e0c3ba0c3830ec20b0c3a082c20bbbc30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20cb830e0c3b0c832ee0c3830ec30e0c3b8302e083c20bb0c3820b02eec30e0c3b0c832e0c3830ec320cbbba0380ec20b0380ee082c0e03bb830e082f082c30e03b820b0380eeec3082e0c20bb082c20b820b080eee0c20b83082ec20b0380ee082c0e03bbb0c3830ec20f082e830e0c3b0c3830eec30e0c3b0c832e830e0c3b0c3830ee0c3830ec30e0c3bb082c32820b082eee02c20b83082ec20b0380ee082c20bb83082e0c3b082c20b82308eec30e0c3b0c3830ee0c382c20bb082c20b820b082ee082c20b82308ec20b082e082c21bbbbbbb⟩

def LowPriceR3B48I21S7P114 : Quote := Quote.make 3 (Fr.frac 7 9) (Fr.frac 11 13) LowPriceR3B48I21S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 679 leaves
def LowPriceR3B48I22S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2019 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec0302ef00830ef080cb0eeea0380e020bbc03a0c0a020bbb080ec30e02c203bb83082e083c0e0c3bb03830ec30e0c0bb830e0c20bb082c20b820b080eeeec0b080ee03830ec30e02c0bbb082c28320c3b02ee0c20b820b082ec20b082e0830ec20bb8203b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e0c3b0c832eec20b0e082c3b082e082c3820b0ec20bbba082c3080ee02c0e03bb820b082c0e03ba082c303a03bbc3082e02c20bb03c20b830e0c3bc203b0c3830ee0383c30e0c3bba082c20b820b082ec30e0c3b0c3830ee0c380ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c832e0c3830ec320cbb830e0f0c3830ee0c3830ef0c3832c20b820f082eec20b0e082c3b082e082c3830ec20bba082c20b823082ec0e0b0c3830ee082c20bb8308e0b08c23830eec30e0c3b0c382e082c20bb0c3820bc20ba08c20b830ec20b0e0c27bbbbb⟩

def LowPriceR3B48I22S10P114 : Quote := Quote.make 3 (Fr.frac 11 13) (Fr.frac 23 25) LowPriceR3B48I22S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 621 leaves
def LowPriceR3B48I22S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 801 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000eec08300eef020830ef080b2eea00b8082e020bbc30c203ba082c30c0ba082c0e0c0bbbb038302ec302e0830ec30e0c3bb8203b0c3830ee0c3820bc302e03c20bbb0c383082ec0b082e082c20bb820b082e082c20bb080ec30e0c3b830e0c3b0c3830eeeec20c3b082e0c380b02ec30e0c3bb02c820b2e082c20b820b082ec0b0e082c3b830e0c3b082e0c3830ec20bb082c3820b0eec20cb20c832cbba0380ec20b0c20b83082ee082c3082e0c20bbb820b082c308e0c3ba082c30a0bbc20b0c3830ee082c30e0c3bb083c20b830e0c3bc0e0b0c3830ee083c20bba082c30e03b820b082ec30e0c3b0c3830ee0382c30e0bbb0c82c20b820b082ec20b0e0c3b820f08e0c82f0c3830eec20b0e082c3ba082c20b8308ec20b082e08c23b830e30c382ec20b082e08c3b083c3a0c382c320dbbbbb⟩

def LowPriceR3B48I22S11P114 : Quote := Quote.make 3 (Fr.frac 11 13) (Fr.frac 23 25) LowPriceR3B48I22S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 831 leaves
def LowPriceR3B48I22S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 749 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc02f002f080b030eeeea00bc200bb0c0b80b0383082eec0e0c203bb02c30e80e0c3b0c2830eee082c0e0c3b80e0c3b0c20b80b080eeec302e082c20bb082c0b820c3b082ee080ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20cbbbba0203b800ba00a03bbc20b03c0e03ba082c3082e0c20bbb0c383082ec20b03830ee080ec30e0c3bb80f082e0c38302ef0c3830ec30e0c3b830e082f0c3830eeec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e082c3b0c832ee0c0b80b082ec0b082e082c20bb820b082e082c20bb082c20b820b082eec20b0e082c3b0c832e082c3820b0ec320cbbba0380ec20b0380ee082c0e03bb80e0c3b082c0e03b820b0380eeec3082e0c20bb082c0a03b820b0380eee0c20b83082ec20b0380ee082c30e0c3bbb082c20b830a0c3bc20b082e082c20bb830e0c3b0c2830ee0c3830ec30e0c3bbc20b0e082c3b0c832e082c38320cbc320cbba082c20b83082ec20b0c380ee082c20bb83082e0c3b082c20b8308eec30e0c3b0c3830ee0c382c20bb0c82c20b820b082ee082c20b82308ec20b082e082c21bbbbbbb⟩

def LowPriceR3B48I22S7P114 : Quote := Quote.make 3 (Fr.frac 11 13) (Fr.frac 23 25) LowPriceR3B48I22S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 698 leaves
def LowPriceR3B48I23S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1009 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec0302ef003c0c3bb080cb02eeea080a020bbc03a0c0a020bbb080ec30e02c203bb8302e02c0e03bb03830ec30e0c0bb830e0c20bb082c20b820b080eeeec0b0830ee03830ec30e02c20bbb03c3830e02c3bc20cba0c20b820b080eec20b082e0c3830ec20cbb8203b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeec20b0e082c3b082e082c3820b0ec20bbba082c3082e0c0e03bb8208f082c0e03b8230382eec30c3a02c20bb02c20b820f082ec203b0c3830ee0380ec30e0c3bba082c20b820b082ec30e0c3b0383c30e0ba0c3830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0cbb830e0c3b0c3830ee083c20bb0c3832c20b820b082eec20b0e082c3b082e082c38230ec20bba082c20b823082ec0e03b0c3830ee082c20bb8308e0b08c2380eec30e0c3b083c23a082c20bb0c3830ec20ba08c20b830ec20b0a0c27bbbbb⟩

def LowPriceR3B48I23S10P114 : Quote := Quote.make 3 (Fr.frac 23 25) (Fr.nat 1) LowPriceR3B48I23S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 652 leaves
def LowPriceR3B48I23S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 63 400, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3002ec08300eef08203c0c3bb080b0eeea00b803a020bbc30c03ba082c30c0ba02c0a03bbb038302ec302e0830ec30e0c3bb8203b03830ee03830ec302e0c20bbb0c383082ec0b082e082c20c3bb820b082e082c20bb03830ec30e0c3b830e0c3b0c3830eeeec20c3b0832e0c3820b082ec30e02c3bb0c820bc3a082c20b820c3b082ec20b0e082c0bb830e0c3b0c832e0c3830ec320cbb082c20b820b0eec320cb0e0c832c3bba0380ec20b0c20b83082ee082c3082e0c20bbb80e08f082c308e0c3b82308eec20b083c20ba082c30e0c3bb082c20b820f082ec30e0c3b0c3830ee0382c30e0bba082c30e0c3b820b0382ec30e0c3b083c20ba0c382c30e0bbb0c3832c20b820b082ec20b0e082c3b820b082e08c3b0c3830eec320cb0e082c3ba082c20b8308ec20b082e08c23b830e30c382ec20b0c3a08c3b082c3a0c382c30a0dbbbbb⟩

def LowPriceR3B48I23S11P114 : Quote := Quote.make 3 (Fr.frac 23 25) (Fr.nat 1) LowPriceR3B48I23S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
