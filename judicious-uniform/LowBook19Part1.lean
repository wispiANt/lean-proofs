module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 219 leaves
def LowPriceR18B80I51S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1999 400, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00b2ea800a0203bb02c20c0bb802e020b8082ef082c20b80e082f0c380f0eeec202cb0a082c0b8320cb082ec20bba80082e80280eec3082e0c20bb082c320b820b082ee0c20b80ec20b082e08c3bb0c820bc2382320bc20ba8082e08f082c28308ec20b0e820b086eeeee⟩

def LowPriceR18B80I51S11P108 : Quote := Quote.make 18 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR18B80I51S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 243 leaves
def LowPriceR18B80I51S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 31163 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec00ef032ea8000ba02c3080ee082c02e0c20bbbb08302ec202c0bb82082f082e082c20b820b082ef082c20b830e082f082eec20b20c820b2cba820f082c20b0c20b83082ee820b0c0e83082eec20b082e082c20bb082c20b820b08ee08c2380ec230e0bb0c820bc3a830382e08f08c282c3282309eeeee⟩

def LowPriceR18B80I51S12P108 : Quote := Quote.make 18 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR18B80I51S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 341 leaves
def LowPriceR18B80I51S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9427 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00b02ec02f02ea8208f0c302e820b0c02e820b0280eeec20c20bb0820bc20c0bba082c20c3b8203b0c20b83082eec302e082c20bb02c0b820b082ee082c20b820b082ec20b082e082c20bbbb0830ec20b82082f02e082c0b820b0ef0c832ec32082cba820f082c0e03b83082ee020b82f082c308e820b082ec20b082e0c23b082c20b82308ee83082e03b082c282308eec20b0e0cb082e082c23b08ca823082e08f082c2836eeee⟩

def LowPriceR18B80I51S14P108 : Quote := Quote.make 18 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR18B80I51S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 183 leaves
def LowPriceR18B80I51S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 35823 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea80003c0ba00ec20b082e0383082ec3202cbbba800b020b8082e020bbc3082e082c20bb082c820b2e083c20b830e03bc320cbba80f080ec082e0c20bb082c20b820b082ee80e03b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR18B80I51S7P108 : Quote := Quote.make 18 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR18B80I51S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 208 leaves
def LowPriceR18B80I52S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 37223 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xf00b02eea8000b80f00b80f080eeec202c0bb0ca080ec20b8302e082c20bb0c832ec0b2082cbba802c20b02c20b820b082ee082c20b082e0c20bbb083c20b830e0cbc320cb820b082e082c23bc2320cba80e08f08c30e83082ec320b082e80e0b0c2836eeeee⟩

def LowPriceR18B80I52S10P108 : Quote := Quote.make 18 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR18B80I52S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 232 leaves
def LowPriceR18B80I52S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 403 80, Fr.frac 54039747 268435456, Fr.nat 0,
    0xef00b2ea800a0203bb02c20c0bb802e00b8082ef082c20c3b80e082f0c3820f082eeec202c3b0a082c20b8320cb082ec20bba80082e80280eec3082e0c20bb0382c30e0cb820b082ee0c20b80ec20b082e08c23bb0c820bc20b82320cbc20ba8082e08f082c28308ec20b0e820b086eeeee⟩

def LowPriceR18B80I52S11P108 : Quote := Quote.make 18 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR18B80I52S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 250 leaves
def LowPriceR18B80I52S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 31091 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec002ef00b2ea8000ba02c3080ee02c0e020bbbb08302ec202c0bb82082f080ee082c20b820b082ef0830ec20b830e082f0c832eec20cb2082c820b2c3ba820f082c20b0c20b808ee8230c0e8082eec20b082e082c20bb082c20b820b082ee08c20b80ec230e0bb08c820bc3a830382e08f08c282c3282309eeeee⟩

def LowPriceR18B80I52S12P108 : Quote := Quote.make 18 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR18B80I52S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 188 leaves
def LowPriceR18B80I52S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 74617 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea80003c0ba00ec20b082e0383082ec32082cbbba800b0203b8082e020bbc0b082e082c20bb082c820b2e083c20b830e0c3bc2320cbba83080ec3082e0c20bb082c20b820b082ee80e03b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR18B80I52S7P108 : Quote := Quote.make 18 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR18B80I52S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 411 leaves
def LowPriceR18B80I53S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 45931 2000, Fr.frac 1 512, Fr.frac 31754279 33554432,
    0x3bba800c0380ee03c082e0c203bbba80203b02c082e0c20bb8203b0c20b80b080eeee8200bb080ec0e0c20bb082c0e0c3b80e0c3b0c0b80b082eee8082e02c0e03bb00e83082ec302e02c20bb082c0e0c3b80e0c3b0c383082eee820b080ee082c302e0c20bbb0c30e820b082ec302e083c203bb082c20c3b80e0c3b0c38302eee820b03830ee0380ec3082e082c20bbb02c20b820b080eec302e0c28302ef082c20c3b80e0c3b0c38302eee820b0c38302ee03830ec0b082e082c203bbb1c279c2709c27a79eeeeeeeee⟩

def LowPriceR18B80I53S0P108 : Quote := Quote.make 18 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR18B80I53S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 225 leaves
def LowPriceR18B80I53S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 15161 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xf00b02eea8000b80f00b80f080eeec202c20bb03ca080ec20cb8302e082c20bb02c820b0eec20b2082cbba802c20b02c203b820b0382ee082c20b082e0c20bbb083c20b830e0c3bc20b0e0cb820b082e082c23bc20b20cba80e08f08c30e83082ec230e0b082e80e0b0c2836eeeee⟩

def LowPriceR18B80I53S10P108 : Quote := Quote.make 18 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR18B80I53S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 195 leaves
def LowPriceR18B80I53S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 77857 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea80003c0ba00ec20b082e00b83082ec0b2082cbbba800b0203b8082e020bbc0b082e082c20bb082c820b2e083c20b83082e0c3bc20b20cbba8080ec3082e0c20bb0c382c20b820b082ee802e03b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR18B80I53S7P108 : Quote := Quote.make 18 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR18B80I53S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
