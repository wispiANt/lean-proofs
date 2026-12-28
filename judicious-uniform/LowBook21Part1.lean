module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 345 leaves
def LowPriceR20B80I52S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1263 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00b02ec0830ef02ea80f002e80b00e83082eec200bb0820bc20c0bba02c20b820b03830eec0e0c20bb02c20b820b082ee082c20b820b082ec20b082e082c20bbbb080b0ec20cb82082f082e082c20b820b082ef082c382082f0eec0b2082cba820f0c20b8082ee020b82f082c0e823082ec20b082e0c23b082c20b820b082ee83082e03b082c30e823082eec20b082e082c23b08c832e0c82c20bb083ca823082e08f0c82c28236eeee⟩

def LowPriceR20B80I52S14P108 : Quote := Quote.make 20 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR20B80I52S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 179 leaves
def LowPriceR20B80I52S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 6813 400, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000c0ba02c20b0ca038082ec0b2082cbbba80300b8082e020bbc3082e02c20bb082c820b2e082c20b830a0c3bc20b20cbba8082c082e0c20bb0382c20b820b082ee80e03b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR20B80I52S7P108 : Quote := Quote.make 20 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR20B80I52S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 374 leaves
def LowPriceR20B80I53S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 132099 5000, Fr.frac 1 512, Fr.frac 126256109 134217728,
    0x3bba800c080ee0c02e0c203bbba800b0c03a020bb820b0c20b83080eeee8200bb080ec0e0c0bb082c0e0c3b8203b0c383082eee8082e0c203bb0283082ec30e0c20bb082c20c3b80e0c3b0c38302eee80b080ee082c0e0c20bbb0c0e80b082ec302e02c20bb082c203b80e0c3b0c38302eee820b03830ee080ec3082e02c20bbb0c30e820b082ec302e083c203bb082c203b80e0c3b0c38302eee820b03830ee03830ec3082e082c20bbb1c279c71e709c279e9eeeeeeeee⟩

def LowPriceR20B80I53S0P108 : Quote := Quote.make 20 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR20B80I53S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 212 leaves
def LowPriceR20B80I53S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 21277 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x300b02eea8000b8300b83082eec202c20bb02ca080ec20cb8302e02c20bb02c3820b0eec20b2082cbba803020b83082ee082c3082e0c20bbb082c20b830a0c3bc20b0e082c3b830e0b082e082c20bbc20b208cba80f0c08e8082ec230e0b082e80e0b08c2836eeeee⟩

def LowPriceR20B80I53S10P108 : Quote := Quote.make 20 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR20B80I53S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 185 leaves
def LowPriceR20B80I53S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 7103 400, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000c0ba02c20b03ca038082ec0b2082cbbba8000b8082e020bbc3082e082c20bb082c820b2e082c20b830a0c23bc20b208cbba8082c082e0c20bb0c3830ec20b820b082ee80e03b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR20B80I53S7P108 : Quote := Quote.make 20 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR20B80I53S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
