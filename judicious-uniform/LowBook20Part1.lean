module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 348 leaves
def LowPriceR19B80I52S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1937 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00b02ec0830ef02ea80f002e80b00e83080eeec20c0bb0820bc203c0bba082c203b820b0c3830eec30e02c20bb02c20b820b082ee082c20b820b082ec20b082e082c20bbbb080b0ec20cb82082f082e082c20b820b082ef02c3820f0eec0b2082cba820f0c0e0b83082ee020b82f082c30e820b082ec20b082e0c23b082c20b820b082ee83082e03b082c30e823082eec20b082e08c3b0c82e0c82c20bb083ca823082e08f082c2836eeee⟩

def LowPriceR19B80I52S14P108 : Quote := Quote.make 19 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR19B80I52S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 185 leaves
def LowPriceR19B80I52S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 15979 1000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000c0ba00ec20b082e0383082ec32082cbbba800b020b8082e020bbc3082e082c20bb082c820b2e083c20b8308e0c3bc20b20cbba8082c082e0c20bb0382c20b820b082ee80e03b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR19B80I52S7P108 : Quote := Quote.make 19 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR19B80I52S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 385 leaves
def LowPriceR19B80I53S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 246931 10000, Fr.frac 1 512, Fr.frac 253272081 268435456,
    0x3bba800c080ee0c082e0c203bbba8003b0c03a020bb820b0c20b83080eeee8200bb080ec0e0c0bb082c0e0c3b80e03b0c0b83082eee8082e0c203bb0283082ec30e02c20bb082c0e0c3b80e0c3b0c383082eee80b080ee082c30e0c20bbb0c0e80b082ec302e02c203bb082c203b80e0c3b0c38302eee820b03830ee0380ec3082e02c20bbb0c30e820b080eec302e083c203bb082c203b80e0c3b0c38302eee820b03830ee03830ec3082e082c20bbb1c279c71e709c279e9eeeeeeeee⟩

def LowPriceR19B80I53S0P108 : Quote := Quote.make 19 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR19B80I53S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 216 leaves
def LowPriceR19B80I53S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 40251 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x300b02eea8000b8300b83080eeec202c20bb03ca080ec20cb8302e082c20bb02c3820b0eec20b2082cbba80c0b0c20b83082ee082c3082e0c20bbb082c20b830a0c3bc20b0e08c3b8320b082e082c20bbc20b208cba820f0c08e8082ec230e0b082e80e0b08c2836eeeee⟩

def LowPriceR19B80I53S10P108 : Quote := Quote.make 19 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR19B80I53S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 186 leaves
def LowPriceR19B80I53S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 166653 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000c0ba00ec20b0832e038082ec0b2082cbbba803020b8082e020bbc3082e082c20bb082c820b2e082c20b830a0c3bc20b208cbba8082c082e0c20bb0c382c20b820b082ee80e03b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR19B80I53S7P108 : Quote := Quote.make 19 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR19B80I53S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
