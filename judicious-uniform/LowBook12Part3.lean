module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 606 leaves
def LowPriceR11B96I61S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 94567 10000, Fr.frac 1 256, Fr.frac 252226935 268435456,
    0xba80000ee0c00ee0c02e0c203bbbba8003b02c30c0e03ba0c082e0c20bbb8203b082c3082e0c20bb8203b0c20b83082eeee8200bb080ec302e0c203bb0380ec30380ee082c0e03bb830e0c0bb082c0e0c3b8203b0c3830eeee8082e02c0e00bbb0c20b83082ec0b082e0c0e83082ef03830ec30e0c20bb830e0c20bb082c20b820b03830eeee820b03830ee080ec3082e02c203bbb082c20b820b03830eec30e0c3b03820bc30e0c3ba0c20b80b082ec20b03830ee0380ec30e0c0bbbb8203b0c0b83082ee0c383082ec20b082e082c0e0c3bbb082c203b8203b0c3830eec30e0c3b02c20b820b082ee0c20b820b082ec20b03830ee080ec30e0c0bbbb80e0c3b0c20b820b082ee0c0b80b082ec20b080ee080ec30e0c0bbbb082c207b9c30e1c7b02c20b82709ee79eeeeeeee⟩

def LowPriceR11B96I61S0P105 : Quote := Quote.make 11 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR11B96I61S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 409 leaves
def LowPriceR11B96I61S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 9301 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc002ec202cbba8002e002e0203bbb08203bc30e080ec20c3bb8082e0c20bb080ec0f02e830e0c20bb02c0b820b082eee082c0e03b820b0c0b83082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c23bbbc0b20832c0bb02e0c3820f0ec20b8320cb0a0c832c23bc20bba80f030380ee800e8082eec20b0c23830ee082c30e03bb082c20b82308ec20b0e0c3b830e0c3b0c82ee082c20b8308ec20b082e08c3bb082c3820b2c38320cb0ee8302380ee023b082c328308ec20b0e820b086eeeee⟩

def LowPriceR11B96I61S10P105 : Quote := Quote.make 11 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR11B96I61S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 382 leaves
def LowPriceR11B96I61S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 34249 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800200bbc00bb0c38203b082ee0c0e0c0bb8303c203ba082c3082e02c20bbbc0b02e082c20bb0832e03830ec20cb830e082f0c832ec320cbbba802c080ee0c0e03bb080ec20b082e082c20bb80e03b082c20b820b082eec20b082e082c20bb0ca082c20b820b082ec20bb80e03b082c20b823082ee0380ec308e0c3bb082c3820b0ec20b830e0cb08eee802e020bb0c30e83082ec0e0b0c3830ee083c20bb0c82c3820b0ee83082e0c23b0c3830ec20f0e80e0b0c3831eeeeeee⟩

def LowPriceR11B96I61S7P105 : Quote := Quote.make 11 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR11B96I61S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
