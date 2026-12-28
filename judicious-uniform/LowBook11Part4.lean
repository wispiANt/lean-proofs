module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 430 leaves
def LowPriceR10B96I61S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 58971 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba803080e0203bbc200bb0c3820c3b082ee03c0e0c20bb820b0c0e83082ee0380ec20b082e082c20bbbc0b02e082c20bb0832e0c3830ec20cb820b0ca082c20bbc320cbbba8080ec303802ee02c3082e0c20bbb0380ec20b082e082c20bb80e0c3b082c20b820b082eec20b082e082c20bb082e082c20b820b0ec20bb830e0c3b082c20b820b082ee0c3830ec2308e0c3bb082c3820b0ec20b830e0cb0eee8082e020bb0c3082e830380eec0e03b0c3830ee083c20bb0c82c3820b0ee80b082e0c20bb0c3830ec20f0e830e0b0c3831eeeeeee⟩

def LowPriceR10B96I61S7P105 : Quote := Quote.make 10 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR10B96I61S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
