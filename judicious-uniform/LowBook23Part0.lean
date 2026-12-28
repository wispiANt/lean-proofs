module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 183 leaves
def LowPriceR23B72I46S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3261 500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00b2ea8003b00b82082f0c20b82082f080eeec20cb0a082c20b820cb082ec20bba8028082ec20b082c20b820b082ee082c20b082e08c20bbb0c3820bc20b820b08e08cbc20ba808e08f082c0e8308ec20b0e820b0c86eeeee⟩

def LowPriceR23B72I46S11P110 : Quote := Quote.make 23 (Fr.frac 23 13) (Fr.frac 47 25) LowPriceR23B72I46S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
