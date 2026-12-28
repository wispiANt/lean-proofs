module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 151 leaves
def LowPriceR25B72I39S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 64773 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8000bb038082f080f082eec0b2080b2cba8028082ec203b082c20b820b082ee03820bc20b082e0c23bb0820bc382320cbc3a8082e0383f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR25B72I39S11P110 : Quote := Quote.make 25 (Fr.frac 13 11) (Fr.frac 5 4) LowPriceR25B72I39S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
