module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 560 leaves
def LowPriceR15B96I64S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 11028 625, Fr.frac 1 512, Fr.frac 256254971 268435456,
    0x200200e0203bbba0c0300b83080eee80b0c30380ee80b0c30e83082eeee0380e020bbc0e00bb082c3082e0c0e03bb80e03b082c0e03b820b0c3830eeee0c203b83080ee082c0e0c20bbbc3082e02c203bb0380ec30e0c20bb830e0c0bb02c20b820b03830eeee0820bc30e0c0bb820b038302ee0380ec3082e082c203bbbc0b082e082c0e0c3bb03830ec30e0c3b830e0c0bb0c20b820b080eeee03820bc30e03c20bb8203b0c0b83082ee0c38302ec20b082e082c0e03bbbc0b082e080ec0e0c3bb0830ec30e0c3b830e0c0bb0c0b820b080eeee0c3820bc30e03c20bb80e0c3b0c0b80b082ee0c0b83082ec20b082e082c0e0c3bbbc20b082e080ec30e0c3bb0830ec30e0c3b830e0c0bb0c0b820b082eee7bbbbbbba⟩

def LowPriceR15B96I64S0P106 : Quote := Quote.make 15 (Fr.nat 2) (Fr.frac 65 31) LowPriceR15B96I64S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 266 leaves
def LowPriceR15B96I64S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 60417 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea003080b082ee038080eec200bb0832e02c20b820b082ec20b2082cbbba00bc200bb0082e802802eec203b0c832e03830ec320cbb082c820b2e83020b808ee082c0e03bb082c32820b082ec232820b082e08c3b082eee0203b8082e023bc20b0380ee082c20bb0c3832c20b820b082ee083c20b80e0bc20b082e083c20dbbbbbba⟩

def LowPriceR15B96I64S7P106 : Quote := Quote.make 15 (Fr.nat 2) (Fr.frac 65 31) LowPriceR15B96I64S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
