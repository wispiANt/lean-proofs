module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 176 leaves
def LowPriceR21B80I52S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 180827 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000c0ba02c20b0ca038082ec0b2082cbbba8000b802e020bbc3082e0c20bb082c820b2e082c20b830a0c3bc20b208cbba802c082e0c20bb0382c20b820b082ee80e03b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR21B80I52S7P108 : Quote := Quote.make 21 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR21B80I52S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 364 leaves
def LowPriceR21B80I53S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 70413 2500, Fr.frac 1 512, Fr.frac 62938659 67108864,
    0x3bba800080ee0c02e0c203bbba800b0c03a020bb820b0c20b83080eeee8203b080ec0e0c0bb082c0e0c3b8203b0c383082eee802e0c203bb0283082ec30e0c20bb082c203b820c3b0c38302eee80b080ee082c0e0c20bbb0c0e80b082ec30e02c20bb082c203b80e0c3b0c38302eee820b0380ee080ec302e02c20bbb0c30e820b082ec302e03c20bb082c203b80e0c3b0c38302eee820b03830ee03830ec3082e082c20bbb1c279c71e709c279e9eeeeeeeee⟩

def LowPriceR21B80I53S0P108 : Quote := Quote.make 21 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR21B80I53S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 208 leaves
def LowPriceR21B80I53S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 44811 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xb02eea8000b8038082eec202c20bb02ca082c20cb802e0c20bb02c3820b02eec20b2082cbba80020b8082ee0c3082e0c20bbb082c20b830a0c20bbc20b082e082c3b830e0b0c82e082c20bbc20b2083cba83008e8082ec2308e0cb082e80e0b08c2836eeeee⟩

def LowPriceR21B80I53S10P108 : Quote := Quote.make 21 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR21B80I53S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 184 leaves
def LowPriceR21B80I53S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 188459 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000c0ba02c0b03ca038082ec0b2082cbbba8000b8082e020bbc3082e02c20bb082c820b2e082c20b830a0c20bbc20b2082cbba802c082e0c20bb0c3830ec20b820b082ee80e03b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR21B80I53S7P108 : Quote := Quote.make 21 (Fr.frac 53 27) (Fr.frac 27 13) LowPriceR21B80I53S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
