module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 107 leaves
def LowPriceR27B64I34S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4561 1000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2a802020bb08082f082ec202cba8002e8020b808eec20b082e0820bc20bb0820bca80382e03823f082c20b830ec32820f09eeeee⟩

def LowPriceR27B64I34S12P114 : Quote := Quote.make 27 (Fr.frac 17 15) (Fr.frac 35 29) LowPriceR27B64I34S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 153 leaves
def LowPriceR27B64I34S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1807 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c2a8308082ec0a082c202c0bbb0802f0ec0ba83020b8082ee00e0b80e3f03802ec2082f082e8082e023b082c20b820b082eec20b02e0820bc23b0a8208f0c2382e0383f0c82c28236eeee⟩

def LowPriceR27B64I34S14P114 : Quote := Quote.make 27 (Fr.frac 17 15) (Fr.frac 35 29) LowPriceR27B64I34S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 95 leaves
def LowPriceR27B64I35S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 104017 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80002ec3208302ec20bba80082e020bb080bc20b82308e0c3bc20ba830280ec20b082e80e08f0c2831eeeeee⟩

def LowPriceR27B64I35S10P114 : Quote := Quote.make 27 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR27B64I35S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 102 leaves
def LowPriceR27B64I35S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 72383 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea803083080eec320832cba8080ec20b0380ee082c0e03bb083c8320bc20ba80e083f0c2808ec20b0e8208f0c836eeeee⟩

def LowPriceR27B64I35S11P114 : Quote := Quote.make 27 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR27B64I35S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 110 leaves
def LowPriceR27B64I35S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 22989 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ea802020bb082082f082ec2082cba8002e802808eec203b0832e0382c320bb0820bca80382e03823f082c2830ec232820f09eeeee⟩

def LowPriceR27B64I35S12P114 : Quote := Quote.make 27 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR27B64I35S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 153 leaves
def LowPriceR27B64I35S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2873 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c2a8308082ec0a082c202c20bbb08082f02ec20ba83020b8082ee00e0b823f028082ec20b082e8082e03b082c2820b082eec20b082e082c20bb0ca8208f0c2382e0383f0c82c28236eeee⟩

def LowPriceR27B64I35S14P114 : Quote := Quote.make 27 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR27B64I35S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 95 leaves
def LowPriceR27B64I36S0P114Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 56871 2000, Fr.frac 1 256, Fr.frac 118360921 134217728,
    0xa8000ba80080ee802f0c3080ee82080ef02c0e0c0bb80e0c203bb02c0e0c0bb80e0c203bb02c0e1c7b9eeeeeeee⟩

def LowPriceR27B64I36S0P114 : Quote := Quote.make 27 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR27B64I36S0P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 101 leaves
def LowPriceR27B64I36S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 106463 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80002ec208302ef0832ea80082e020bb0820bc20b820b082e0c3bc320cba830280ec20b082e80e08f08c2831eeeeee⟩

def LowPriceR27B64I36S10P114 : Quote := Quote.make 27 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR27B64I36S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 109 leaves
def LowPriceR27B64I36S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 73497 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea803083080eec2080b2f02ea8080ec20b038082ee082c08e03bb0820bc38320cbc20ba80e08f0c2808ec20b0e820f0c836eeeee⟩

def LowPriceR27B64I36S11P114 : Quote := Quote.make 27 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR27B64I36S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 112 leaves
def LowPriceR27B64I36S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 9259 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ea802020bb082082f0830eec082f2a8002e80280eec203b0c830ee0382c30e0bb0c820bca8082e0383f082c2830ec232820f09eeeee⟩

def LowPriceR27B64I36S12P114 : Quote := Quote.make 27 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR27B64I36S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 153 leaves
def LowPriceR27B64I36S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 14253 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c2a8308082ec0a080ec0e02c20bbb082082f02ec2a83020b8082ee020b823f028082ec20b082e8082e03b082c2820b082eec20b082e082c20bb0ca8208f0c2382e038f08c82c28236eeee⟩

def LowPriceR27B64I36S14P114 : Quote := Quote.make 27 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR27B64I36S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 74 leaves
def LowPriceR27B64I36S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 12746 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0x80f082eea800c20b082e083c20bba8030c3830ee802f02c30e820f0c383086eeeeeee⟩

def LowPriceR27B64I36S7P114 : Quote := Quote.make 27 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR27B64I36S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 101 leaves
def LowPriceR27B64I37S0P114Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 59931 2000, Fr.frac 1 256, Fr.frac 235544525 268435456,
    0xea80003ba80080ee802f0c3080ee82080ef02c0a0c0bb80e0c203bb082c0e0c0bb80e02c203bb082c0e1c7b9eeeeeeee⟩

def LowPriceR27B64I37S0P114 : Quote := Quote.make 27 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR27B64I37S0P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 108 leaves
def LowPriceR27B64I37S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 108921 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80002ec2080b082ef080f2ea80082e020bb0820bc20b820b082e08c23bc320cba802808ec320b082e80e08f08c28309eeeeee⟩

def LowPriceR27B64I37S10P114 : Quote := Quote.make 27 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR27B64I37S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 114 leaves
def LowPriceR27B64I37S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 37281 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8030830802eec2080b0ef02ea8080ec0b00b8082ee082c082e03bb0820bc3820b20cbc20ba80e08f0c2808ec20b0e820f0c836eeeee⟩

def LowPriceR27B64I37S11P114 : Quote := Quote.make 27 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR27B64I37S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 119 leaves
def LowPriceR27B64I37S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 23279 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ea802020bb00b82082f0830eec2082f2a8002e80280eec203b0c3820b0ee0382c30e0cbb0c820bc3a8082e082f082c2830ec232820f09eeeee⟩

def LowPriceR27B64I37S12P114 : Quote := Quote.make 27 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR27B64I37S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 159 leaves
def LowPriceR27B64I37S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 14121 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c0b2a8308080eec0a080ec02e082c20bbb082082f082ec0f2a83020b8082ee020b823f02802ec20b082e80e03b082c2820b082eec20b082e082c20bb083ca8208f0c2382e08f08c82c28236eeee⟩

def LowPriceR27B64I37S14P114 : Quote := Quote.make 27 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR27B64I37S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 77 leaves
def LowPriceR27B64I37S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 106241 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x80f082eea800c20b082e083c20bba800b0c23830ee8082f02c30e820f0c383086eeeeeee⟩

def LowPriceR27B64I37S7P114 : Quote := Quote.make 27 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR27B64I37S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 112 leaves
def LowPriceR27B64I38S0P114Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 316347 10000, Fr.frac 1 256, Fr.frac 117139807 134217728,
    0xea800203ba800802ee802f0c0f0830ee8200bb02c03a0c20bb80e0c203bb082c0e0c20bb8302e02c203bb081ec30e1c27b9eeeeeeee⟩

def LowPriceR27B64I38S0P114 : Quote := Quote.make 27 (Fr.frac 19 13) (Fr.frac 39 25) LowPriceR27B64I38S0P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 112 leaves
def LowPriceR27B64I38S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 11139 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80002ec20380b082ef080f2ea80082e020bb0820bc20b820b082e08c23bc20b20cba802808ec30e0b082e80e08f08c28309eeeeee⟩

def LowPriceR27B64I38S10P114 : Quote := Quote.make 27 (Fr.frac 19 13) (Fr.frac 39 25) LowPriceR27B64I38S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 118 leaves
def LowPriceR27B64I38S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 75581 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea800830802eec20820b02ef02ea8082c0b020b8082ee082c082e03bb0820bc20b820b0e0cbc20ba80e08f0c2808ec20b0e820f0c836eeeee⟩

def LowPriceR27B64I38S11P114 : Quote := Quote.make 27 (Fr.frac 19 13) (Fr.frac 39 25) LowPriceR27B64I38S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 135 leaves
def LowPriceR27B64I38S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 46767 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb02ea802020bb00b82082f080f02eec20832f0ea8002e80280eec203b02c20b820b082ee0382c2308e0cbb083c820bc3a8082e08f082c28308ec20b2820f09eeeee⟩

def LowPriceR27B64I38S12P114 : Quote := Quote.make 27 (Fr.frac 19 13) (Fr.frac 39 25) LowPriceR27B64I38S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 161 leaves
def LowPriceR27B64I38S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 13969 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c0b02ea83028082ec0a080ec02e082c20bbb0c382082f082ec02f2a8300b808ee020b823f0280ec20b080ee80e0b082c2820b082eec20cb082e082c20bb083ca820f02382e08f08c282c28236eeee⟩

def LowPriceR27B64I38S14P114 : Quote := Quote.make 27 (Fr.frac 19 13) (Fr.frac 39 25) LowPriceR27B64I38S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 83 leaves
def LowPriceR27B64I38S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 110773 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x80f082eea800c20b082e0820bc20bba800b0c20b830ee8082f082c0f02e820b0c383086eeeeeee⟩

def LowPriceR27B64I38S7P114 : Quote := Quote.make 27 (Fr.frac 19 13) (Fr.frac 39 25) LowPriceR27B64I38S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 117 leaves
def LowPriceR27B64I39S0P114Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 83689 2500, Fr.frac 1 256, Fr.frac 232916979 268435456,
    0xea800203ba8002802ee802f0c0f038302ee8200bb082c03a0c203bb80e0c203bb080ec302e02c203bb8302e02c203bb09c302e79eeeeeeee⟩

def LowPriceR27B64I39S0P114 : Quote := Quote.make 27 (Fr.frac 39 25) (Fr.frac 5 3) LowPriceR27B64I39S0P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 113 leaves
def LowPriceR27B64I39S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 113869 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80002ec200b80b082ef0802f2ea80082e020bb082c20b820b0a082c20bbc20b208cba802808ec30e0b082e80e08f08c28309eeeeee⟩

def LowPriceR27B64I39S10P114 : Quote := Quote.make 27 (Fr.frac 39 25) (Fr.frac 5 3) LowPriceR27B64I39S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 118 leaves
def LowPriceR27B64I39S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 15309 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8003830802eec20c820b082ef082ea802c0b028082ee082c082e023bb082c20b820b0a08cbc20ba820f0c2808ec20b08e820f0c836eeeee⟩

def LowPriceR27B64I39S11P114 : Quote := Quote.make 27 (Fr.frac 39 25) (Fr.frac 5 3) LowPriceR27B64I39S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 141 leaves
def LowPriceR27B64I39S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 46917 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb02ea802020bb00b82082f080b082eec2080b2f02ea800e80282ec0e03b082c2820b082ee0382c20b082e0c3bb082c8320bc23a8082e08f082c28308ec20b2820f09eeeee⟩

def LowPriceR27B64I39S12P114 : Quote := Quote.make 27 (Fr.frac 39 25) (Fr.frac 5 3) LowPriceR27B64I39S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 172 leaves
def LowPriceR27B64I39S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3449 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0x302c0b02ea83028082ec30a080ec3082e082c20bbb02c0b82082f0832ec082f2a800b80ee020b823f0280ec20b0380ee80e0b082c2823082eec30e0c3b082e0c82c20bb0823ca82302382e08f08c282c328236eeee⟩

def LowPriceR27B64I39S14P114 : Quote := Quote.make 27 (Fr.frac 39 25) (Fr.frac 5 3) LowPriceR27B64I39S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 87 leaves
def LowPriceR27B64I39S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 231219 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x80f0832eea800c20b082e082c20bba8020b082c283082ee8082f082c20f082e820b0c383086eeeeeee⟩

def LowPriceR27B64I39S7P114 : Quote := Quote.make 27 (Fr.frac 39 25) (Fr.frac 5 3) LowPriceR27B64I39S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 127 leaves
def LowPriceR27B64I40S0P114Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 355317 10000, Fr.frac 1 256, Fr.frac 57861217 67108864,
    0xea800203ba8000e8082ee802f0c0b0383082ee8200bb082c202f0c38302ee802e0c203bb080ec3082e082c203bb8302e02c203bb09c3082e79eeeeeeee⟩

def LowPriceR27B64I40S0P114 : Quote := Quote.make 27 (Fr.frac 5 3) (Fr.frac 41 23) LowPriceR27B64I40S0P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 117 leaves
def LowPriceR27B64I40S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 23273 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80002ec200b80b082ef082082f2ea80082e020bb082c20b820b0a082c20bbc20b2082cba802808ec308e0b082e80e08f08c28309eeeeee⟩

def LowPriceR27B64I40S10P114 : Quote := Quote.make 27 (Fr.frac 5 3) (Fr.frac 41 23) LowPriceR27B64I40S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 123 leaves
def LowPriceR27B64I40S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 77451 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8000b830802eec202c3820b082ef0832ea802c3028082ee082c082e023bb082c20b820b0a08c3bc20ba820f028082ec320b08e820f0c286eeeee⟩

def LowPriceR27B64I40S11P114 : Quote := Quote.make 27 (Fr.frac 5 3) (Fr.frac 41 23) LowPriceR27B64I40S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 145 leaves
def LowPriceR27B64I40S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 23503 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb02ea802020bb00b82082f0380b082eec20c820b2f02ea800e8082ec0e03b082c2820b082ee0382c20b082e0c3bb082c382320bc20ba8082e08f082c2808ec20b0e82309eeeee⟩

def LowPriceR27B64I40S12P114 : Quote := Quote.make 27 (Fr.frac 5 3) (Fr.frac 41 23) LowPriceR27B64I40S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 95 leaves
def LowPriceR27B64I40S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 241651 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3802f0832eea8003c20b0832e082c320cbba8020b082c2820b082ee8082f082c20b082e820b0c283086eeeeeee⟩

def LowPriceR27B64I40S7P114 : Quote := Quote.make 27 (Fr.frac 5 3) (Fr.frac 41 23) LowPriceR27B64I40S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 127 leaves
def LowPriceR27B64I41S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 78303 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8000b830802eec202c0b820b082ef0832ea802c3028082ee0c082e023bb082c20b820b0a082c23bc320ba820f00e8082ec320b082e820f0c286eeeee⟩

def LowPriceR27B64I41S11P114 : Quote := Quote.make 27 (Fr.frac 41 23) (Fr.frac 21 11) LowPriceR27B64I41S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 153 leaves
def LowPriceR27B64I41S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 47029 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb02ea802020bb00b82082f00b820b082eec202c820b0ef082ea800e8082ec203b082c2820b082ee0382c20b082e0c23bb082c23820b20cbc20ba8082e08f082c2808ec20b0e82309eeeee⟩

def LowPriceR27B64I41S12P114 : Quote := Quote.make 27 (Fr.frac 41 23) (Fr.frac 21 11) LowPriceR27B64I41S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 200 leaves
def LowPriceR27B64I41S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1673 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c0b02ea83028082ec0b00ba080ec3082e082c203bbb02c0b80e028302ef0c820b0eec2082f0ea80380ee023823f082c20b0380ee820b082c283082eec20b082e08c20bb082c28230ee0c382c320bb0820bc3a8230382e08f08c282c2328236eeee⟩

def LowPriceR27B64I41S14P114 : Quote := Quote.make 27 (Fr.frac 41 23) (Fr.frac 21 11) LowPriceR27B64I41S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 212 leaves
def LowPriceR27B64I42S0P114Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 202669 5000, Fr.frac 1 512, Fr.frac 123727441 134217728,
    0xea800200bba8000e830280eee80b02c203b0c20b80b080eee80e020bb080ec20c3b0c0b80b0830eee802e02c203bb02802ec0e0c3b0c0b820b0830eee83082e082c0e0c0bbb038302ec0e082f0c0b820f0830eee80b082e082c0e0c0bbb079c2709e79eeeeeeeee⟩

def LowPriceR27B64I42S0P114 : Quote := Quote.make 27 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR27B64I42S0P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 128 leaves
def LowPriceR27B64I42S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 60723 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2eea80002ec0e020b80b082ef0c82082f2ea80082e020bb082c20c3b820b0a082c20bbc20b2082cba802808ec23082e03b0c82e80e0b082c28309eeeeee⟩

def LowPriceR27B64I42S10P114 : Quote := Quote.make 27 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR27B64I42S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 130 leaves
def LowPriceR27B64I42S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4943 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x32ea8000b808082eec0e02c20b820b082ef080f2ea80c3028082ee0c082e023bb082c20b820b0a082c23bc320cba82300e8082ec320b082e820b0c286eeeee⟩

def LowPriceR27B64I42S11P114 : Quote := Quote.make 27 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR27B64I42S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 160 leaves
def LowPriceR27B64I42S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 46983 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb032ea802020bb020b82082f0c0b820b082eec3202c3820b082ef082ea8028082ec203b082c2820b082ee082c20b082e0c23bb082c20b820b0a08cbc20ba8082e08f08c2808ec20b0e82309eeeee⟩

def LowPriceR27B64I42S12P114 : Quote := Quote.make 27 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR27B64I42S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 107 leaves
def LowPriceR27B64I42S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 265589 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x280000b802f0832eea8000bc20b0c80b2e0380ec20b20cbba80203b082c32820b082ee80b080ec20b082e80e0b0c283086eeeeeee⟩

def LowPriceR27B64I42S7P114 : Quote := Quote.make 27 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR27B64I42S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
