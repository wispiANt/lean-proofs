module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 104 leaves
def LowPriceR29B64I34S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 11997 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2a80200bb08082f082ec02f2a8002e80280eec20b0832e0382c320bb0820bca80382e023823f082c28308ec232820f09eeeee⟩

def LowPriceR29B64I34S12P114 : Quote := Quote.make 29 (Fr.frac 17 15) (Fr.frac 35 29) LowPriceR29B64I34S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 151 leaves
def LowPriceR29B64I34S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3 2, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c2a808082ec0a082c202c0bbb0802f02ec2a800b8082ee00e0b80e3f080ec20b082e8082e023b082c2820b082eec20b082e082c20bb0ca80e082f08c2382e023823f08c82c28236eeee⟩

def LowPriceR29B64I34S14P114 : Quote := Quote.make 29 (Fr.frac 17 15) (Fr.frac 35 29) LowPriceR29B64I34S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 105 leaves
def LowPriceR29B64I35S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 76767 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8008082ec20832f02ea8082c0b03802ee082c08e03bb0820bc382320cbc20ba80e08f0c2808ec20b0e80e08f0c836eeeee⟩

def LowPriceR29B64I35S11P114 : Quote := Quote.make 29 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR29B64I35S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 109 leaves
def LowPriceR29B64I35S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3024 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ea80200bb08082f082ec082f2a8002e80280eec20b0830ee0382c30e0cbb0820bca80382e03823f082c28308ec232820f09eeeee⟩

def LowPriceR29B64I35S12P114 : Quote := Quote.make 29 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR29B64I35S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 148 leaves
def LowPriceR29B64I35S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 14913 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c2a808082ec0a082c202c20bbb08082f02ec2a800b8082ee00e0b823f080ec20b082e8082e03b082c2820b082eec20b082e082c20bb0ca8208f08c2382e02383f08c82c28236eeee⟩

def LowPriceR29B64I35S14P114 : Quote := Quote.make 29 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR29B64I35S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 87 leaves
def LowPriceR29B64I36S0P114Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 78023 2500, Fr.frac 1 256, Fr.frac 234540311 268435456,
    0x8000ba8000ee802f0300ee82080ef02c20c0bb80e0c0bb02c0e0c0bb80e0c203bb02c0e1c7b9eeeeeeee⟩

def LowPriceR29B64I36S0P114 : Quote := Quote.make 29 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR29B64I36S0P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 102 leaves
def LowPriceR29B64I36S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 28443 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80002ec208302ef0832ea80082e020bb082c20b820b0a08c23bc320cba802808ec30e0b082e80e08f08c28309eeeeee⟩

def LowPriceR29B64I36S10P114 : Quote := Quote.make 29 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR29B64I36S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 108 leaves
def LowPriceR29B64I36S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 19489 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8008080eec2080b2f02ea802c0b028082ee082c082e03bb082c3820b20cbc20ba80e08f0c28082ec20b0e80e08f0c836eeeee⟩

def LowPriceR29B64I36S11P114 : Quote := Quote.make 29 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR29B64I36S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 114 leaves
def LowPriceR29B64I36S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 48727 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ea80200bb08082f0830eec082f2a800e80280eec203b0c2830ee0382c30e0cbb0c820bc3a8082e0383f082c28308ec20b2820f09eeeee⟩

def LowPriceR29B64I36S12P114 : Quote := Quote.make 29 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR29B64I36S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 150 leaves
def LowPriceR29B64I36S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 14807 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c2a808082ec0a082c202c20bbb082082f082ec32a800b8082ee020b823f080ec20b082e80e03b082c2820b082eec20b082e082c20bb083ca8208f08c2382e0383f08c282c28236eeee⟩

def LowPriceR29B64I36S14P114 : Quote := Quote.make 29 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR29B64I36S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 72 leaves
def LowPriceR29B64I36S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 110787 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x83082eea800c0b082e082c20bba8030c2830ee802f02c30e820f0c383086eeeeeee⟩

def LowPriceR29B64I36S7P114 : Quote := Quote.make 29 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR29B64I36S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 93 leaves
def LowPriceR29B64I37S0P114Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 328901 10000, Fr.frac 1 256, Fr.frac 233290783 268435456,
    0x28000ba80080ee802f03080ee82080ef02c0a0c0bb80e0c20bb02c0e0c0bb80e0c203bb082c0e1c7b9eeeeeeee⟩

def LowPriceR29B64I37S0P114 : Quote := Quote.make 29 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR29B64I37S0P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 107 leaves
def LowPriceR29B64I37S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 7274 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80002ec2083082ef080f2ea80082e020bb082c20b820b0a08c20bbc20b20cba802808ec30e0b082e80e08f08c28309eeeeee⟩

def LowPriceR29B64I37S10P114 : Quote := Quote.make 29 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR29B64I37S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 111 leaves
def LowPriceR29B64I37S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 79091 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8008080eec2080b0ef02ea802c3028082ee082c082e03bb082c20b820b0a08cbc20ba8208f0c28082ec20b0e80e08f0c836eeeee⟩

def LowPriceR29B64I37S11P114 : Quote := Quote.make 29 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR29B64I37S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 125 leaves
def LowPriceR29B64I37S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 9803 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ea80200bb0382082f08302eec2082f2a800e80280eec203b0c2820b082ee0382c2308e0c3bb02c820bc3a8082e083f082c28308ec20b2820f09eeeee⟩

def LowPriceR29B64I37S12P114 : Quote := Quote.make 29 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR29B64I37S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 159 leaves
def LowPriceR29B64I37S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 14681 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c0b02ea808082ec0a082c02e02c20bbb082082f082ec02f2a800b8082ee020b823f080ec20b082e80e03b082c2820b082eec20b082e082c20bb0823ca8208f0c2382e038f082c282c328236eeee⟩

def LowPriceR29B64I37S14P114 : Quote := Quote.make 29 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR29B64I37S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 76 leaves
def LowPriceR29B64I37S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 230803 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x80f082eea800c20b082e082c20bba800b0c2830ee802f02c302e820f0c383086eeeeeee⟩

def LowPriceR29B64I37S7P114 : Quote := Quote.make 29 (Fr.frac 37 27) (Fr.frac 19 13) LowPriceR29B64I37S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 103 leaves
def LowPriceR29B64I38S0P114Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 173589 5000, Fr.frac 1 256, Fr.frac 231948789 268435456,
    0xa80003ba80080ee802f0c30830ee8200bb02c0a0c20bb80e0c203bb082c0e0c20bb80e02c203bb081ec0e1c27b9eeeeeeee⟩

def LowPriceR29B64I38S0P114 : Quote := Quote.make 29 (Fr.frac 19 13) (Fr.frac 39 25) LowPriceR29B64I38S0P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 112 leaves
def LowPriceR29B64I38S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 119013 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80002ec20380b082ef0802f2ea80082e020bb082c20b820b0a082c20bbc20b208cba802808ec30e0b082e80e08f08c28309eeeeee⟩

def LowPriceR29B64I38S10P114 : Quote := Quote.make 29 (Fr.frac 19 13) (Fr.frac 39 25) LowPriceR29B64I38S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 117 leaves
def LowPriceR29B64I38S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8017 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea80080802eec20820b02ef02ea802c3028082ee082c082e023bb082c20b820b0a08c3bc20ba820f028082ec320b08e80e08f0c2836eeeee⟩

def LowPriceR29B64I38S11P114 : Quote := Quote.make 29 (Fr.frac 19 13) (Fr.frac 39 25) LowPriceR29B64I38S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 79 leaves
def LowPriceR29B64I38S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 3007 125, Fr.frac 11165237 268435456, Fr.nat 0,
    0x80f082eea800c20b082e082c20bba800b0c28308ee802f082c0f02e820b0c383086eeeeeee⟩

def LowPriceR29B64I38S7P114 : Quote := Quote.make 29 (Fr.frac 19 13) (Fr.frac 39 25) LowPriceR29B64I38S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 128 leaves
def LowPriceR29B64I41S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 10383 1250, Fr.frac 54039747 268435456, Fr.nat 0,
    0xaa800380802eec202c0b820b082ef080f2ea80c028082ee0c082e023bb082c20b820b0a082c20bbc320cba8300e8082ec230e0b082e80e0f08c2836eeeee⟩

def LowPriceR29B64I41S11P114 : Quote := Quote.make 29 (Fr.frac 41 23) (Fr.frac 21 11) LowPriceR29B64I41S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 150 leaves
def LowPriceR29B64I41S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12391 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb0aa80200bb00b82082f0380b082eec202c820b02ef082ea8028082ec20b082c2820b082ee082c20b082e0c23bb082c20b820b0a08cbc20ba8082e08f082c2808ec20b0e82309eeeee⟩

def LowPriceR29B64I41S12P114 : Quote := Quote.make 29 (Fr.frac 41 23) (Fr.frac 21 11) LowPriceR29B64I41S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 198 leaves
def LowPriceR29B64I41S14P114Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2793 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c0b0aa8308082ec03a082c3082e082c20bbb02c0b82028302ef0820b02eec2082f0ea80380ee023823f082c20b0380ee820b082c283082eec0b082e082c20bb082c2820b0ee0c2382c230e0bb0c820bc3a82302382e08f082c280ec2328236eeee⟩

def LowPriceR29B64I41S14P114 : Quote := Quote.make 29 (Fr.frac 41 23) (Fr.frac 21 11) LowPriceR29B64I41S14P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 195 leaves
def LowPriceR29B64I42S0P114Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 44373 1000, Fr.frac 1 512, Fr.frac 122993195 134217728,
    0xea800200bba8000e80280eee830c0b0c20b80b080eee8200bb080ec203b0c0b80b080eee802e0c203bb0280ec0e0c3b0c0b80b080eee83082e082c0e0c3bb038302ec0e082f0c0b80f080eee80b082e082c0e0c0bbb079c709e79eeeeeeeee⟩

def LowPriceR29B64I42S0P114 : Quote := Quote.make 29 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR29B64I42S0P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 128 leaves
def LowPriceR29B64I42S10P114Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 64827 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbaa8000ec2020b80b082ef0c82082f2ea8002e020bb082c0e0c3b820b0c3a082c20bbc20b2082cba802808ec23082e03b08c82e80e0b082c28309eeeeee⟩

def LowPriceR29B64I42S10P114 : Quote := Quote.make 29 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR29B64I42S10P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 136 leaves
def LowPriceR29B64I42S11P114Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 41949 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc0baa800380802eec0e02c20b820b082ef082082f2ea80028082ee0c082e023bb082c20b820b0a082c20bbc20b208cba8300e8082ec230e0b082e820b08c286eeeee⟩

def LowPriceR29B64I42S11P114 : Quote := Quote.make 29 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR29B64I42S11P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 159 leaves
def LowPriceR29B64I42S12P114Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 49533 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb03caa80200bb00b82082f00b80b082eec202c0b820b082ef082ea8028082ec20b082c2820b082ee082c20b082e0c20bbb082c20b820b0a08cbc20ba808e08f08c0e8082ec20b08e8230c9eeeee⟩

def LowPriceR29B64I42S12P114 : Quote := Quote.make 29 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR29B64I42S12P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 104 leaves
def LowPriceR29B64I42S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 287797 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xb80f0832eea8003c20b0c820b2e080ec20b208cbba80203b082c32820b082ee80b080ec20b082e80e0b0c283086eeeeeee⟩

def LowPriceR29B64I42S7P114 : Quote := Quote.make 29 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR29B64I42S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
