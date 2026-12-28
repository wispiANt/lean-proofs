module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 477 leaves
def LowPriceR5B64I31S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2287 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec03c03c03bbb082030ec0bb0832eea00bc00ba0c03a0c20bbb0383080eec203b0830ee0c0b80b082ec20b082e082c20bbb820b0c38302ee0380ec3082e0c20bbb082c203b820b0c3830eec0e0c3b0c3830ee0c3830ec30e0c3bb80e03b0c3830ee082c30e0bb0c3830ec30e0c3b830e0b0c82eeec0b02e082c32820b082ef0c3820b0ee082c20b8320cb082ec320cb820b082e082c23b0c832ef082c820f2ea02c30380ee0c20bb830c23a023bc20b0c23a0c20bb082c20b82308ec20b082e08c23ba0c20b830ec20b0c3a08c23bb082c3830ec320b8320b08ec320cba082c30e0b8308ec320b0ca08c27bbbb⟩

def LowPriceR5B64I31S12P108 : Quote := Quote.make 5 (Fr.frac 31 33) (Fr.nat 1) LowPriceR5B64I31S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 517 leaves
def LowPriceR5B64I32S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 7887 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbb00c03bb0820c3b02eee802e020b80a023bf0c203b8203b0c203b820b03830eeec0e0280ef02c203b830e0c0bb0c380b02eee0c20b83080eec0a0c3b082c20ba0c38302ec0b0ca082c20bbb820b0380ee082c0e0c3bb0c20b83082ec20b082e082c20bb83082e0c3b082c3830eeef0832c0b830e02c3b0c832ec320cb820b082e082c20bb0c830ee0c2830ec32830e0cb082ef0c832ee80e082f082c30e0c3b820f0c3830eee082c3082e0c3b8230382ef082c0e03b820b0382ec30e0c3b0c3830ee0c3830ec30e0cbb823082e0c23b082c20b820b082eec320cb082e082c3b082e082c3830ec20bb830e082f0c3830ee0c2380ef0c3832c20b820f0836eeeee⟩

def LowPriceR5B64I32S10P108 : Quote := Quote.make 5 (Fr.nat 1) (Fr.frac 33 31) LowPriceR5B64I32S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 483 leaves
def LowPriceR5B64I32S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 621 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xf02c0c03bb08200ec20c3bb080cb2ee80802ee00e00bb803a023bf02c02e02c0e0c0bbb80e0c20bb080ec3082e02c0e03bb80e0c3b082c0e0c3b820b0380eeeec0b082e02c30e820b0830eef082c20b830e02c3b0c3830eee03830ec30e0c3b830e0c3b0c3830eec30a0c3b0c3a0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b8320cb082eef02c3820b0ec38320cb0e0c832f082ee83082e0380ef0c3830ec20b0382e08c20bb830e08f0c23830eee0382c308e03b82308ef0c382c30e0b820b082ec20b082e082c3b820b08e0c3b0c3830eec320cb0e082c3b830e0f082e082f082c3831eeeee⟩

def LowPriceR5B64I32S11P108 : Quote := Quote.make 5 (Fr.nat 1) (Fr.frac 33 31) LowPriceR5B64I32S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 495 leaves
def LowPriceR5B64I32S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4547 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbf00ec03c03c03bbb0820830ec0cbb0832ee8300b8303830eee0c3082e0c20bb830c23a023bf0383080eec203b0830ee0c0b80b082ec20b082e082c20bbb80b038302ee080ec3082e0c20bbb082c203b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb80e03b0c3830ee082c30e03bb0c3830ec30e0c3b830e0c3b0c382eeec20b02e082c32820b082ef02c3820b0ee0c832c20b830e0c3b082ec20b0a082c3b8320cb082e082c20bb0c832ef0832c83208f2e80e0f0c23830ee0c20b830ef082c20b823082ec20b082e082c23b830e08f0c382ee082c30e0b8308ef082c3830ec320b8320b082ec320cb8230e08f0c836eeee⟩

def LowPriceR5B64I32S12P108 : Quote := Quote.make 5 (Fr.nat 1) (Fr.frac 33 31) LowPriceR5B64I32S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 537 leaves
def LowPriceR5B64I33S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8009 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbb00c03bb0820c3b02eee802e020b80a023bf0c203b820b0c203b80b03830eeec0e0c203bb02c203b830e0c0bb0c380b082eee0c20b83080eec0f082e0c383082ef082c20b830e082f0c3830eee820b0380ee082c0e0c3bb0c20b83082ec20b082e082c20bb83082e0c20bb082c20b820b0eeef0832c20b830e082c0bb0c832ec320cb820b082e0832c20bb0c3830ee0c83c20b830e0c3bc30e0c3bb02c832ee80e082f082c30e0c3b820f0c3830eee082c3082e0c23b8230382ef082c30e03b820b0382ec30e0c3b0c3830ee0c3830ec30e0cbb823082e0c23b082c20b820b082eec320cb082e082c23b0ca082c38230ec20bb830e082f0c3830ee0c2382f0c3832c20b820f0836eeeee⟩

def LowPriceR5B64I33S10P108 : Quote := Quote.make 5 (Fr.frac 33 31) (Fr.frac 17 15) LowPriceR5B64I33S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 505 leaves
def LowPriceR5B64I33S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6241 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xf02c0c03bb08200ec20c3bb0820cb0eee8080ee00e03b803a023bf02c03a02c0e0c0bbb80e0c0bb080ec3082e02c0e03bb80e0c3b082c0e03b820b0380eeeec0b082e0c3820bc30e03c0bbb0830ec20b830e02c0bb0c3830eee03830ec30e0c3b830e0c3b0c380b082eec20f082e0c3830ef082c3820f0ee830e0c3b08c23830ee0c3830ec30e0c3bb0c3830ec320b830e0cb082eef02c3820cb0ec0b8320cb0e0c83c3b082ee83082e0380ef0c3830ec20b0382e08c20bb830e08f0c23830eee082c308e03b82308ef0c3830ec30e0cb820b082ec320b082e082c23b820b082e0c3b08c3830eec320cb0a082c3b830e0f082e082f082c3831eeeee⟩

def LowPriceR5B64I33S11P108 : Quote := Quote.make 5 (Fr.frac 33 31) (Fr.frac 17 15) LowPriceR5B64I33S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 507 leaves
def LowPriceR5B64I33S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2257 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbf00ec03c02c03bbb0820830ec20cbb080b2ee8300b830380eee0c3082e0c20bb80c23a023bf0383082ec20b03c0ba0c380b082ec20b082e082c20c3bbb80b038302ee080ec3082e0c20bbb082c203b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb820b0c3830ee082c30e03bb0c3830ec30e0c3b830e0c3b0c3832eeec20b082e0c3820cbc30e0c3bb02c3820cb02ee0c3830ec20b830e0c3b082ec32082f082e830e0cb082e0c82c20bb082c3832ef0832c8320cb0ee80e0f0c23830ee0c20b830ef082c20b823082ec20b082e082c23b830e08f0c382ee082c30e0b8308ef082c238230ec320b8320b082ec320cb8230e08f0c836eeee⟩

def LowPriceR5B64I33S12P108 : Quote := Quote.make 5 (Fr.frac 33 31) (Fr.frac 17 15) LowPriceR5B64I33S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 558 leaves
def LowPriceR5B64I34S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1627 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b080c03bb0820c3b02eee802e00b8082ef0203b80b0c20b80b0380eeec0e0c203bb02c203b80e0c0bb0c380b082eee0c20b83080eec0f082e0c0b83082ef082c20cb830e082f0c3830eee820b0380ee082c0e0c3bb0c20b820b082ec20b082e082c20bb820b082e08c20bb082c20b820b082eeef0830ec20b830e082c0bb0c830eec3202cb820b082e0c832c20bb0c3830ee0c820bc20b8230e0c3bc30e0c3bb082c820b2ee80e082f082c30e0c3b820f0c3830eee082c3082e0c23b8230382ef082c30e03b820b0382ec3082e0c3b082c3830ee0c3830ec30e0c3bb823082e0c20bb082c20b820b082eec30e0cb082e0c82c20bb0ca082c38230ec20bb830e082f08c23830ee0c2382f0c3832c20b820f086eeeee⟩

def LowPriceR5B64I34S10P108 : Quote := Quote.make 5 (Fr.frac 17 15) (Fr.frac 35 29) LowPriceR5B64I34S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 526 leaves
def LowPriceR5B64I34S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1567 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x30c0c03bb08200ec20c3bb0820cb0eee8080ee00e03b80382ef02c03a0c0e00bbb80e0c0bb080ec3082e02c203bb80e03b082c0e03b820b0380eeeec0b082e03820bc30e03c20bbb0830ec20cb830e082c20bb0c380b0eee03830ec30e0c0bb830e0c3b02c20b820b082eec20f082e082c3820b0ef082c3820f0ee830e0c3b082c20b820b082ee0c3830ec30e0c3bb082c3830ec320cb830e0c3b082eef02c3820cb0ec0b8320cb0e0c820bc3b082ee83082e0380ef0c3830ec20b0380ee082c20bb80e08f0c23830eee082c308e03b8308ef0c3830ec30e0c3b80e0b082ec320b082e082c20bb820b082e0c3b08c3830eec320cb0a0c82c3b830e0f082e082f082c3831eeeee⟩

def LowPriceR5B64I34S11P108 : Quote := Quote.make 5 (Fr.frac 17 15) (Fr.frac 35 29) LowPriceR5B64I34S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 522 leaves
def LowPriceR5B64I34S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2237 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbf00ec03c02c03bbb0820830ec20cbb080b2ee830383080eee0c3082e0c20bb8302382ef038302ec20b03c20ba0c383082ec20b082e082c20c3bbb80b03830ee082c3082e0c20bbb082c203b820b03830eec30e0c3b0c3830ee0c3830ec30e0c3bb820b0c3830ee082c30e03bb0c3830ec30e0c3b830e0c3b0c3830eeeec20b082e0c3820c3bc30e0c3bb082c38320c3b082ee0c3830ec320cb830e0c3b0c832ec30e082f082e830e0c3b0c82e0c382c20bb082c38230eef0c832c8320cb0ee820f0c23830ee0c20b80ef082c20b823082ec0e0b082e082c20bb830e082f0c3832ee082c30e0b8308ef082c20b8230ec320cb830e0b082ec2320cb8230e08f0c836eeee⟩

def LowPriceR5B64I34S12P108 : Quote := Quote.make 5 (Fr.frac 17 15) (Fr.frac 35 29) LowPriceR5B64I34S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 626 leaves
def LowPriceR5B64I34S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 12603 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x300b0830830eeee802f0802ec300ee0c302e8303802eef0380b0830eec03b082e0c380b082ec3202cbb80e0c3b0c0b83080eee0c380e03bc20b03830ee0383c30e0c3bbb080ec20c3b830e0c3b0c3830eec20b2082cb830e0c3b0c3830ee0c3830ec30e0c3bb0c832c38320cb0eeee830380ee0203b830380eef082c3082e0c20bb80e03b0c20b80b080eeec0e0c3b0c20b83082ee0c3830ec3082e0c20bbb0c3820bc30e0c3b820b082e082c20bbc320cb0e0c83c3ba0c3830ec3082e0c20bb830e0c3b0c20b83082eec20b082e082c20bb0c832e082c20b820b082ec320cbbb80e082f082c0e03b820b0380eee082c30a0c20bb820b0c380eef0c3830ec30e0c3b830e0c3b0c3830eec20b08e08c3b0c832e0c3830ec320cbb830e0c3b0c3830ee08c30e830ef0c3830ec320cb830e0c3b0c831eeeeeee⟩

def LowPriceR5B64I34S7P108 : Quote := Quote.make 5 (Fr.frac 17 15) (Fr.frac 35 29) LowPriceR5B64I34S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 580 leaves
def LowPriceR5B64I35S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8263 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b080c03bb0820c3b082eee80e00b8082ef0203b80b0c20b80b0380eeec0e0c03bb02c203b80e0c3b0c380b082eee0c20b83080eec0b082e0c0e83082ef080ec20c3b830e0c3b0c3830eee820b0380ee082c0e0c3bb02c20b820b082ec20b0c3a082c20bb820b082e082c20bb082c20b820b082eeef0830ec20b830e082c20bb0c830eec3202cb820cb082e0c3830ec20bb02c3820b0ee0c3830ec20b820b0a08c3bc20b0e0c3bb082c820b2ee80e082f082c0e0c3b820b0c3830eee082c303a0c23b8230382ef082c0e03b820b0382ec23082e0c23b082c20b8230ee0c3830ec30e0c3bb820b082e0c20bb0c382c320b820b082eec30e0c3b082e0c82c20bb08ca082c3820b0ec20bb830e0c3b08c23830ee0c282f0c3832c20b820b086eeeee⟩

def LowPriceR5B64I35S10P108 : Quote := Quote.make 5 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR5B64I35S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 554 leaves
def LowPriceR5B64I35S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1573 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x30c0c03bb08200ec20c3bb0820cb0eee800ee00e03b80382ef02c03a0c0e03bb80e00bb082c3082e0c203bb80e03b082c0e03b820b0380eeeec0b082e03820bc30e02c20bbb0830ec20cb830e082c20bb0c3820b0eee03830ec30a0c20bb830e0c3b02c20b820b082eec20b082e082c2820b082ef082c20b820b082ee830e0c23b082c20b820b082ee0c3830ec20b082e0c3bb082c23820b0ec320cb8230e0c3b0c832eef082c38320cb02ec20b8320cb082e0c820bc23b082ee83082e0280ef03830ec20b0380ee082c20bb80e0b0c20b830eee082c303a03b8308ef0c3830ec30e0c3b830e0b0c382ec30e0cb082e082c20bb820b082e0c3b082c3830eec2320cb0a0c82c3b830e0b0c82e082f082c3831eeeee⟩

def LowPriceR5B64I35S11P108 : Quote := Quote.make 5 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR5B64I35S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 540 leaves
def LowPriceR5B64I35S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4429 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbf00ec03c0c03bbb0820830ec20c3bb080b2ee830383080eee0c082e0c20bb8302382ef03802ec0b03c20ba0383082ec20b082e082c0e0c3bbb80b0380ee082c302e0c20bbb082c20b820b03830eec30e0c3b0c3830ee0c3830ec302e082c20bbb820b0c3830ee082c30e03bb0c3830ec308e0c3b830e0c3b0c3830eeeec203b0832e0c3830a0c3bc30e02c3bb082c0b8320c3b082ee0c3830ec30a0c3b830e0c3b0c3830eec30e082f082e830e0c3b0c832e0c3832c20bb082c3820b0eef0c832c38320cb0ee820b0c3830ee0c0e80ef082c20b823082ec30e0b0c382e082c20bb830e03b0c3832ee082c30a0b8308ef082c20b820b08ec30e0cb830e0b082ec20b20cb8230e08f0c836eeee⟩

def LowPriceR5B64I35S12P108 : Quote := Quote.make 5 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR5B64I35S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 642 leaves
def LowPriceR5B64I35S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 2619 2000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xb0830830eeee802f0802ec300ee0302e8303802eef0380b080eec203b0832e0c380b082ec3202cbb80e0c3b0c0b83080eee0c380a03bc20b03830ee0380ec30e0c3bbb080ec20c3b830e0c3b0c3830eec20b20832cb830e0c3b0c3830ee0c383082ec30e0c3bb0c832c38320cb0eeee8080ee0203b80380eef082c3082e0c20bb8203b0c20b80b080eeec0e0c3b0c30e83082ee0c3830ec20b082e082c20bbb0c20b8308ec30e0c3b820b0c3a082c20bbc320cb0e0c832c3ba0c3830ec20b082e082c20bb830e0c3b082c20b83082eec20b082e082c20bb0c832e082c20b820b082ec320cbbb80e03b082c0e03b820b0380eee082c20f082e820b0c382ef0c3830ec3082e0c23b830e0c3b0c3830eec20b082e082c23b0c832e08c3830ec320cbb830e0c3b0c3830ee0c383c30e0bb0c3830ec320cb830e03b0c831eeeeeee⟩

def LowPriceR5B64I35S7P108 : Quote := Quote.make 5 (Fr.frac 35 29) (Fr.frac 9 7) LowPriceR5B64I35S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1223 leaves
def LowPriceR5B64I36S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 17523 10000, Fr.frac 1 128, Fr.frac 127956751 134217728,
    0x2eee830c2080ef02c0e0c0e03bb80e0c0bb080ec302e0c203bb80e0c3b082c0e0c3b8203b0c38302eeeee80e038082ef00b83082ec03a0c20bb0c20b83080eec0e0c3b0c20b83082ee0c3830ec3082e082c203bbba0c20b83080eec30e0c0bb0c3820bc20b0380ee082c0e0c3bba0c20b83082ec0e03b0c30e83082ee0380ec3082e0c20bbbbb80b0380ee0c3082e820b0283082eef082c0e03b820b0c383082eec3082e082c20bb03830ec3082e0c20bb830e0c3b02c20b820b082eee082c0e03b820b0c3830eec30e0c0bb082c20b820b080eee0c20b80b082ec20b0380ee082c30e0c3bbbb80e0c3b0c20b820b080eee0c0b80b082ec20b0c3830ee03830ec302e02c20bbbb0380ec30e0c0bb830e0c3b0c20b820b082eec20b082e082c203bb0380ec30e0c3b830e0c3b0c38302eee082c0e0c3b80e0c3b0c3830eec30e0c3b0c20b820b082ee0c20b80b082ec20b082e082c203bbbb83082e02c20bb082c203b8203b0c3830eee082c203b8203b0c3830eec30e0c3b0c383082ee0c380b082ec20b082e082c20c3bbbb0c3830ec302e0c20bb830e0c20bb082c20b820b080eeec20b082e082c203bb080ec30e0c3b830e0c3b0c3830eee080ec30e0c3b830e0c3b0c3830eec30e0c3b0c0b80b082ee0c0b80b082ec20b082e082c20bbbb820b082e082c203bb080ec30e0c3b830e0c3b0c3830eee080ec30e0c3b830e0c3b0c383082eec30e0c0bb02c20b820b082ee02c20b820b082ec20b080ee0830ec30e0c3bbbb0c3830ec302e02c20bb83082e7082c20b9ec20b082e082c203bb082c0e0c3b80e0c3b0c3830eee080ec30e0c3b9c30e0c3b0c383082ee7b9eeeeeee⟩

def LowPriceR5B64I36S0P108 : Quote := Quote.make 5 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR5B64I36S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 589 leaves
def LowPriceR5B64I36S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8393 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b080c03bb0c820c3b082eee80e00b8082ef0203b80b020b830380eeec0e0c0bb02c203b80e0c3b0c380b082eee0c30e83080eec0b082e083c0e0c3bb080ec20c3b830e0c3b0c3830eee80b0380ee082c0e03bb02c20b820b082ec30e082f0c3830ee820b082e082c20bb082c20b820b082eeef0830ec20b830e082c20bb0c830eec32082cb820c3b082e0c3830ec20cbb082c3820b0ee0c3830ec320cb830e082f082ec20b0e08c3bb082c820b2ee82082f082c0e03b820b0380eee082c303a0c23b8230382ef082c0e03b820b0380eec20b082e0c20bb082c20b820b08ee0c3830ec30e0c3bb820b082e0c20bb0c382c30e0b820b082eec230e0c3b0c3a0c832c20bb08ca082c23820b0ec20bb830e0c3b08c23830ee0c282f0c3832c20b820b086eeeee⟩

def LowPriceR5B64I36S10P108 : Quote := Quote.make 5 (Fr.frac 9 7) (Fr.frac 37 27) LowPriceR5B64I36S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
