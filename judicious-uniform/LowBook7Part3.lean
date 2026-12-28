module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 551 leaves
def LowPriceR6B96I44S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6377 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c03c0c03bbb082030ec0bb032eea03c03a00a020bbb0383080eec203b028302ee0c0b80b082ec20b082e0830ec30e0c3bbb80b038302ee082c3082e0c20bbb082c0e0c3b80e03b0c3830eec30e0c0bb0c3820b02ee02c20b820b082ec20b082e082c20bbb80e0c3b0c3830ee0380ec30e0c3bb082c20b82308ec20b08e08c3b830e0c3b0c3830eeeec20b02e082c30e8320c3b082ef02c3820cb0ee0c3830ec20cb830e0c3b0c832ec20b2082cb830e0c3b082e0c832c20bb08c832ef082c8320f2ea0c082e0c20bb80282e023bc30c23a0c20bb082c30e0b820f082ec30e0b0c82e082c20bba0c20b80ec20b0c3a08c20bbb082c238230ec320b8320b082ec320cba082c30e0b80a0bc320b0ca08c27bbbb⟩

def LowPriceR6B96I44S12P105 : Quote := Quote.make 6 (Fr.frac 11 13) (Fr.frac 15 17) LowPriceR6B96I44S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 571 leaves
def LowPriceR6B96I44S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2857 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x30300eeec020c0bbc03c0bbb00cb2ea003b8082e0282fc03b0383080eec0b080ee0c383082ec0b02e082c20bbba00b8082ec30c0ba0c0e03bb082c20b82082f03830eec0e0c3b0c3830ee0c3830ec30e0c3bba02c0e03b8230380eec20b082e082c20bb0c3820bc30e0c3ba08c20b8308ec20b082e082c20bbbbb0830ec20c3b820b082e082c20bb02c0b820b082eec20b02e0c380b0ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0832c20b8320cb082ee0c3830ec30e0cb83208f082ec20b082e082c23bb082c3820b0ec20b8230e0cb082eec20f0e0c832f02ea0c20b80a0bc3082e0c20bb0c380ec30e0c3b820b082ee0382c2308e0bb8230282e03bc30e0b0c3a082c20bb082c23a08c382c20bb0c82c3a08c3823c320dbbbb⟩

def LowPriceR6B96I44S14P105 : Quote := Quote.make 6 (Fr.frac 11 13) (Fr.frac 15 17) LowPriceR6B96I44S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 565 leaves
def LowPriceR6B96I45S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4261 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3bb0200ec20c3bb080b2eea0200bb02c03a0c0e0c0bbb80e03b080ec3080ee02c0e0c3bb80e03b082c30e0c3b820b0c3830eeeec0b080ee0c38203bc30e083c20bbb0830ec20cb80b0e082c20bb0c380b0eee0c38302ec0b082e082c20bb83082e082c20bb082c20b820b082eec30e082f0832e082c20b820b082ef082c3820f0ee820b082e082c20bb082c20b820b082ee0c20b830ec20b082e08c3bb082c23820b0ec320cb8230e0c3b0c82eef02c820cb0ec38320cb0e0c823c3b0eea0203b803a023bc0a03b0380ec20b0380ee0c20bba0382c20b0c23a0c20bbb0c3830ec30e0c3b820b082ec320b082e082c23b820b082e0c3b08c3830eec320cb2082c3ba082c308e03b82308ec20b0ca0c3b082c3a0382c21bbbbb⟩

def LowPriceR6B96I45S11P105 : Quote := Quote.make 6 (Fr.frac 15 17) (Fr.frac 23 25) LowPriceR6B96I45S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 573 leaves
def LowPriceR6B96I45S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 797 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c03c0c03bbb082030ec0bb032eea0c03a00a020bbb038300eec203b03c203ba0c0b80b082ec20b082e03830ec30e0c3bbb80b038302ee082c3082e0c20bbb082c0e0c3b80e03b0c3830eec30e0c20bb02c0b820b082ee082c20b820b082ec20b082e082c20bbb80e03b0c3830ee0380ec30e0c3bb082c20b820b082ec20b082e082c23b830e0c3b0c3830eeeec20cb082e0c38320c3bc30e0c3bb02c3820cb02ee0c380b0ec320cb820b0e082c3b0c832ec32082f082e830e0c3b0c82e0c3832c20bb082c3832ef082c8320cb2ea0c082e020bb803a023bc30c23a0c20bb082c30e0b820f082ec30e0b0c382e082c20bba0c20b80ec20b0c3a08c20bbb082c238230ec320b830e0b082ec320cba082c30e0b8308ec320b0ca08c27bbbb⟩

def LowPriceR6B96I45S12P105 : Quote := Quote.make 6 (Fr.frac 15 17) (Fr.frac 23 25) LowPriceR6B96I45S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 585 leaves
def LowPriceR6B96I46S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8573 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3bb0200ec20c3bb080cb2eea0200bb02c03a0c0e0c0bbb80e03b080ec3080ee02c0e0c3bb80e03b082c30e0c3b820b0c3830eeeec0b080ee0c38203bc302e083c20bbb0830ec20cb80b02e082c20bb0c3820b0eee0c38302ec0b082e082c20bb83082e082c20bb082c20b820b082eec30e082f0c830ee082c20b820b082ef082c0b820f082ee820b082e082c20bb082c20b820b082ee08c20b8308ec20b082e08c23bb082c20b820b08ec320cb820b0e0c3b0c82eef02c3820cb0ec38320cb0e0c823c3b082eea0203b803a023bc0a03b0380ec20b0380ee0c20bba0382c20b0c23a0c20bbb0c3830ec30e0c3b80e0b082ec30e0cb082e082c23b820b082e0c3b08c3830eec320cb0a082c3ba082c308e03b8308ec20b0ca0c3b082c3a082c21bbbbb⟩

def LowPriceR6B96I46S11P105 : Quote := Quote.make 6 (Fr.frac 23 25) (Fr.frac 47 49) LowPriceR6B96I46S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 586 leaves
def LowPriceR6B96I46S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6373 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c03c0c03bbb082030ec0cbb0832eea0c03a00a020bbb03802ec203b03c203ba0c0b80b082ec20b082e03830ec30e0c3bbb83038302ee082c3082e0c20bbb082c0e0c3b8203b0c3830eec30e0c20bb02c0b820b082ee082c20b820b082ec20b082e082c20bbb80e03b0c3830ee0380ec30e0c3bb082c20b820b082ec20b082e082c20bb8308e0c3b08c3830eeeec20c3b082e0c3830e0c3bc30e03c3bb02c3820cb02ee02c3820b0ec320cb820b0e082c3b0c832ec30e082f082e820b0e0c3b0c832e0c3832c20bb082c38232ef0832c8320cb2ea0082e020bb803a023bc30c23a0c20bb082c30e0b820b082ec30e0b0c382e082c20bba0c20b80ec20b0c3a08c20bbb082c20b8230ec320cb830e0b082ec320cba082c30e0b8308ec320b0ca08c27bbbb⟩

def LowPriceR6B96I46S12P105 : Quote := Quote.make 6 (Fr.frac 23 25) (Fr.frac 47 49) LowPriceR6B96I46S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 594 leaves
def LowPriceR6B96I47S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4311 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3bb08200ec20c3bb0820cb2eea0200bb0c03a0c0e00bbb80e03b080ec3080ee02c0e03bb80e03b082c30e0c3b820b0c3830eeeec0b080ee0c38203bc302e083c20bbb0830ec20cb80b02e082c20bb0c3820b0eee0c38302ec20b082e082c20bb83082e082c20bb082c20b820b082eec30e082f0c830ee082c20b820b082ef082c20b820f082ee820b082e082c20bb082c20b820b082ee08c20b8308ec20b082e082c20bbb082c20b820b082ec30e0cb820b0e0c3b0c832eef02c38320cb0ec38320cb0e0c820bc3b082eea0203b803a023bc203b0380ec20b0380ee0c20bba0382c20b0c23a0c20bbb0c3830ec30e0c3b80e0b0c82ec30e0cb082e082c20bb820b082e0c3b08c3830eec320cb0a082c3ba082c308e03b8308ec20b0ca0c3b082c3a082c21bbbbb⟩

def LowPriceR6B96I47S11P105 : Quote := Quote.make 6 (Fr.frac 47 49) (Fr.nat 1) LowPriceR6B96I47S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 612 leaves
def LowPriceR6B96I47S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1273 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c03c0c03bbb0820830ec0cbb080b2eea0c03a00a00bbb03802ec203b03c203ba0c0b80b082ec20b082e03830ec30e0c3bbb830380ee082c3082e0c20bbb082c0e0c3b8203b0c3830eec30e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb80e03b0c3830ee0380ec30e0c3bb082c20b820b082ec20b082e082c20bb82308e0c3b08c23830eeeec20c3b0832e0c3830e0c3bc30e083c3bb02c38320c3b082ee082c3820b082ec30e0c3b820b082e082c20bb0c3830eec30e082f082e820b0e08c3b0c832e0c3830ec320bb082c3820b0eef0832c8320cb2ea0082e020bb803a023bc30c23a0c20bb082c30e0b820b082ec30e0b0c382e082c20bba0c20b80ec20b0c3a082c20bbb082c20b820b0ec320cb830e0b082ec320cba082c30e0b8308ec320b0ca08c27bbbb⟩

def LowPriceR6B96I47S12P105 : Quote := Quote.make 6 (Fr.frac 47 49) (Fr.nat 1) LowPriceR6B96I47S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 612 leaves
def LowPriceR6B96I48S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8669 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3bb0200ec20c3bbc020cbc0bba800ee0203b803a023bf0c03a0c0e00bbb80e03b082c3082e0c0e03bb80e03b082c30e0c3b820b0c3830eeeec0b080ee0c38203bc302e082c20bbb0830ec20c3b80b02e0830ec20bb02c3820b02eee0c38302ec20b0c3a082c20bb83082e02c20bb082c20b820b082eec30e0c3b0c3830ee082c30e820b082ef0832c20b8320cb082ee820b082e082c20bb082c20b820b082ee08c20b83082ec20b082e082c20bbb082c20b820b082ec230a0c3b820b08e08c3b0c832eef082c38320cb0ec0b830e0c3b082e0c820bc3b082ee830e082f0380ec20b0380ee08c20bb80e0f0c23830eee082c308e03b8308ef0c3830ec30e0c3b830e0b0c382ec30e0cb082e082c20bb820b082e0c3b082c3830eec2320cb0a0c82c3b830e0f0c82e082f082c3831eeeee⟩

def LowPriceR6B96I48S11P105 : Quote := Quote.make 6 (Fr.nat 1) (Fr.frac 49 47) LowPriceR6B96I48S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 628 leaves
def LowPriceR6B96I48S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1271 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xf02c03c0c03bbb020830ec20cbbc00bcba8038080eee0082e020bb803a023bf0802ec20b03c203ba0c0b83082ec20b082e03830ec30e0c0bbbb830380ee082c3082e0c20bbb082c0e0c3b8203b0c3830eec302e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb80e03b0c3830ee0380ec30e0c3bb082c20b820b082ec20b082e082c20bb823082e0c3b082c23830eeeec20c3b0832e02c0b830a02c3bc30e082c0bbb082c38320c3b082ee082c20b820b082ec30a0c3b820b082e082c20bb0c3830eec30e082f082e820b082e082c3b0c3832e0c3830ec320bb082c3820b0eef0832c8320cb2e820f0c23830ee0c20b80ef082c30e0b820b082ec30e0c3b0c382e082c20bb830e082f08c3830eee082c30e0b8308ef0c82c20b820b08ec320cb830e0b082ec2320cb8230e08f0c836eeee⟩

def LowPriceR6B96I48S12P105 : Quote := Quote.make 6 (Fr.nat 1) (Fr.frac 49 47) LowPriceR6B96I48S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 622 leaves
def LowPriceR6B96I49S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 11121 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b00c03bbc020c3bc0cbba80e0380a03bf003b80b00b830380eeec0e0c03bb02c20c3b830e0c0bb0c0b820b0830eeee0c20b830380eec20b0830ee02c30e820b082ef0c3830ec30e0c3b830e0c3b0c3830eee80b0380ee082c0e03bb082c20b820b082ec20b0c3a082c20bb820b082e082c20bb082c20b820b082eeef0830ec20cb80b02e0830ec20bb0c820b0eec32082cb830e0c3b0c832e0c3830ec30e0c3bb082c3820b0ee0c3830ec30e0cb820b0ca082c3bc20b0e082c3bb082c820b2ee82082f02c0e03b820f0380eee082c308e03b8230382ef082c0e03b820b0382ec20b082e0c20bb082c20b820b082ee0c3830ec230e0c3bb83082e0c23b0c382c320b820b082eec20b0e0c3b082e0c832c20bb08ca082c23820b0ec20bb830e082f0c23830ee0c2380ef0c3830ec20b820f0836eeeee⟩

def LowPriceR6B96I49S10P105 : Quote := Quote.make 6 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR6B96I49S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 626 leaves
def LowPriceR6B96I49S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4357 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3bb0200ec20c3bbc020cbc0bba800ee020b803a023bf0c03a0c0e00bbb8203b082c3082e0c0e03bb80e03b082c0e0c3b820b0c380eeeec0b080ee0c38203bc302e082c20bbb0830ec20c3b80b02e0830ec20cbb02c3820b082eee0c38302ec20b0c3a082c20bb83082e02c20bb082c20b820b082eec30e0c3b0c3830ee082c30e820b082ef0c832c20b8320cb082ee820b082e082c20bb082c20b820b082ee08c20b83082ec20b082e082c20bbb082c20b820b082ec20b0a08c3b820b082e082c3b0c3832eef082c38320cb02ec0b830e0c3b082e0c3820bc23b082ee80e082f0380ec20b0380ee08c20bb80e0f0c23830eee082c308e03b8308ef0c3830ec2308e0c3b830e0b0c382ec30e0c3b0c82e0c82c20bb820b082e08c23b082c23830eec2320cb0a0c82c3b830e0f0c82e082f082c3831eeeee⟩

def LowPriceR6B96I49S11P105 : Quote := Quote.make 6 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR6B96I49S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 647 leaves
def LowPriceR6B96I49S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 317 500, Fr.frac 80153899 268435456, Fr.nat 0,
    0xf02c03c0c03bbb020830ec20cbbc00bcba8038080eee0082e020bb803a023bf0802ec0b03c203ba00b83082ec20b080ee03830ec30e0c0bbbb830380ee082c302e0c20bbb082c0e03b820b0c3830eec302e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb80e03b0c3830ee0382c30e0c3bb082c20b820b082ec20b082e082c20bb823082e0c3b082c20b830eeeec20c3b0830ee02c0b830a082c0bbc0b0e082c20bbb082c0b8320c3b082ee082c20b820b082ec0b0a082c3b820b082e082c20bb082c3820b0eec0b0e0c82f082e820b082e082c23b0c3830ee08c3830ec320bb082c3820b0eef0c832c8320cb0ee820f0c3830ee0c20b80ef082c30e0b820b082ec30e0c3b0c3832e082c20bb830e082f08c23830eee082c30e0b8308ef0c82c20b820b08ec230e0cb830e0b082ec2320cb8230e08f0c836eeee⟩

def LowPriceR6B96I49S12P105 : Quote := Quote.make 6 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR6B96I49S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 631 leaves
def LowPriceR6B96I50S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 9 8, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b00c03bbc020c3bc0cbba82038203bf003b8300b83080eeec0e0c03bb02c20c3b830e0c0bb0c0b820b0830eeee0c30e83080eec20b080ee0820bc30e0c3bb0c3830ec30e0c3b830e0c3b0c380b02eee80b0380ee082c0e03bb082c20b820b082ec30e082f082c238230ee820b082e082c20bb082c20b820b082eeef0830ec20cb820b02e0830ec20bb0c3820b0eec32082cb830e0c3b0c830ee0c3830ec30e0c3bb082c3820b0ee0c3830ec30e0c3b830e082f0c832ec20b0e082c3bb082c820b2ee8202f0c0e03b820f0380eee082c3082e03b830382ef082c0e03b820b0382ec20b082e08c20bb082c20b820b082ee0c23830ec2308e0c3bb83082e0c23b0c382c30e0b820b082eec20b0e08c3b0c3a0c3832c20bb08ca082c23820b0ec20bb830e082f08c23830ee0c2380ef0c3830ec20b820f0836eeeee⟩

def LowPriceR6B96I50S10P105 : Quote := Quote.make 6 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR6B96I50S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 638 leaves
def LowPriceR6B96I50S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8757 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3bb0200ec20c3bbc020cbc0bba802e020b803a023bf0c03a0c0a00bbb8203b082c3082e0c0e03bb80e03b02c0e03b820b0380eeeec0b080ee038302ec302e082c203bbb0830ec20c3b80b02e0830ec20c3bb02c3820b082eee0c38302ec0e082f0c3830ee83082e02c20bb082c20b820b082eec30e0c3b0c3830ee0c3820bc30e0c3bb0c830ec20b830e0c3b082ee820b082e082c20bb082c20b820b082ee082c20b83082ec20b082e082c20bbb082c20b820b082ec32082f082e820b082e082c23b0c3832eef082c38320c3b082ec20b80b0e08c3b082e0c3832c20bb082ee80e082f0380ec20b0380ee08c20bb80e0f0c20b830eee082c308e03b8308ef0c23830ec20b082e0c3b830e0b0c382ec230e0c3b0c82e0c82c20bb820b082e08c23b082c23830eec20b20cb0a0c82c3b830e0f0c82e082f082c3831eeeee⟩

def LowPriceR6B96I50S11P105 : Quote := Quote.make 6 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR6B96I50S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 659 leaves
def LowPriceR6B96I50S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3161 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xf02c03c0c03bbb020830ec20c3bbc00bcba8038082ee0082e020bb803a023bf0802ec0b02c203ba0383082ec20b0c0ba0830ec30e0c20bbbb830380ee02c30e0c20bbb082c203b820b0c3830eec302e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb8203b0c3830ee0382c30e0c3bb082c20b820b082ec20b082e082c20bb823082e0c23b082c20b82308eeeec20c3b0830ee02c0b82082f082ec0b0e082c20bbb082c0b830e02c3b082ee082c20b820b082ec32082f082e820b082e082c20bb082c3820b0eec20b0e083c3b0c832e820b082e082c20bb082c3830ee082c3830ec30e0cbb082c2820b0eef0c832c8320cb0ee820f0c380ee0c20b80ef082c30e0b820b082ec30e0c3b0c3830ee082c20bb8308e082f08c23830eee082c30e0b8308ef0c382c20b820b08ec230e0cb830e0b082ec20b20cb8230e08f0c836eeee⟩

def LowPriceR6B96I50S12P105 : Quote := Quote.make 6 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR6B96I50S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
