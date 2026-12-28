module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 484 leaves
def LowPriceR7B96I45S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4227 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xc0c0bbb0202c0bbc03cbaa02020bb00ec0b0c0ba03802ec0b082e082c203bbb8082e0c0e03bb0c20b820b080eec0e0c3b0c38302ee0c3830ec0b082e082c20bbb820b0380ee082c0e03bb0c3830ec20b082e08c20bb830e0c3b0c3830eeeec0b02e0c3820c3bc30e02c3bb02c3820cb02ee0c380b0ec320c3b820b02e082c20bb0c3830eec30e082f082e820b0e08c3b0c3832e0c3830ec320bb082c3820b0eef0832c8320cb2ea00e03b8082e03bc03a023b082c20b83082ec0e0b0c382e082c20bba0380ec20b0c3a08c20bbb0c82c20b820b08ec320cb830e0b082ec2320cba082c30e0b80a0bc320b0ca08c27bbbb⟩

def LowPriceR7B96I45S12P105 : Quote := Quote.make 7 (Fr.frac 15 17) (Fr.frac 23 25) LowPriceR7B96I45S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 516 leaves
def LowPriceR7B96I45S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3673 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2eec020c3bc02c0bbb00cbc3aa0380e08fc300ec302e080ec0e0c20bbba080ec0a00bb0c0b83082ec20b082e082c0e0c3bba020b8082ec0e03b0820bc30e0c3ba0380ec20b082e08c20bbbbb080ec20c3b8302e082c20bb02c0b820b082eec20cb0ca02c3820b02ec20cbb820c3b0c3830ee0c3830ec30e0c3bb0c3830ec20cb830e0c3b0c832ee0c3830ec30e0c3b830e082f0c382ec30e0c3b0c82e082c20bbb082c20b820b082ec320cb820b082e082c3b0c832eec20cb0e082c8232f02ea03820bc082e03b0382c30e03b820b082ee082c2308e0bb830282e03bc2308e0c3b08c23a082c20bb0c382c20ba08c2382c320bb0c82c3a08c23823c30a0dbbbb⟩

def LowPriceR7B96I45S14P105 : Quote := Quote.make 7 (Fr.frac 15 17) (Fr.frac 23 25) LowPriceR7B96I45S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 497 leaves
def LowPriceR7B96I46S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1693 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xc0c0bbb0202c0bbc03cbaa02020bb00ec0b0c0ba03802ec0b0c3a082c20c3bbb8082e0c0e03bb0c20b80b080eec0e03b0c38302ee0c3830ec20b082e082c20bbb820b0380ee082c0e0bb0c3830ec20b082e082c20bb830e0c3b0c3830eeeec0b02e0c380f02ec30e02c3bb02c3820c3b082ee0c3820b082ec20f082e820b082e082c20bb0c3830eec30e0c3b082e820b082e082c3b0c3830ee0c3830ec320bb082c2820b0eef0832c8320cb2ea00e03b8082e03bc03a023b082c20b83082ec30e0b0c382e082c20bba0380ec20b0c3a08c20bbb0c82c20b820b08ec2320cb830e0b082ec2320cba082c30e0b80a0bc320b0ca08c27bbbb⟩

def LowPriceR7B96I46S12P105 : Quote := Quote.make 7 (Fr.frac 23 25) (Fr.frac 47 49) LowPriceR7B96I46S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 523 leaves
def LowPriceR7B96I46S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 907 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2eec020c0bbc02c0bbb00cbc3aa0380e08fc300ec302e080ec0e0c20bbba080ec0a00bb0c383082ec20b082e082c0e0c3bba020b8082ec0a03b082c30e0c3ba0380ec20b0a0c20bbbbb080ec20c3b80b02e082c20bb082c20b820b082eec20cb0c3a02c3820b082ec320cbb820c3b0c3830ee0c3830ec30e0c3bb0c3830ec320c3b830e0c3b0c3830eee0c3830ec30e0c3b830e0b0c382ec30e0c3b0c3832e0c82c20bbb082c20b820b082ec30e0c3b820b082e082c3b0c832eec20cb0e082c820b2f082ea03823c08e03b082c30e03b820b082ee082c308e0bb830282e03bc230a0c3b082c23a082c20bb0c382c20ba08c2382c320bb0c832c3a08c23823c30a0dbbbb⟩

def LowPriceR7B96I46S14P105 : Quote := Quote.make 7 (Fr.frac 23 25) (Fr.frac 47 49) LowPriceR7B96I46S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 498 leaves
def LowPriceR7B96I47S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1153 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbb002c0c3bbc00cbc3baa00b00a003bb80b0c0e020bb80b0c20b83082eeec302e0830ec30e0c0bbb082c20b830e082c20bb0c3820b02eee080ec20f080ee80e0c3b02c20b820b082eec20c3b0830ee0c3820bc30e0c3bb082c20b8320cb082ee830e0c3b082c20b820b082ee0c3830ec20b082e0c23bb082c20b820b082ec3208f082e820b082e08c3b0c3832eef02c38320cb02ec0b830e0c3b082e0c3832c23b082eea00b80a03bc0b082c3082e0c23ba082c30c3a0c20bbb0380ec30e0c3b820b082ec30e0c3b0c82e082c20bb820b082e0c3b082c3830eec2320cb0a0c82c3ba08c0e03b8308ec20b0ca0c3b082c3a0382c21bbbbb⟩

def LowPriceR7B96I47S11P105 : Quote := Quote.make 7 (Fr.frac 47 49) (Fr.nat 1) LowPriceR7B96I47S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 514 leaves
def LowPriceR7B96I47S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1059 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0xc0c0bbb0200ec0bbc00bcbaa0200bb00ec0b0c0ba0802ec0b0c3a082c20c3bbb802e0c0e03bb0c20b80b082ec0e03b0c383082ee0c3830ec20b082e082c20bbb820b0380ee082c0e0bb0c3830ec20b082e082c20bb830e0c3b08c23830eeeec0b082e0c3820f082ec30e082c0bbb02c38320c3b082ee02c0b820b082ec202f082e820b082e082c20bb082c3820b0eec30e0c3b082e820b082e082c23b0c3830ee08c3830ec320cbb082c2820b0eef0832c8320cb2ea00e03b803a03bc03a023b082c20b83082ec0e0b0c382e082c20bba0380ec20b0c3a08c20bbb0c82c20b820b08ec230e0cb830e0b082ec20b20cba082c30e0b8308ec320b0ca08c27bbbb⟩

def LowPriceR7B96I47S12P105 : Quote := Quote.make 7 (Fr.frac 47 49) (Fr.nat 1) LowPriceR7B96I47S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 541 leaves
def LowPriceR7B96I47S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1789 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2eec020c0bbc202c0bbb00cbc0baa0380e08fc300ec302e080ec0e0c20bbba080ec0a03b0c383082ec20b082e082c0e03bba020b8082ec0a03b082c30e03ba0380ec20b0a0c20bbbbb080ec20c3b80b02e082c20bb082c20b8203b082eec20c3b0c3a082c0b820b082ec3202c3bb820c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e0b0c382ec30e0c3b0c3832e0c382c20bbb0832c20b8320cb082ec20b0e082c3b820b082e082c23b0c3832eec20cb0e082c2820b0ef082ea0382c08e03b082c30e03b820b082ee082c308e0bb830c23a03bc230a0c3b082c23a082c20bb0c3832c20ba08c2382c320bb08c832c3a08c2382c30a0dbbbb⟩

def LowPriceR7B96I47S14P105 : Quote := Quote.make 7 (Fr.frac 47 49) (Fr.nat 1) LowPriceR7B96I47S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 512 leaves
def LowPriceR7B96I48S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 11611 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b002c0c3bbc020cbc3ba80e00b80a03bf00a00bb80b0c0e020bb80b0c20b83082eeec302e080ec30e0c0bbb082c20cb830e082c20bb0c3820b082eee080ec20f080ee80e0c3b02c20b820b082eec20c3b0c830ee0c3820bc30e0c3bb0832c20b830e0c3b082ee830e0c3b082c20b820b082ee0c3830ec20b082e0c20bbb082c20b820b082ec32082f082e820b082e082c23b0c3832eef082c38320c3b02ec0b830e08c3b082e0c3832c20bb082ee80e082f082c3082e0c20bb820f0c380eee08c0e03b8308ef0380ec30e0c3b820b0382ec30e0c3b0c82e082c20bb820b082e0c3b082c23830eec20b20cb0a0c82c3b830e0f0c82e0382f082c3831eeeee⟩

def LowPriceR7B96I48S11P105 : Quote := Quote.make 7 (Fr.nat 1) (Fr.frac 49 47) LowPriceR7B96I48S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 530 leaves
def LowPriceR7B96I48S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4237 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xc0c0bbb0200ec0cbbc00bcba800ee00e03b803a03bf00ec30c0ba080ec0b0c3a082c20c3bbb802e0c0e03bb0c20b80b082ec0e03b0c383082ee0c3830ec20b082e082c20bbb820b0380ee082c0e0bb0c3830ec20b082e082c20bb830e0c3b08c20b830eeeec20b082e0c3820f082ec30e082c0bbb082c0b8320c3b082ee02c20b820b082ec2082f082e820b082e082c20bb082c3820b0eec20b0e083c3b0c832e820b082e082c20bb082c3830ee08c3830ec30e0cbb0c82c2820b0eef0832c8320cb2e830382e0382f082c20b83082ec0e0b0c382e082c20bb830e08f0c23830eee082c30e0b8308ef0c382c20b820b08ec20b0e0cb830e0b082ec20b20cb82308e08f0c836eeee⟩

def LowPriceR7B96I48S12P105 : Quote := Quote.make 7 (Fr.nat 1) (Fr.frac 49 47) LowPriceR7B96I48S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 552 leaves
def LowPriceR7B96I48S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1763 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x380e08ff0002eec020c0bbc202c0bbb0202cbc0ba82080ef00ec302e080ec0e0c0bbb83082e00b8082ef038302ec20b082e082c0e03bb83082e0382f082c0e03b820f082eeee0382c0e03b082c30e03b820b082ee082c308e0bb830c23a03bf080ec20c3b80b02e082c20bb082c20b820c3b0830eeec20c3b02c3a082c20b820b082ec30a082c3bb820c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e0b0c382ec30e0c3b0c3830ee0c382c320bbb0c830ec20b830e0c3b082ec20b0e082c3b8320b082e082c20bb082c3832eec20cb02e082c2820b0ef082e820f082e082f082c20b830ee08c2382f08c3832c320b8230ee08c2382f08c832c3820f09eeee⟩

def LowPriceR7B96I48S14P105 : Quote := Quote.make 7 (Fr.nat 1) (Fr.frac 49 47) LowPriceR7B96I48S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 528 leaves
def LowPriceR7B96I49S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 11689 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b002c20c3bbc020cbc0bba80e0380a03bf0200bb80b0c0e00bb80b0c20b83082eeec302e080ec30e0c0bbb080ec20cb8302e082c20bb02c3820b082eee080ec20b080ee80e03b02c30e820b082eec0e0c3b0c3830ee0c3830ec30e0c3bb0830ec20b830e0c3b082ee830e0c3b082c20b820b082ee0c3830ec20b082e08c20bbb082c30e820b082ec30e0cb082e820b082e082c20bb082c2830eeef082c38320c3b082ec20b820b0e082c3b082e08c3830ec20bb082ee82082f082c3082e0c20bb820f0c380eee08c0e03b8308ef0380ec30e0c3b820b0c382ec30e0c3b0c82e0c82c20bb820b082e0c3b082c23830eec20b20cb0a0c82c3b830e0f0c82e082f082c3831eeeee⟩

def LowPriceR7B96I49S11P105 : Quote := Quote.make 7 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR7B96I49S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 538 leaves
def LowPriceR7B96I49S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1059 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0xc0c0bbb02030ec20cbbc00bcba800ee00e03b80a03bf00ec30c0ba080ec0b0c3a082c203bbb802e0c203bb0c20b83082ec203b0c383082ee0c3830ec20b082e082c20bbb820b082e082c20bb0c3830ec20b082e082c20bb830e0c3b08c20b830eeeec20b082e0c3820b082ec30e082c20bbb082c0b830e02c3b0832ee082c2820b082ec20cb082e820b082e082c20bb082c2820b082eec20b0e082c3b0c832e820b082e082c20bb082c3820b0ee082c23830ec30e0cbb0c832c32820b08eef0c832c8320cb0ee830382e0382f08c20b83082ec0e0b0c380ee082c20bb830e08f0c23830eee08c30e0b8308ef0c382c20b820b082ec20b0e0cb830e0b0c82ec20b20cb82308e08f0c836eeee⟩

def LowPriceR7B96I49S12P105 : Quote := Quote.make 7 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR7B96I49S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 569 leaves
def LowPriceR7B96I49S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 347 1000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x380e08ff0002eec020c0bbc202c0bbb0202c3bc0ba82082f00ec302e082c0e0c0bbb8082e0380ef038302ec20b082e082c203bb83082e0382f082c0e03b820f082eeee0382c0e03b082c30e03b820b082ee08c308e0bb8023a0bf080ec20c0bb80b082e082c203bb082c20b820c3b0830eeec202c3b02c3a082c20b820cb082ec0b0a082c3bb820c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b80b082e08c23b0c3830eee0c3830ec30e0c3b830e0b0c382ec30e0c3b0c3830ee0c382c320bbb0c3830ec20cb830e0c3b0c82ec20b02e082c3b830e0cb082e082c20bb082c38230eeec320c3b02e0c82c2820b0ef0832e820f082e082f082c20b830ee08c2382f08c3832c320b82308ee08c2382f08c3832c20b820f09eeee⟩

def LowPriceR7B96I49S14P105 : Quote := Quote.make 7 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR7B96I49S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 537 leaves
def LowPriceR7B96I50S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 2353 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b002c20c3bbc020cbc0bba80e0380a03bf0200bb80b0c0e00bb83020b83082eeec302e080ec0e0c0bbb080ec20c3b8302e082c20bb02c3820b082eee082c20b080ee80e03b02c30e820b082eec0e0c3b0c3830ee0c3830ec30e0c3bb0c830ec20b830e0c3b0c82ee80e0c3b082c20b820b082ee0c3830ec20b082e08c20bbb082c30e820b082ec30e0c3b082e820b082e082c20bb082c28230eeef082c383202c3b082ec20b820b0e082c3b082e082c3830ec20bb082ee82082f082c3082e0c20bb820f0c380eee08c0e03b8308ef0380ec308e0c3b820b0c382ec230e0c3b0c832e0c382c20bb820b082e0c23b082c23830eec20b0a08cb0a0c82c3b830e0f0c82e082f082c3831eeeee⟩

def LowPriceR7B96I50S11P105 : Quote := Quote.make 7 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR7B96I50S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 555 leaves
def LowPriceR7B96I50S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 529 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0xc00bbb02030ec20cbbc00bcba800ee0203b80a03bf02c30c0ba080ec30c3a082c203bbb802e0c20bb0c20b83082ec203b0c0b83082ee0c3830ec20b082e082c20bbb80b082e082c20bb0c3830ec20b082e082c20bb830e0c3b08c20b8308eeeec20b0830ee0c3820b082ec30e082c20bbb082c0b830e02c3b0832ee082c30e820b082ec20c3b082e820b082e082c20bb082c32820b082eec20b02e082c23b0c832e820b082e082c20bb082c20b820b0ee082c20b8230ec230e0c3bb0c832c32820b08eef0c832c820b20cb0ee83082e0382f08c20b83082ec0e0b0c3830ee082c20bb830e08f08c23830eee08c30e0b808ef0c3832c320b820b082ec20b0e0cb8230e0cb0c82ec20b208cb82308e08f0c836eeee⟩

def LowPriceR7B96I50S12P105 : Quote := Quote.make 7 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR7B96I50S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 594 leaves
def LowPriceR7B96I50S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3411 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x380e08ff0002eec020c0bbc202c0bbb0202c3bc0ba82082f00ec302e082c0e0c0bbb802e0380ef03830ec0b082e082c20bb830e082f082c20b820f082eeee0382c0e03b082c0e0b820b082ee08c308e0bb8023a0bf080ec20c0bb80b082e082c203bb082c20b820c3b03830eeec202c0bb02c0ba082c20b820c3b082ec20b0a082c20bbb8203b0c3830ee0c3830ec30e0c3bb0c38302ec30e02c0bb820b082e082c20bb082c20b820b08eee0c3830ec30e0c3b80e0b0c382ec308e0c3b0c3830ee0c382c30e0bbb0c3830ec320c3b830e0c3b0c3832ec20b082e082c20bb830e0c3b0c82e082c20bb082c238230eeec3202c3b082e0c832c28320b0ef0832e820f082e082f082c20b830ee08c2382f08c23832c320b82308ee08c2382f082c3832c20b820f09eeee⟩

def LowPriceR7B96I50S14P105 : Quote := Quote.make 7 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR7B96I50S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 524 leaves
def LowPriceR7B96I51S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 959 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc020c3bc0cbba800bf00e80380eec03b0c0b8203b0c380b082eee0c203b8082e0c20bbc302e02c20bb082c0e0c3b80e0c3b0c3830eee083c0e03b83082e0c20bbc30e0c3b0c3830ee0c3820bc30e0c3bbbb0830ec20cb80b02e082c20bb02c3820b0eec0b2082cb830e0c3b0c3830ee0c3830ec30e0c3bb082c0b8320cb082ee0c3830ec30e0c3b830e0c3b0c3832ec320b08e082c3bb082c820b2ee83020b83082ee0c0e03b8308ef0c20b83082ec3082e0c3b082c20b820b082ee0c380ec308e0c3bb8308e0c3b082c30e0b820b082eec30e082f0c82e0c3832f082c3830ee082c20b820b0ef082c832e80e08f0c23830ee0c2382f0c3830ec20b820f0836eeeee⟩

def LowPriceR7B96I51S10P105 : Quote := Quote.make 7 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR7B96I51S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 549 leaves
def LowPriceR7B96I51S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 11839 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c3bbc020cbc0bba80e0380a0bf0300ee80b0c0e00bb83020b83082eeec302e080ec0e0c0bbb080ec20c3b8302e082c20bb02c0b820b082eee0c380e03bc20b080ee0820bc30e0c3bb80e0c3b082c20b820b082ee0c3830ec20b082e082c20bbbc0e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20cb830e0c3b0c832ee0c3820bc30e0c3b820b082e082c20bbc30e0c3b0c82e0c820bc20bbbb082c0b830e02c3b082ec20b820b0e082c3b082e082c38230ec20bb082ee82082f082c3082e0c20bb820f0c380eee0c0e0b8308ef0380ec3082e0c3b820b0c382ec20b08e0c3b0c3832e0c382c20bb820b082e0c23b082c20b830eec3208f08e0c82f082e830e0f0c82e082f082c382309eeeee⟩

def LowPriceR7B96I51S11P105 : Quote := Quote.make 7 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR7B96I51S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
