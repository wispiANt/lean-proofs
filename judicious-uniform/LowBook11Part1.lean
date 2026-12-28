module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 2253 leaves
def LowPriceR10B79I52S0P100Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 5491 625, Fr.frac 1 512, Fr.frac 260322215 268435456,
    0x3ba800c002ee00bc300b830380eee080ec0b0c203b83038302eee0380ec20b0c203b830380eee0380ec0b0c383082ee082c3082e0c0e03bbbbbbba80200bb080ec203b0c380a03bc0e0c3b0380ec30380ee0c0e03bb80e03b082c30e0c3b820b0c38302eeee0c383082ec0e03b082c3082e0c20bb820b0c20b83082eee0c3830ec20b0c20b83082ee0380ec3082e0c20bbbbba0380ec0e03b0380ec30e082f0380ec3082e0c20bb80e03b0c20b83082eee80e03b082c30c20ba0c0a03bb820b0c0e03b830380eeeee0380ec0e03b082c30380ee0c0e03bb820b0c0e03b830380eeee0380ec20b0c0e0b83082ee082c3082e0c20bbbbbb802e0c20bb020b83082ec0e03b0380ec20b0c20b83082ee082c3082e0c20bbb80e03b082c3082e0c20bb820b0c3830eeee0c3830ec0e03b082c30e03b820b0380eee0380ec20b0380ee082c0e03bbbb83082e0c20bb0c383082ec0e03b0c0e03b83082ee0380ec3082e0c20bbb83082e0c20bb0380ec3082e0c20bb80e03b0c20b83082eeeeee8200bb028082ec30380ee082c30e0c0bbb0c20b80b0380eec3082e0c20bb0382c3082e0c3b820b0c3830eee0c20b83082ec20b0c3830ee082c30e0c3bbb820b0380ee082c30e0c3bb0c20b83082ec203b0c3830ee0380ec30e0c3bb83082e082c20bb0380ec30e0c3b80e0c3b0c3830eeeee83080ee082c02e0c20bbb082c3082e820b0c283082eec0e03b0c38302ee0c3830ec3082e082c20bbb082c20b820b0380eec30e0c3b0c3830ee0c3830ec302e0c20bbb8203b0c3830ee03830ec30e0c3bb0c3830ec0b082e082c20bb8302e02c20bb082c20b820b080eeeee8203b0c20b80b082ee0383082ec20b080ee082c30e0c0bbbb0380ec20f03830ee80e0c3b02c20b820b082eec30e0c3b0c383082ee0c380e0c3bc20b082e083c203bbb082c20b820b080eec203b0c3830ee0c3830ec30e0c3bb8203b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c0bb830e0c20bb02c20b820b082eeee8302e0c20bb082c203b820b03830eee082c20b820b080eec0e03b0c38302ee0c3830ec0b082e082c20bbbb0c3830ec3082e082c20bb8302e0c20bb082c20b820b080eeec30e082f0c380f082ee080ec30e0c3b830e0c3b0c0b83082eef082c20b820b082ec20b080ee03830ec30e0c3bb8202f0c3830ee082c20b820b082ef0c3830ec30e0c3b830e080ef0c0b820f082eeee820b082e082c20bb082c0e0c3b80e0c3b0c3830eee082c203b8203b0c3830eec30e0c3b0c20b820b082ee0c0b80b082ec20b082e082c20bbbb0c38302ec20b082e082c20bb80b082e082c20bb082c20b820b0380eeec20b082e082c0e0c3bb0c3830ec30e0c3b830e0c3b0c20b820b082eee03830ec30e0c3b830e0c3b0c0b80b082eec302e02c20bb082c20b820b082ee082c20b820b082ec20b080ee082c30e0c3bbbb820b082e082c203bb080ec30e0c3b830e0c3b0c383082eee080ec30e0c3b80e0c3b0c38302eec30e0c0bb082c20b820b082ee02c20b820b082ec20b082e082c203bbbb1c79c2709e79c2709e7039c30e79e79eeeeeeeee⟩

def LowPriceR10B79I52S0P100 : Quote := Quote.make 10 (Fr.frac 52 27) (Fr.frac 53 26) LowPriceR10B79I52S0P100Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 378 leaves
def LowPriceR10B96I47S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14719 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b002c0bbc02cbaa0030802ee8302c02e0c20bb820b02c203b820b0380eeeec0e082c20c3bb02c3820c3b082ee0c380a0c3bc0b082e082c20bb83082e0c20bb082c2820b082ee0c20b8308ec20b082e082c23bbc20b02e082c20bb0c830ee082c20b820b0a0c3bc30e0c3bbb080b2c820b2082cb0eea083c30382c20b082e0c20bba0c30c23a0c20bbb0c380ec30e0c3b820b082ec320b082e082c23b82308e0c3b08c382ec232082f0ea0c08e0b80a0bc230a0cb0ca082c21bbbbb⟩

def LowPriceR10B96I47S12P105 : Quote := Quote.make 10 (Fr.frac 47 49) (Fr.nat 1) LowPriceR10B96I47S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 428 leaves
def LowPriceR10B96I47S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 74 125, Fr.frac 176338579 268435456, Fr.nat 0,
    0xec02c0c0bbb00cbc0baa0c0203ba00c20ba003a0c20bbbb00b820b08302eec0e0c3820b082ef0c82082f082ee80e0c20bb082c20b820b0830eee02c20b820b082ec203b0c3830ee0382c30e0c3bbb082c20b830e0c3b0c3830eec20b082e0832c20bb830e0c3b0c3830ee0c3830ec30e0cbb0c832c20b820b082eeec202c3b02e0820bc3820b20cbc20bb0832ea030c20b8082ee00e0bb80282e0bc0a03b082c20ba0382c30a03bb082c20b820b08ec20b08e08c3ba082c20b8308ec20b0a08c3bb0c82c238230ec32a082c20b823c20b0a0dbbbb⟩

def LowPriceR10B96I47S14P105 : Quote := Quote.make 10 (Fr.frac 47 49) (Fr.nat 1) LowPriceR10B96I47S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 381 leaves
def LowPriceR10B96I48S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14771 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b002c0bbc02cba8083f030802ee830c02e0c20bb820b02c20b820b082eeec30e082c20c3bb02c0b820c3b0832ee0c380a0c3bc0b082e082c20bb83082e0c20bb082c2820b082ee0c20b8308ec20b082e082c20bbbc20b082e082c20bb0c3820b0ee082c20b820b0a08c3bc20b0e0c3bbb080b2c820b2082cb0ee820f082c20b082e0c20bb820f0c2380eee0c08e0b80a0bf0c380ec30e0c3b820b082ec320b082e082c23b82308e0c3b08c3832ec232082f0e820f08e08f0c831eeeee⟩

def LowPriceR10B96I48S12P105 : Quote := Quote.make 10 (Fr.nat 1) (Fr.frac 49 47) LowPriceR10B96I48S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 437 leaves
def LowPriceR10B96I48S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1173 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf00ec02c0c0bbb002cbc0ba80203b830c20b83080eeee03020b8082ee00e0bb80282e0bf00b820b08302eec30e0c3820b082ef0c382082f082ee80e0c20bb082c20b820b0830eee0c20b83082ec203b0c3830ee0382c30e0c3bbb082c20c3b830e0c3b0c3830eec20b082e0c830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b8320b082eeec202c3b082e0820bc20b820b0e08cbc320cbb0832e83082e082f082c20b823082ee082c20b8308ef082c20b820b08ec20b082e08c3b830e08f082ee082c20b823f0c82c238230ec328320f09eeee⟩

def LowPriceR10B96I48S14P105 : Quote := Quote.make 10 (Fr.nat 1) (Fr.frac 49 47) LowPriceR10B96I48S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 396 leaves
def LowPriceR10B96I49S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2963 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c0bbc02cba803f030802ee830c02e0c20bb820b0c20b820b082eeec302e082c20c3bb02c0b820c3b0832ee0c380a0c3bc20b082e082c20bb83082e0c20bb082c30e820b082ee0c20b8308ec20b082e082c20bbbc20b082e082c20bb02c3820b0ee0c82c20b820b0a082c3bc20b0e08c3bbb0c820b2c820b0e082c3b0ee820f082c23082e0c20bb820f0c2380eee0c08e0b80a0bf0c380ec2308e0c3b820b082ec30e0cb082e082c20bb823082e0c3b08c3832ec232082f0e820f08e08f0c836eeee⟩

def LowPriceR10B96I49S12P105 : Quote := Quote.make 10 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR10B96I49S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 451 leaves
def LowPriceR10B96I49S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1161 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf00ec00ec02c0bbb0202c3bc0ba80203b830c20b83080eeee0020b808ee00e0bb80282e0bf0c0b820b08302eec30e0c0b820b082ef0c382082f082ee80e0c20bb082c20b820b0380eee0c20b83082ec20b0c3830ee082c30e0c3bbb080ec20c3b830e0c3b0c3830eec20cb082e0c3830ec20bb8302e0c3b082c38230ee0c3830ec30e0c3bb0c3830ec20b830e0cb082eeec32082c3b082e0820bc20b820b0e082c3bc320cbb0832e83082e082f082c20b82308ee082c20b8308ef082c20b820b08ec20b082e08c3b830e08f082ee08c20b823f0c82c20b8230ec328320f09eeee⟩

def LowPriceR10B96I49S14P105 : Quote := Quote.make 10 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR10B96I49S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 363 leaves
def LowPriceR10B96I50S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 20991 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc030ec0bba80f08080eec200bb0c0b8203b0380b02eee0c203b830c3a0c20bbc302e02c20bb082c20b820c3b0830eee082c203b820f0382ec30e0c3b0c3830ee0c3830ec30e0bbbb02c283202c3b082ec32820b082e082c20bb0c832e0c82c20b820b082ec320cbb0c832ee800b808ee020b820bf0c20b83082ec3082e0c3b0823c20ba0c382c30e0bb83082e03b082c20b82308eec20b0e0c3b082e082c2832f0c82e820f0c382e0382f082c382309eeeee⟩

def LowPriceR10B96I50S11P105 : Quote := Quote.make 10 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR10B96I50S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 403 leaves
def LowPriceR10B96I50S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 297 200, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c0bbc02cba803f03080ee830c0a0c20bb820b0c20b83082eeec302e082c20c3bb02c0b8202c0bb0830eee0c380f082ec20b082e082c203bb83082e0c20bb03820bc30e0c3ba0c20b8308ec20b082e082c20bbbc20b082e0832c20bb082c3820b0ee0c3832c20b82082f082ec20b0e082c3bbb0c820b2c2820b0e082c3b0ee820f082c3082e0c20bb8230c2380eee0c08e0b80a0bf0c380ec2308e0c3b820b082ec30e0cb0c3a082c20bb820b082e0c3b08c3832ec20b0e082f0e820f082e08f08c3836eeee⟩

def LowPriceR10B96I50S12P105 : Quote := Quote.make 10 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR10B96I50S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 476 leaves
def LowPriceR10B96I50S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 5739 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf00ec00ec02c0bbb0202c3bc0ba80203b83020b83082eee0020b808ee00e0bb8082e0bf0c0b820b038302eec30e0c2820b082ef02c3820c3b0830eee80e0c0bb082c20b820b0380eee0c20b83082ec20b0c3830ee082c30e03bbb080ec20c3b830e0c3b0c3820b082eec20c3b0c3a0c380b0ec320cbb83082e0c23b082c20b820b082ee0c3830ec30e0c3bb082c3830ec320cb830e0cb082eeec32082c0bb0832e0c830ec20b820b0a082c3bc320cbb0c832e8308e082f082c20b82308ee082c20b8308ef0382c20b820b082ec20b082e08c3b830e08f082ee08c20b823f08c832c20b820b0ec328320f09eeee⟩

def LowPriceR10B96I50S14P105 : Quote := Quote.make 10 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR10B96I50S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 372 leaves
def LowPriceR10B96I51S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 5293 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc030ec0bba8308080eec203b0c0b8203b0380b02eee0c203b8303a0c20bbc302e02c20bb082c20b820c3b0c3830eee082c203b820f0382ec30e0c3b0c3830ee0c3830ec30e0cbbbb082c2830e082c0bb0832ec32820b082e0832c20bb0c832e0c832c20b820b082ec320cbb0c832ee80380ee020b80ef0c20b83082ec3082e0c23b0820bc20ba0c382c30e0cbb83082e03b082c20b82308eec20b08e0c3b0c82e082c2832f0c82e820f0c382e0382f082c382309eeeee⟩

def LowPriceR10B96I51S11P105 : Quote := Quote.make 10 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR10B96I51S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 412 leaves
def LowPriceR10B96I51S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14877 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c0bbc032cba803f03080ee830c0a020bb820b0c20b83082eeec302e082c20c0bbb02c0b830e02c0bb0830eee0c383082ec20b082e082c20c3bb83082e0c20bb03820bc30e0c3ba0c20b8308ec20b082e082c20bbbc20b082e0830ec20bb082c3820b082ee0c3830ec320b832082f082ec20b08e082c3bbb0c820b0ec28320cb0e0c82c3b0ee80f082c3082e0c20bb8230c382ee008e0b80ef0c380ec2308e0c3b820b082ec230e0cb0c3a082c20bb820b082e0c3b08c3832ec20b0e082f0e820f082e08f08c3836eeee⟩

def LowPriceR10B96I51S12P105 : Quote := Quote.make 10 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR10B96I51S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 507 leaves
def LowPriceR10B96I51S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1417 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf00ec00ec02c0bbb0202c0bbc0ba80203b83020b83082eee0020b80ee020bb803a0bf0c0b820b038302eec30e02c2820b082ef02c0b820c3b0830eee80e0c0bb082c20b820b080eee0c20b83082ec20b0c3830ee082c30e03bbb080ec30e0c3b830e0c0bb02c0b820b082eec30e0c3b03c3a02c3820b082ec30e0c3bb83082e0c20bb082c20b820b082ee0c3830ec2308e0c3bb082c20b820b0ec30e0cb830e0c3b0c82eeec30e0832c20bb0832e0c3830ec20b820b0a082c23bc0b20cbb0c820b2e8308e082f082c20b8308ee08c20b808ef0382c320b820b082ec20b082e08c23b830e08f0c82ee08c20b82f08c3832c20b820b0ec328320f09eeee⟩

def LowPriceR10B96I51S14P105 : Quote := Quote.make 10 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR10B96I51S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 358 leaves
def LowPriceR10B96I52S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 28193 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3c0302ec0cbba802c0802ee03c0b038302ee080ec3082e0c20bbbb02c30e80e0c0bb0c3820b082eec203cb2820b082e080ec30e0c3bb082c20b830e0c3b082ee03830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bbb0c832c8320cb2ee802e0380ef082c20b0c20ba082c0e03bb820b0c20b83082eec30e0b0c3832e083c20bb0c82c20b820b0ee0c382c30e820b082ef0c82c820b2e820f0c2380ee02382f08c3830ec20b820f0836eeeee⟩

def LowPriceR10B96I52S10P105 : Quote := Quote.make 10 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR10B96I52S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 385 leaves
def LowPriceR10B96I52S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 21349 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc030ec0bba8308080eec03b0c0b8203b0380b082eee0c203b8303a0c20bbc302e02c20bb082c20b820c3b0c3830eee082c203b820f0382ec30e0c3b0c3830ee0c3830ec30e0c3bbbb082c2830e082c0bb0832ec0b2820b082e0c830ec20bb0c80b2e0c3832c20b8320b082ec320cbb0c832ee80380ee020b80ef0c20b83082ec3082e0c23b0820bc20ba0c380ec30e0c3bb83082e03b082c20b82308eec20b08e08c3b0c82e082c2832f0c832e820f0c382e0382f082c20b82309eeeee⟩

def LowPriceR10B96I52S11P105 : Quote := Quote.make 10 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR10B96I52S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 431 leaves
def LowPriceR10B96I52S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 931 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c0bbc032cba803f03080ee830c0a020bb80b0c20b83082eeec302e082c20c0bbb02c20b830e02c0bb0c80b0eee0c383082ec20b082e082c20c3bb8302e0c20bb03820bc30e0c3ba0c20b830ec20b082e082c20bbbc20b082e0c3830ec20cbb082c20b820b082ee0c3830ec320cb830e082f082ec20b082e082c23bbb02c820b0ec28320cb0e0c832c3b082ee80f082c3082e0c20bb8230382ee008e0b80ef0c380ec23082e0c3b820b0c382ec20b0e0c3b08c3a082c20bb820b082e0c3b082c3832ec20b0e082f0e820f082e08f08c3836eeee⟩

def LowPriceR10B96I52S12P105 : Quote := Quote.make 10 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR10B96I52S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 528 leaves
def LowPriceR10B96I52S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 699 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf00ec00ec02c0bbb0202c0bbc0cba8003b8300b83082eee002380ee020bb803a0bf0c0b820b038302eec302e02c2820b082ef02c0b820c3b0830eee80e03b02c20b820b080eee0c20b83082ec20b0380ee082c0e0bbb080ec30e0c3b830e0c0bb02c20b820b082eec30e02c0bb083c0ba082c20b820b082ec0b0e082c3bb83082e0c23b082c20b820b082ee0c3830ec2308e0c3bb082c20b820b082ec230e0c3b8230e0c3b0c382eeec0b0e0832c20bb080b2e0c3820f0ec20cb820b0ca082c20bbc20b0e08c3bb02c820b2e830e082f082c20b8308ee08c20b80ef082c30e0b820b082ec20b082e08c23b830e08f0c82ee08c20b82f082c3832c20b820b08ec2328320f09eeee⟩

def LowPriceR10B96I52S14P105 : Quote := Quote.make 10 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR10B96I52S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 366 leaves
def LowPriceR10B96I53S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 28603 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3c0302ec0cbba802c0802ee03c3038302ee080ec3082e0c20bbbb02c30e80e0c0bb0c2820b082eec202cb2820b082e080ec30e0c3bb0832c20b830e0c3b0832ee03830ec30e0c3b830e0c3b0c3830eec30e0c3b0c832e0c3830ec20bbb0c820b2c820b20cb2ee80e0380ef02c20b0c20ba082c0a03bb820b0c20b83082eec30e0b0c3830ee082c20bb0c82c20b820b08ee0c282c30e820b082ef0c82c820b2e820f0c2380ee02382f08c23830ec20b820f0836eeeee⟩

def LowPriceR10B96I53S10P105 : Quote := Quote.make 10 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR10B96I53S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 394 leaves
def LowPriceR10B96I53S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 21521 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc00b0ec0bba8308080eec03b0c0b8203b0380b082eee0c203b803a0c20bbc302e02c20bb082c20b8203b0c3830eee082c203b820b0382ec30e0c3b0c3830ee0c3830ec30e0c3bbbb082c32830e082c20bb0832ec0b2820b082e0c3830ec20bb02c820b2e0c3830ec20b8320cb082ec20b20cbb0c832ee80380ee020b80ef0c20b83082ec30a0c23b0382c320ba0c380ec30a0c3bb83082e03b082c20b82308eec20b082e08c3b0c82e082c28232f0c832e820f0c382e0382f0c82c20b82309eeeee⟩

def LowPriceR10B96I53S11P105 : Quote := Quote.make 10 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR10B96I53S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
