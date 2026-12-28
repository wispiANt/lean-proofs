module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 493 leaves
def LowPriceR8B96I55S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 5133 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc00f02ec02cbba83002ec300b80b08302eee038203bc203b0c20b820b03830eee0c0b83082ec203b0c3830ee0380ec30e0c3bbbb080ec20c3b8302e082c20bb02c0b820b082eec320832f0e80e0c3b0c3830ee0c38302ec30e082c20bbb0c830ec20b830e0c3b082ee0c20b80b082ec20b082e082c20bb83082e0c3b082c3830eec30e0c3b082e0c3832c20bbb0c832c8320cb2ee8080ee020b808ef0380ec0e03b0820bc30e0c3ba0382c3082e0c3bb80e03b082c30e0b820b082eec30e0c3b0c3832e0823c20bb0c82c20b820b0ee0c382c30e820b082ef0c82c820b2e80e0b0c23830ee0282f08c3830ec20b820b086eeeee⟩

def LowPriceR8B96I55S10P105 : Quote := Quote.make 8 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR8B96I55S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 505 leaves
def LowPriceR8B96I55S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 15347 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb00c03bbc002f02ec0bba803f00e800b8080eeec0e0c203bb02c203b80e0c20bb02c0b820b082eee082c30e0c20bb820b03c20ba082c3082e0c20bbbc20b080ee080ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e082f0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0832c20b80b0e082c20bb0c832ec0f2820cb082e0c3830ec20bb0c832e0c832c20b8320b082ec320cbb0c832ee8300e03b830382ee00a0b808ef082c308e0c3b820b0382ec20b082e08c20bb0c3820bc20ba0c3830ec30e0cbb823082e0c23b082c20b82308eec20b0e0c3b082e082c2832f0c82e80e0b0c382e082f082c382309eeeee⟩

def LowPriceR8B96I55S11P105 : Quote := Quote.make 8 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR8B96I55S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 546 leaves
def LowPriceR8B96I55S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10557 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0200ec20c3bbc00f0ec3ba80e03820bf00f0380b080eee8203b082c30c3a082c0e03bb80e03b082c0e0c3b820b0c380eeeec0b082e038302ec302e082c20bbb0830ec20cb80b02e082c20bb0c3820b0eee082c20b82082f0c3830eec20c3b0c3830ee0c3830ec30e0c3bb820b082e082c20bb0c3820bc30e0c3ba082c20b820b082ec20b082e082c20bbbc30e0c3b0832e0c3830ec30e0c3bb082c20b820b082ee0c3830ec320cb832082f082ec20b08e082c3bbb082c820cb0ec28320cb0e0c82c3b082ee80e082f0380ec20b0382e082c20bb820b0c2380eee0c0a0b80ef0c23830ec2308e0c3b820b082ec30e0cb0c3a082c23b82308e0c3b08c382ec20b0e082f0e82308e08f08c3836eeee⟩

def LowPriceR8B96I55S12P105 : Quote := Quote.make 8 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR8B96I55S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 671 leaves
def LowPriceR8B96I55S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 241 625, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f000eec0302ec200ec20c3bbb020832c0bbc02cba80f0c0e0c20bb820f02c203b820b0380eeee0c30c0e808ee0c0e0bb803a0bf02c203b80e0c0bb02c20b820b080eeec0b082e082c302e80e0c3b0c380b02eef0830ec20b80b02e0820bc20bb0c3820b082eee83082e082c20bb080ec30e0c3b80e0c3b0c20b83082eee082c20b823082ec30e03b0c20b830ee0382c30e03bbb02c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b082e082c20bb0820bc20ba082c20b820b082ec20b0e08c3bb820b082e082c20bb082c20b820b082ee0c3830ec30e0c3bb082c20b8230ec30e0cb830e0b082eeec20b02e0c3830ec20cbb0c820b0ee082c38230ec320cb820b0a082c3bc20b0e08c3bb082c820b2e8308e03b082c20b8308ee08c280ef082c20b82308ec20b082e0c3b820b082ee08c20b82f08c382c20b8230ec32820f09eeee⟩

def LowPriceR8B96I55S14P105 : Quote := Quote.make 8 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR8B96I55S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 500 leaves
def LowPriceR8B96I55S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 33579 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0c0bbba80200bb00ec0e0283082ef02c3820c3b02ee83080ee02c302e0c20bbb02c0e0c3b80e03b0c0b80b082eec320cb0a02c3820b0ec3b80e0c3b082c20b820b082ee0c20b83082ec20b082e082c20bbb082c3820b0ec3820b0e082c3b0eeee8080ef020b8080eec203b0c203b830380eee082c30380ee820b03830eef0c20b83082ec20b082e082c20bb8308e0c3b082c20b820b08eec20b0e08c3b0e0c832c3b830e0c3b0c3830ee0c3820bc30e0c3bb0c832c38320b0eee830380ee00e83082ef082c30e0c3b820b0380eec20b082e0c20bb083c3a0c3830ec320cbb820b0380ee08c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR8B96I55S7P105 : Quote := Quote.make 8 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR8B96I55S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 597 leaves
def LowPriceR8B96I56S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 22431 5000, Fr.frac 1 128, Fr.frac 248105823 268435456,
    0xbba8030308302ee80b0c03a0c203bb820b0c0e03b80b0c20b83082eeeee802f02c0e0280ef0380ec20b0c20b83082ee080ec3082e0c20bbb830e0c20bb0380ec3082e0c20bb80e0c3b0c20b83082eeee80e028082ef00b83082ec0a03b0c3830ec0b082e082c0e03bba0c0b83082ec20b083c0e0c3ba0380ec3082e0c20bbbb80b0380ee080ec302e0c20bbb0c20b820b0380eec30e0c3b082c20b820b080eee0c20b80b082ec20b03830ee0380ec30e0c0bbbb8203b0c383082ee0c38302ec0b082e082c0e0c3bbb082c203b820b0c3830eec30e0c3b0c20b820b082ee0c20b80b082ec20b080ee080ec30e0c3bbb80e0c3b0c0b80b082ee0c0b80b082ec20b0830ee03830ec30e0c0bbbb082c203b8271c79ec30e0c3b0c0b80b082ee1c279c2709e7b9eeeeeee⟩

def LowPriceR8B96I56S0P105 : Quote := Quote.make 8 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR8B96I56S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 506 leaves
def LowPriceR8B96I56S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 10409 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc00f02ec202cbba83002ec300b83080eee038203bc203b0c20b820b0380eee0c0b83082ec20b0c3830ee0380ec30e0c3bbbb080ec20c3b8302e082c20bb082c0b820b082eec320c832f0e820c3b0c3830ee0c38302ec0b02e082c20bbb0c3830ec20b830e02c3b0c832ee0c20b820b082ec20b082e082c20bb820b082e0c23b082c20b8230eec20b0e0c3b0c82e0c3830ec20bbb0c832c8320cb2ee8080ee020b808ef0380ec0a03b082c30e0c3ba0382c30a0c23bb80e03b082c30e03b820b082eec30e0c3b0c3830ee0c82c20bb0c82c20b820b0ee0c2832c30e820b082ef0c82c820b2e820b0c23830ee0282f08c3830ec20b820b086eeeee⟩

def LowPriceR8B96I56S10P105 : Quote := Quote.make 8 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR8B96I56S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 521 leaves
def LowPriceR8B96I56S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 7719 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb00c03bbc0802f02ec0cbba803f00e8038082eec0e0c20bb02c203b80e0c20bb02c0b820b082eee082c0e0c20bb820b02c20ba082c30a0c20bbbc20b080ee080ec30e0c3bb03830ec30e0c3b830e0c0bb0c380b0eee03830ec30e0c3b830e0c3b0c3830eec20b082e08c23b082c3830ee0c3830ec30e0c3bbbb0830ec20b80b02e082c20bb0c832ec0f28320c3b082e0c3830ec20bb02c820b2e0c3830ec20b8320b082ec320cbb0c832ee8300e03b83082ee00a0b808ef082c30e03b820b0382ec20b0c3a082c20bb0c382c320ba0c23830ec30a0cbb823082e0c23b082c20b82308eec20b08e0c3b0c82e082c2832f0c832e80e0b0c382e082f082c20b82309eeeee⟩

def LowPriceR8B96I56S11P105 : Quote := Quote.make 8 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR8B96I56S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 559 leaves
def LowPriceR8B96I56S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2631 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0200ec20c0bbbc00f0ec0bba80e03820bf00f0383080eee80b082c30c3a082c0a03bb80e03b082c0e03b820b0380eeeec0b080ee038302ec302e082c20bbb0830ec20cb80b02e082c20bb02c3820b082eee082c20b820b03830eec20c3b0c3830ee0c3830ec30e0c3bb820b0c3a082c20bb0c3830ec30e0c3ba082c20b823082ec20b0c3a082c20bbbc30e0c3b0c830ee0c3830ec30e0c3bb082c20b820b082ee0c3830ec30e0cb830e0b082ec20b082e082c3bbb082c3820cb0ec28320cb082e0c832c3b082ee80e082f0380ec20b0382e08c20bb820b0c2380eee0c0a0b80ef0c23830ec20b082e0c3b820b0c82ec230a0cb0c3a082c20bb820b082e0c3b08c3832ec20b0e082f082e82308e08f08c3836eeee⟩

def LowPriceR8B96I56S12P105 : Quote := Quote.make 8 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR8B96I56S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 511 leaves
def LowPriceR8B96I56S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 34577 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0c0bbba8000bb00ec0e0283082ef02c3820c3b02ee83080ee02c02e0c20bbb02c0e0c3b80e03b0c0b80b082eec320cb0a02c3820b0ec3b80e0c0bb082c20b820b082ee0c20b83082ec20b082e082c20bbb082c3820b0ec3820b0e082c3b0eeee8082f020b8080eec203b0c0e03b830380eee082c0b0380ee820b0c0e830eef0c20b83082ec20b082e082c20bb83082e0c23b082c20b820b082eec20b0e082c3b0e0c3832c3b830e0c3b08c3830ee0c3830ec30e0c3bb0c832c38320b0eee830380ee00e83082ef082c30e0c3b820b0c380eec20b0c3a08c20bb082c3a0c23830ec320cbb820b0380ee08c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR8B96I56S7P105 : Quote := Quote.make 8 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR8B96I56S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 792 leaves
def LowPriceR8B96I57S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 4669 1000, Fr.frac 1 256, Fr.frac 64444609 67108864,
    0xbba8030308302ee80b0c03a0c203bb820b0c0e03b80b0c20b83082eeeee80f02c0e080ef0380ec20b0c20b83082ee080ec3082e0c20bbb830e0c20bb0380ec3082e0c20bb80e0c3b0c20b80b0380eeeee80e028082ef00b83082ec0a03b0c3830ec20b0380ee082c0e03bba0c0b83082ec203b082c30e0c3ba0380ec30c3a02c20bbbb80b0380ee080ec302e02c20bbb0c20b820b0380eec30e0c0bb082c20b820b0380eee0c20b80b082ec20b0c3830ee03830ec30e0c20bbbb8203b0c383082ee0c38302ec20b082e082c0e0c3bbb082c203b8203b0c3830eec30e0c0bb02c20b820b082ee0c20b820b082ec20b03830ee03830ec30e0c3bbb830e0c3b0c20b820b082ee0c20b820b082ec20b03830ee03830ec30e0c0bbbb082c0e0c3b80e0c3b0c38302eec30e0c0bb0c20b820b082ee02c20b820b082ec20b0830ee03830ec30e0c3bbb830e0c0bb02c20b820b082ee02c20b820b080eec203b0c3830ee0c3830ec30e02c20bbbb082c0e0c3b81e71c79ec30e0c3b0c20b820b082ee1c279c2709e7b9eeeeeeee⟩

def LowPriceR8B96I57S0P105 : Quote := Quote.make 8 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR8B96I57S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 526 leaves
def LowPriceR8B96I57S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2111 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc00f02ec202cbba8300ec30383080eee038203bc203b0c20b820b0380eee0383082ec20b0c3830ee082c30e0c3bbbb080ec20c3b8302e082c20bb082c0b820b082eec320c832f0e820c3b0c3830ee0c383082ec0b082e082c20bbb0c3830ec20cb80b0e082c3b0c832ee02c20b820b082ec20b082e082c20bb820b082e0c20bb082c20b820b08eec20b0e082c3b0c832e08c3830ec20bbb02c820b2c82320cb2ee8080ee020b808ef0380ec0a03b082c30e0c3ba0382c230a0c20bbb80e03b082c30e03b820b082eec30e0c3b0c3830ee0c382c320bb0c82c20b820b0ee0c2830ec230e820b082ef0c82c820b2e820b0c20b830ee0282f082c23830ec20b820b086eeeee⟩

def LowPriceR8B96I57S10P105 : Quote := Quote.make 8 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR8B96I57S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 546 leaves
def LowPriceR8B96I57S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 621 400, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb00c03bbc20802f02ec0cbba803f00e8038082eec0e0c20bb02c203b80e0c20bb02c0b820b082eee082c0e0c20bb820b0c20ba082c30a0c20bbbc20b080ee080ec30e0c3bb03830ec30e0c3b830e02c20bb02c3820b082eee03830ec30e0c3b830e0c3b0c3830eec20b082e082c20bb082c20b820b0ee0c3830ec30e0c3bbbb0830ec20b820b02e082c20bb0c80b2ec20f2830e0c3b082e0c3830ec20cbb082c820b2e0c3830ec20b830e0cb082ec20b20cbb0c832ee8300e03b8082ee00a0b808ef082c30e03b820b0382ec20b0c3a082c20bb0c382c30e0ba0c23830ec230a0c3bb823082e0c23b082c20b82308eec20b08e08c3b0c82e082c2832f0c832e80e0b0c382e082f082c20b82309eeeee⟩

def LowPriceR8B96I57S11P105 : Quote := Quote.make 8 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR8B96I57S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 573 leaves
def LowPriceR8B96I57S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2621 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0200ec20c0bbbc2080f0ec0bba80e03823f00f0383082ee80b082c303a02c203bb8203b082c0e03b820b0380eeeec0b080ee038302ec302e082c20bbb0830ec20c3b80b082e080ec20bb02c3820b082eee02c20b820b03830eec20c3b0c3830ee0c3830ec30e0c3bb820b0c3a082c20bb0c3830ec30e0c3ba082c20b823082ec20b0c3a082c20bbbc30e0c3b0c3830ee0c3830ec30e0c3bb0832c20b8320cb082ee0c3830ec30e0c3b830e0cb0c82ec320b082e082c23bbb082c38320cb082ec328320cb082e0c832c23b082ee80e08f0380ec20b0382e08c20bb820b0c2380eee0c0a0b80ef0c23830ec20b082e0c3b820b0c382ec230a0c3b08c3a082c20bb820b082e0c3b08c3832ec20b0e082f082e82308e08f08c3836eeee⟩

def LowPriceR8B96I57S12P105 : Quote := Quote.make 8 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR8B96I57S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 525 leaves
def LowPriceR8B96I57S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 35637 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0c0bbba8000bb00ec0e0283082ef02c3820c3b02ee83080ee02c02e0c20bbb02c0e0c3b8203b0c20b80b082eec320cb0a02c3820b0ec0bb80e0c0bb082c20b820b082ee0c20b83082ec20b082e082c20bbb082c3820b0ec20b820b0e082c3b08eeee8082f020b8080eec203b0c0e03b830380eee082c20b0380ee820b0c0e830eef0c20b83082ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b0e082c3b0e082c3832c3b8308e0c3b082c23830ee0c3830ec30e0c3bb0c832c38320cb0eee830380ee00e8082ef082c30e0c3b820b0c380eec20b0c3a082c20bb082c3a08c20b830ec320cbb820b0380ee08c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR8B96I57S7P105 : Quote := Quote.make 8 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR8B96I57S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 832 leaves
def LowPriceR8B96I58S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 48671 10000, Fr.frac 1 256, Fr.frac 257469037 268435456,
    0xbba80030802ee80b0c0f038302ee820b0c0e03b80b0c20b83082eeeee80f02c0e0c0bb0380ec20b0c20b83080eee080ec30380ee0c0e03bbb830e0c20bb0380ec30380ee0c0e03bb80e0c3b082c0e03b820b0380eeeee80e0203bb00b83082ec3080ee0c20b83082ef0c3830ec20b0380ee082c30e0c3bb83082e03830ef080ec30e0c3b80e082f0c3830eeee80b0380ee080ec302e02c20bbb02c20b820b03830eec30e0c20bb082c0e03b820b03830eee0c20b820b082ec203b0c3830ee03830ec3082e02c20bbbb8203b0c0b83082ee0c38302ec20b080ee082c0e0c3bbb082c0e03b8203b0c38302eec30e0c20bb082c20b820b080eee02c20b820b082ec203b0c3830ee03830ec30e0c20bbbb830e0c3b0c20b820b082ee0c20b820b082ec20b03830ee03830ec30e0c20bbbb082c0e0c3b80e0c3b0c383082eec30e0c20bb082c20b820b082ee082c20b820b082ec20b03830ee03830ec30e0c0bbbb830e0c20bb082c20b820b080eee082c20b820b080eec203b0c3830ee0c3830ec302e02c20bbbb080ec30e0c3b9c30e0c20bb02c20b820b082ee79eeeeeeee⟩

def LowPriceR8B96I58S0P105 : Quote := Quote.make 8 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR8B96I58S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 533 leaves
def LowPriceR8B96I58S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 21407 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc00b02ec202cbba800ec30383080eee0380ec203b0c20b820b080eee038302ec20b0c3830ee082c30e0c3bbbb080ec0f02e8302e082c20bb082c20b820cb082eec32083c3b0e8203b0c3830ee0c383082ec20b082e082c20bbb0c3830ec20cb820b0e082c0bb0c832ee02c20b820b082ec20b082e082c20bb820b082e08c20bb082c20b820b082eec20b08e082c3b0c832e082c3830ec320bbb082c820b2c820b20cb2ee8080ee00e808ef0380ec3082e0382f082c30e0c3b820f0382ee80e03b082c30e03b820b082eec30e0c3b0c3830ee0c382c320bb0c3832c20b820b08ee083c20b820bc230e0cbb0c832c820b2e820b0c20b830ee0c23b082c23830ec230e820b086eeeee⟩

def LowPriceR8B96I58S10P105 : Quote := Quote.make 8 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR8B96I58S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
