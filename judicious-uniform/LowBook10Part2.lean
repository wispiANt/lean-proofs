module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 478 leaves
def LowPriceR9B96I49S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1267 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f002ec00ec02c0bbb0202c3bc0ba830200bb80f02c203b820f03830eeee0c30c20b83082ee0c0e0bb80282e0bf02c20b8203b0c0b80b082eec302e02c20b820b082ef02c382082f082ee83082e082c20bb082c20c3b80e0c3b0c3830eee082c20b820b082ec30e0c3b0c3830ee0c382c30e0c3bbb0c3830ec320c3b830e0c3b0c3830eec20cb082e0c832c20bb830e0c3b0c3830ee0c3830ec30e0bb0c832c20b820b082eeec32082c3b082e0820bc0b820b20cbc320cbb0832e823082e082f082c20b82308ee082c20b830ef082c20b82308ec20b0e0cb820f082ee08c20b823f0c82c238230ec32820f09eeee⟩

def LowPriceR9B96I49S14P105 : Quote := Quote.make 9 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR9B96I49S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 408 leaves
def LowPriceR9B96I50S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4481 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bbc030ec0bba803f00e8038082eec20c0bb02c0b820c0bb0c380b082eee083c0e0c0bb820b0280ee082c0e03bbc0b082e082c0e0c3bb082c20b830e0c3b0c830eee082c30e0c3b820b0c3a082c20bbc30e0c3b0c3832e0c3832c320bbbb082c0b83202c3b082ec32820b02e082c20bb0c832e082c20b820b0ec320bb0832ee83020b8082ee00e0b808ef082c0e03b820b082ec3082e0c3b082c2830ee0c382c320bb83082e0c3b082c20b8230eec230e082f082e08c832f082e80e0f0c382e0382f082c382309eeeee⟩

def LowPriceR9B96I50S11P105 : Quote := Quote.make 9 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR9B96I50S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 444 leaves
def LowPriceR9B96I50S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6379 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c0bbc032cba8203820bf00f08302ee80b082c3082e02c203bb80e03b082c0e03b820b0380eeeec302e0830ec30e02c0bbb02c0b830e02c0bb0832ee02c20b830a0c20bbc20b082e0830ec30e0c3bb820b082e082c20bb082c30e820b082ee08c20b83082ec20b082e082c23bbc20b082e0832c20bb02c3820b0ee0c82c20b820b0a0c3bc20b0e0c3bbb0c820b2c820b0e082c3b0ee80e08f0380ec20b0382e08c20bb820f0c2380eee0c08e0b808ef0c3830ec30e0c3b820b082ec320b082e082c23b82308e0c3b0c382ec232082f0e82308e08f0c836eeee⟩

def LowPriceR9B96I50S12P105 : Quote := Quote.make 9 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR9B96I50S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 501 leaves
def LowPriceR9B96I50S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 5003 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f002ec00ec02c0bbb0202c3bc0ba830200bb80f0c203b820f0380eeee0c30c20b83082ee0c0e0bb8023a0bf02c20b8203b0c0b80b082eec0f02e02c20b820b082ef02c0b82082f0832ee83082e02c20bb082c20c3b80e03b0c3830eee082c20b820b082ec30e0c3b0c3830ee0382c30e0c3bbb0c3830ec30e0c3b8302e082c20bb02c3820b0eec320c3b082e0c3830ec20bb820b082e0c3b08c3830ee0c3830ec30e0cbb0c3832c20b820b082eeec32082c0bb082e0820bc20b820b0e08cbc320cbb0c832e823082e082f082c20b82308ee082c20b830ef082c20b82308ec20b08e0c3b820f082ee08c20b82f0c82c238230ec32820f09eeee⟩

def LowPriceR9B96I50S14P105 : Quote := Quote.make 9 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR9B96I50S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 421 leaves
def LowPriceR9B96I51S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 18069 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bbc00f0ec0bba803f00e8038082eec20c0bb02c20b820c0bb0c3820b082eee03c0e0c0bb820b0280ee082c0e03bbc0b082e082c203bb082c20b830e0c3b0c3830eee082c30e0c3b820b0c3a082c20bbc30e0c3b0c3830ee0c3830ec320bbbb082c0b830e082c3b082ec32820b082e082c20bb0c832e082c20b820b08ec320cbb0c832ee83020b8082ee020b808ef082c0e03b820b082ec23082e0c23b082c28230ee0c382c30e0bb83082e0c3b082c20b82308eec230e082f082e08c832f082e80e0f0c382e0382f082c382309eeeee⟩

def LowPriceR9B96I51S11P105 : Quote := Quote.make 9 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR9B96I51S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 453 leaves
def LowPriceR9B96I51S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12771 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c0bbc032cba820820bf00f08302ee80b02c3082e02c203bb80e03b082c0e03b820b0380eeeec302e0830ec30e02c0bbb082c0b830e082c0bb0c830eee02c20b830a0c20bbc20b082e03830ec30e0c3bb820b082e082c20bb082c30e820b082ee08c20b83082ec20b082e082c20bbbc20b082e0c830ec20bb082c3820b0ee0c832c20b820b0a08c3bc20b0e0c3bbb0c820b2c2820b0e082c3b0ee80e0f0380ec20b0382e08c20bb820f0c2380eee0c08e0b80ef0c3830ec30e0c3b820b082ec320b082e082c23b82308e0c3b08c382ec232082f0e82308e08f0c836eeee⟩

def LowPriceR9B96I51S12P105 : Quote := Quote.make 9 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR9B96I51S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 530 leaves
def LowPriceR9B96I51S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4933 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f000eec002ec202c0bbb0202c3bc0ba830200bb80f0c203b820f0380eeee0c30c20b8082ee0c0e0bb8023a0bf02c20b8203b0c0b80b082eec0f02e082c20b820b0830eef02c0b832082f0830eee83082e02c20bb082c20c3b8203b0c3830eee082c20b820b082ec0e03b0c3830ee0382c30e0c3bbb0c3830ec30e0c3b80b082e082c20bb082c20b820b082eec30e0c3b0832e0c3830ec320cbb820b082e08c23b082c20b8230ee0c3830ec30e0c3bb0c3830ec320b8320b082eeec30e082c0bb0832e0c820bc20b820b0e082c3bc320cbb0c832e83082e082f082c20b82308ee082c20b830ef082c20b82308ec20b08e0c3b820f082ee08c20b82f0c82c238230ec32820f09eeee⟩

def LowPriceR9B96I51S14P105 : Quote := Quote.make 9 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR9B96I51S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 399 leaves
def LowPriceR9B96I52S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1496 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc0302ec0cbba800ec30383080eee0820bc203b0c0b80b082ee03830ec20b0380ee082c0e03bbbb02c20b830e02c20bb0c3820b082eec20832f2820b0830ee03830ec30e0c3bb0832c20b830e0c3b082ee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3832c20bbb0c832c8320cb2ee8082e020b808ef082c20b083c0e0ba082c30e03bb820b082c20b83082eec30e03b0c382e083c20bb082c238230ee0c82c30e820b082ef0c82c8232e820f0c2380ee02382f08c3830ec20b820f0836eeeee⟩

def LowPriceR9B96I52S10P105 : Quote := Quote.make 9 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR9B96I52S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 430 leaves
def LowPriceR9B96I52S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 18209 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bbc00f0ec0bba80f00e803802eec20c0bb02c20b820c0bb0c3820b082eee02c0e0c0bb80b0c20ba082c0e03bbc0b082e082c203bb080ec20c3b830e0c3b0c3830eee082c30e0c3b82082f0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbb082c0b830e082c0bb0832ec32820b082e0c832c20bb0c832e0c832c20b820b082ec320cbb0c832ee8020b8082ee020b808ef082c0e03b820b082ec23082e0c23b0823c20ba0c380ec30e0bb83082e0c3b082c20b82308eec20b0e0c3b082e082c2832f0c82e80e0f0c382e0382f082c382309eeeee⟩

def LowPriceR9B96I52S11P105 : Quote := Quote.make 9 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR9B96I52S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 458 leaves
def LowPriceR9B96I52S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12777 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c20bbc032cba820823f0308302ee80b02c303a0c20bb8203b082c0e03b820b0380eeeec302e0830ec30e02c20bbb082c20b830e082c20bb0c80b0eee02c20b820f082ec20b082e03830ec30e0c3bb80b082e082c20bb0c3820bc30e0c3ba08c20b83082ec20b082e082c20bbbc20b082e0c3830ec20bb082c3820b0ee0c3830ec20b82082f082ec20b0e08c3bbb02c820b0ec2820cb0e082c3b0ee820f0382c20b082e08c20bb820f0c2380eee0c08e0b80ef0c3830ec2308e0c3b820b082ec30e0cb0ca082c23b82308e0c3b08c3832ec230e082f0e82308e08f0c3836eeee⟩

def LowPriceR9B96I52S12P105 : Quote := Quote.make 9 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR9B96I52S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 546 leaves
def LowPriceR9B96I52S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 243 500, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f000eec0302ec202c0bbb0202c0bbc0cba830200bb80f0c20b80f0380eeee0c3020b808ee00e0bb803a0bf02c20b8203b0c0b80b082eec0b02e082c30e820b0830eef02c0b830e03c0bb0c830eee8302e0c20bb082c203b8203b0c3830eee02c20b823082ec0e03b0c3830ee082c30e03bbb0c38302ec30e02c20bb80b082e082c20bb082c20b820b082eec30e02c3b083c3a082c3820b0ec30e0cbb820b082e08c20bb082c20b820b08ee0c3830ec30e0c3bb082c3830ec320cb830e0b082eeec0b0e0832c20bb0832e0c3830ec20b820b0a082c3bc320cbb0c8232e8308e082f082c20b8308ee08c20b80ef082c20b82308ec20b082e08c3b820f082ee08c20b82f0c82c20b8230ec32820f09eeee⟩

def LowPriceR9B96I52S14P105 : Quote := Quote.make 9 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR9B96I52S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 407 leaves
def LowPriceR9B96I53S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 24277 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc0302ec0cbba800ec30383080eee0820bc20b0c0b83082ee0380ec20b0380ee082c0e03bbbb02c30e830e02c20bb02c3820b082eec3203cb2820b0830ee03830ec30e0c3bb0832c20b830e0c3b082ee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3832c20bbb0c832c8320cb2ee8082e020b808ef082c20b083c0e0ba082c308e03bb820b082c0e0b823082eec30e0c3b0c3832e083c20bb0c82c20b820b0ee0c382c30e820b082ef0c82c820b2e820f0c2380ee02382f08c3830ec20b820f0836eeeee⟩

def LowPriceR9B96I53S10P105 : Quote := Quote.make 9 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR9B96I53S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 434 leaves
def LowPriceR9B96I53S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 9173 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bbc00b0ec0bba80f00e803802eec200bb02c20b820c0bb0c3820b082eee02c0e0c3b80b0c20ba082c0e03bbc0b082e082c203bb080ec20c3b830e0c3b0c3830eee082c30e0c3b82082f0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbb082c32830e082c20bb0832ec0b2820b082e0c832c20bb0c832e0c832c20b820b082ec320cbb0c832ee8020b8082ee020b808ef082c0e03b820b082ec20b082e0c23b0c820bc20ba0c380ec30e0cbb83082e0c3b082c20b82308eec20b0e0c3b082e082c2832f0c82e80e0f0c382e0382f082c382309eeeee⟩

def LowPriceR9B96I53S11P105 : Quote := Quote.make 9 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR9B96I53S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 475 leaves
def LowPriceR9B96I53S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 511 400, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c20c3bbc032c3ba820823f0308302ee80b02c303a0c20bb820b082c0e03b820b0380eeeec302e0830ec30e02c20bbb082c20b830e082c20bb0c3820b0eee0c20b820f082ec20b080ee03830ec30e0c3bb83082e0c20bb0c3820bc30e0c3ba0c20b83082ec20b082e082c20bbbc20c3b082e0c3830ec320cbb082c0b820b082ee0c3830ec320b832082f082ec20b08e082c3bbb02c820b0ec28320cb0e0c82c3b0ee820f0382c20b082e0c20bb820f0c2380eee0c08e0b80ef0c3830ec2308e0c3b820b082ec30e0cb0c3a082c20bb823082e0c3b08c3832ec20b0e082f0e82308e08f08c3836eeee⟩

def LowPriceR9B96I53S12P105 : Quote := Quote.make 9 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR9B96I53S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 579 leaves
def LowPriceR9B96I53S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4781 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f000eec0302ec202c0bbb0202c0bbc0cba830200bb80f0c20b830380eeee0c3020b808ee00e0bb803a0bf02c20b8203b0c0b80b082eec0b02e082c30e8203b0830eef02c0b830e03c0bb0c380b0eee8302e0c20bb082c203b820b0c3830eee0c20b83082ec0e03b0c3830ee082c30e03bbb0c38302ec302e082c20bb80b082e082c20bb082c20b820b082eec0b0e082c20bb083c20ba082c20b820b082ec30e0c3bb820b082e08c20bb082c20b820b082ee0c3830ec30e0c3bb082c20b8230ec30e0cb830e0cb0c82eeec0b02e0830ec20bb0c80b2e0c3830ec20b820b0a082c3bc20b0e08cbb02c820b2e8308e082f082c20b8308ee08c20b80ef082c20b82308ec20b082e08c3b8208f082ee08c20b82f08c3832c20b8230ec32820f09eeee⟩

def LowPriceR9B96I53S14P105 : Quote := Quote.make 9 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR9B96I53S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 402 leaves
def LowPriceR9B96I53S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 19421 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0bbba8003b00ec0e0c20c3bb0c820c3b02ee8080ee0c0e03bb0c203b820b0c38302eec0f0e0c80b0ef082e80e03b0c20b80b082ee0380ec20b082e082c20bbb082c3820b0ec3820b0e082c3b0eeee802f038082ec0b0c20b83082ee0c3082e830380eef0c3830ec20b082e0c23b830e03b0c3830eec230e0cb0e0c832c3b80e03b0c3830ee0383c30e0bb0c82c3820b0eee8080ee020b8082ef0c20b820b082ec30e0c3b083c3a0c3830ec320cbb820b082e0c280ef0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR9B96I53S7P105 : Quote := Quote.make 9 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR9B96I53S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 418 leaves
def LowPriceR9B96I54S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 12759 2500, Fr.frac 1 128, Fr.frac 123444137 134217728,
    0x3ba8003002ee830c3038302ee80b0c0e03b830380eeeee80f02c0e082f080ec303830ee082c30e0c3bb80e0c3b082c30e0c3b820b0c3830eeee80e028082ef03802ec203b0383c30e0c0bba0380ec20b0280ee082c0e0c3bbb83080ee080bc0e0c20bbb0c0b83082ec203b0c383082ee03830ec0b082e082c203bbb820b03830ee03830ec3082e082c203bbb0c20b820b080eec203b0c3830ee0c3830ec3082e082c203bbb8203b0c38302ee0c38302ec0b082e082c0e0c3bbb0c20b82709ec203b0c3830ee0c39c302e7b9eeeeeee⟩

def LowPriceR9B96I54S0P105 : Quote := Quote.make 9 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR9B96I54S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 418 leaves
def LowPriceR9B96I54S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 24623 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc0302ec02cbba800ec30383080eee0820bc0b0c0b83082ee0380ec20b0380ee082c0e03bbbb02c30e830e02c20bb02c3820b082eec3203cb0e820b0830ee03830ec30e0c3bb0830ec20b830e0c3b0832ee0c3830ec0b082e082c20bb830e0c3b0c3830eec30e0c3b0c82e0c3830ec20bbb0c832c8320cb2ee8082e020b80ef082c20b083c0e0ba082c308e03bb820b082c0e0b823082eec30e0c3b0c3830ee0823c20bb0c82c20b820b0ee0c382c30e820b082ef0c82c820b2e820b0c2380ee0282f08c3830ec20b820b086eeeee⟩

def LowPriceR9B96I54S10P105 : Quote := Quote.make 9 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR9B96I54S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 450 leaves
def LowPriceR9B96I54S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 18479 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bbc00b02ec0bba80f02803802eec200bb02c20b820c3b0c0b820b082eee02c0e03b830c20ba082c0e03bbc0b082e082c203bb080ec20c3b830e0c3b0c3830eee082c30e0c3b82082f0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb082c3280b0e082c20bb0832ec0b2820cb082e0c3830ec20bb0c820b2e0c3830ec20b8320b082ec320cbb0c832ee8020b8082ee020b80ef082c0e03b820b082ec20b082e0c20bb0c3820bc320ba0c380ec30e0cbb83082e0c3b082c20b82308eec20b08e08c3b0c82e082c2832f0c832e80e0b0c382e0282f082c20b82309eeeee⟩

def LowPriceR9B96I54S11P105 : Quote := Quote.make 9 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR9B96I54S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 479 leaves
def LowPriceR9B96I54S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6383 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbb0202c20c3bbc032c3ba8083f0308302ee8302c03a0c20bb820b02c203b820b0382eeec302e080ec30e02c20bbb082c20b8302e082c20bb0c3820b02eee0c20b820f082ec20b080ee03830ec30e0c3bb83082e0c20bb0c3820bc30e0c3ba0c20b83082ec20b082e082c20bbbc20c3b0832e0c3830ec30e0c3bb082c20b820b082ee0c3830ec30e0cb830e082f082ec20b082e082c3bbb02c820cb0ec28320cb0e0c832c3b082ee820f082c20b082e0c20bb820b0c2382ee0c0a0b80ef0c380ec23082e0c3b820b082ec230e0cb0c3a082c20bb820b082e0c3b08c3832ec20b0e082f0e82308e08f08c3836eeee⟩

def LowPriceR9B96I54S12P105 : Quote := Quote.make 9 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR9B96I54S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 604 leaves
def LowPriceR9B96I54S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4699 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f002ec0302ec202c0bbb02082c0bbc0cba830203b830c20b83082eee030280ee020bb803a0bf02c20b8203b0c0b80b082eec0b02e082c30e8203b03830eef082c20b830e083c20bb0c3820b02eee80e0c20bb082c203b820b0c3830eee0c20b83082ec20b0c3830ee082c30e0bbb0c38302ec0b02e082c20bb83082e082c20bb082c20b820b082eec20b082e082c20bb0820bc20ba082c20b820b082ec20b0e082c3bb820b082e0c20bb082c20b820b082ee0c3830ec2308e0c3bb082c20b820b08ec20b0e0c3b830e0c3b0c82eeec20b02e0c830ec20bb0c820b0ee082c3820f0ec320cb8320b0ca082c20bbc20b0e08c3bb082c820b2e8308e03b082c20b8308ee08c280ef082c20b82308ec20b082e08c3b820b082ee08c20b82f08c3832c20b820b08ec2328320f09eeee⟩

def LowPriceR9B96I54S14P105 : Quote := Quote.make 9 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR9B96I54S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
