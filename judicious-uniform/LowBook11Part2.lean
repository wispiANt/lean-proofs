module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 438 leaves
def LowPriceR10B96I53S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14907 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c0bbc032c3ba803f0080ee830c0a020bb80b0c20b83082eeec302e082c20c0bbb02c20b830e02c20bb0c3820b0eee0c383082ec20b082e082c20c3bb80a0c20bb0380ec30e0c3ba0c20b830ec20b0c3a082c20bbbc20b082e0c3830ec320c3bb082c20b820b082ee0c3830ec30e0c3b830e0b0c82ec20b082e082c23bbb02c820cb0ec28320cb082e0c832c23b082ee83082c3082e0c20bb8230382ee00e0b80ef0380ec23082e0c3b820b0c382ec20b0a0c3b08c3a0c82c20bb820b082e0c3b082c23832ec20b0e082f08e820f082e08f08c3836eeee⟩

def LowPriceR10B96I53S12P105 : Quote := Quote.make 10 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR10B96I53S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 552 leaves
def LowPriceR10B96I53S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 5511 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf00ec00ec202c0bbb0202c0bbc0cba8003b8300b83082eee00380ee020bb803a0bf00b820b038302eec302e02c2820b082ef02c0b830e02c0bb0c80b0eee80e03b02c20b820b080eee0c3830ec20b0380ee082c0e0bbb080ec30e0c0bb830e0c0bb082c20b820b082eec30a082c20bb082c20ba082c20b820b082ec20b0a082c20bbb83082e0c23b082c20b820b082ee0c3830ec2308e0c3bb082c20b820b082ec20b0e082c3b82308e0c3b0c3832eeec0b02e0830ec20bb0c80b0ee02c3820b0ec320cb8320cb0ca082c20bbc20b0e082c3bb02c820b2e80e082f082c20b8308ee08c20b80ef082c30e0b823082ec320b082e082c23b830e08f0c82ee08c20b82f082c23832c20b820b08ec2328320f09eeee⟩

def LowPriceR10B96I53S14P105 : Quote := Quote.make 10 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR10B96I53S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 358 leaves
def LowPriceR10B96I53S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 23061 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8003b02c20c03bb0c820c3b02ee802e0c0e03bb0c30e80b03830eec0b0e080bc20bb082e820b0c20b83082ee0380ec3082e0c20bbb082c3820b0ec2820b0e082c3b08eeee802f080ec30380ee030e83082ef0380ec3082e0c23b80e03b0c3830eec20b0e0c3b0e0c832c3b820b0c3830ee082c20bb0c82c3820b0eee8082e020b8082ef0c20b83082ec30a0c3b082c3a0c3830ec320cbb83082e0c280ef0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR10B96I53S7P105 : Quote := Quote.make 10 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR10B96I53S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 336 leaves
def LowPriceR10B96I54S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 60923 10000, Fr.frac 1 128, Fr.frac 122320359 134217728,
    0x3ba80000ee83030380ee830302e830380eeeee80c202f082c30380ee0c0e03bb80e03b0c0e03b820b03830eeee820802ef080ec20b082c30e0c3ba080ec30c3a082c0e03bbb83082e00e83080eef0383082ec20b0c3830ee0380ec3082e02c20bbb80b080ee080ec302e02c203bbb0c0b80b082ec20b03830ee03830ec302e02c20bbb820b03830ee03830ec3082e082c203bbb0c0b8709ec20b03830ee039c30e7b9eeeeeee⟩

def LowPriceR10B96I54S0P105 : Quote := Quote.make 10 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR10B96I54S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 385 leaves
def LowPriceR10B96I54S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1451 500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3c0302ec02cbba80c0802ee03c3038302ee082c3082e0c20bbbb02c30e80e0c0bb0c2820b082eec3202cb0e820b080ee080ec30e0c3bb0830ec20b830e0c3b0c832ee03830ec30e0c20bb830e0c3b0c3830eec0b0e082c3b0c832e0c3830ec320bbb02c820b2c820b208cb2ee80e0380ef02c20b0c20ba082c0a03bb820b0c20b83082eec30e03b0c3830ee082c20bb0c3832c20b820b08ee0c282c230e820b082ef0c832c820b2e820f0c2380ee02382f082c23830ec320b820f0836eeeee⟩

def LowPriceR10B96I54S10P105 : Quote := Quote.make 10 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR10B96I54S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 410 leaves
def LowPriceR10B96I54S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 2711 1250, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc00b02ec0bba830800eec03b0c0b8203b0380b082eee0c20b803a0c20bbc302e0c20bb082c203b8203b0c3830eee082c20b820b0382ec30e0c3b0c3830ee0c3830ec30e0c3bbbb082c32830e082c20bb0c832ec0b2820cb082e0c3830ec20cbb082c820b0ee0c3830ec320b830e0cb082ec20b0e08cbb082c8232ee80380ee020b80ef0c20b83082ec30a0c23b0c382c30e0ba0c380ec230a0c3bb83082e03b082c20b823082eec20b082e08c3b0c832e082c28230ef0c832e820f0c382e0382f0c82c20b82309eeeee⟩

def LowPriceR10B96I54S11P105 : Quote := Quote.make 10 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR10B96I54S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 447 leaves
def LowPriceR10B96I54S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3727 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c203bbc032c3ba803f0080ee800a020bb83020b83082eeec02e082c20c0bbb082c20b830e082c20bb0c3820b02eee0383082ec20b082e082c20c3bb80a03b080ec30e0c3ba0c380ec20b0c3a082c20bbbc20b082e0c3830ec30e0c3bb082c20b820cb082ee0c3830ec30e0c3b830e0c3b0c382ec320b082e082c20bbbb02c2820cb02ec2832082cb082e0c832c20bb082ee83082c3082e0c20bb830382ee00e0b80ef0380ec23082e0c3b820b0c382ec20b0a08c3b082c3a0c82c20bb820b082e0c3b082c23830eec320b0e0c82f082e820f082e08f08c3836eeee⟩

def LowPriceR10B96I54S12P105 : Quote := Quote.make 10 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR10B96I54S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 569 leaves
def LowPriceR10B96I54S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2713 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf00ec00ec202c0bbb0202c0bbc02cba800b8300b83082eee00380ee020bb803a0bf00b820b038302eec302e02c2820b082ef02c0b830e02c0bb0c380b02eee8203b02c20b820b082ee0380ec20b0380ee082c20bbb080ec30e0c0bb830e0c3b02c20b820b082eec30a082c20bb082c20ba082c20b820b082ec20b0a082c20bbb830e0c3b082c20b820b082ee0c380ec23082e0c3bb082c20b820b082ec20b082e082c23b820b082e0c3b08c3830eeeec0b02e0c80b0ec20cbb0c820b0ee082c0b820b082ec30e0c3b830a0cb0c3a0c82c20bbc20b0e082c3bb082c820b2e80e082f08c20b8308ee08c20b80ef082c30e0b823082ec30e0b082e082c23b830e08f0c382ee08c20b82f082c238230ec320b820b08ec2328320f09eeee⟩

def LowPriceR10B96I54S14P105 : Quote := Quote.make 10 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR10B96I54S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 365 leaves
def LowPriceR10B96I54S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 4741 1000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800b02c20c03bb0c820c3b02ee802e0203bb0c30e80b03830eec0b0e0820bc20bb082e820b0c20b83082ee0380ec3082e0c20bbb082c3820b0ec32820b0e082c3b082eeee80f080ec30380ee030e83082ef0380ec3082e0c20bb80e03b0c3830eec20b0e08c3b08e0c3832c3b80e0b0c3830ee082c30e0bb0c832c3820b0eee8082e020b8082ef0c20b83082ec30a0c3b082c3a0c3830ec320cbb83082e0c280ef0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR10B96I54S7P105 : Quote := Quote.make 10 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR10B96I54S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 356 leaves
def LowPriceR10B96I55S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 31593 5000, Fr.frac 1 128, Fr.frac 61006421 67108864,
    0x3ba80000ee83030380ee8303082e830380eeeee80c202f082c30380ee0c0e03bb80e03b02c0e03b820b0c3830eeee820802ef080ec20b080ec30e0c3ba0380ec0b0c0ba082c0a03bbb83082e03c0e0c0bbb0c383082ec20b0c38302ee03830ec3082e082c203bbb80b0380ee080ec302e02c203bbb0c0b80b082ec20b03830ee03830ec302e082c20bbb820b03830ee038302ec3082e082c20c3bbb0c20b82709ec20b03830ee0c39c302e7b9eeeeeee⟩

def LowPriceR10B96I55S0P105 : Quote := Quote.make 10 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR10B96I55S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 398 leaves
def LowPriceR10B96I55S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 5889 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3c0302ec02cbba80c0802ee03c303802ee082c3082e0c20bbbb02c30e80e0c0bb02c2820b082eec32082c3b0e820b080ee080ec30e0c3bb0830ec20b830e02c3b0c832ee03830ec302e0c20bb830e0c3b0c20b830eec20b0e082c3b0c832e082c3830ec320cbbb082c820b2c820b2082cb2ee80e0380ef02c0b0c20ba082c0a03bb820b0c0e0b83082eec30e03b0c3830ee082c20bb0c3832c20b820b082ee0c2830ec230e820b082ef0c832c820b2e8230c2380ee0282f082c23830ec320b820b0836eeeee⟩

def LowPriceR10B96I55S10P105 : Quote := Quote.make 10 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR10B96I55S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 421 leaves
def LowPriceR10B96I55S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 21851 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc00b02ec0bba830802ec03b0c0b8203b0380b082eee0c20b803a020bbc302e0c20bb082c203b8203b0c3830eee082c20b820b0382ec30e0c3b0c3830ee0c3830ec30e0c3bbbb082c3280b0e082c20bb0c80b2ec20b2820c3b082e0c3830ec320cbb082c3820b0ee0c3830ec320cb830e0c3b082ec20b0e082cbb082c820b2ee80380ee020b80ef0c20b83082ec30a0c20bb0c382c30e0ba0c380ec230a0c3bb83082e03b082c20b823082eec320b082e082c3b0c832e082c28230ef0c832e820b0c382e0282f0c82c20b82309eeeee⟩

def LowPriceR10B96I55S11P105 : Quote := Quote.make 10 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR10B96I55S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 460 leaves
def LowPriceR10B96I55S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 149 100, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c203bbc00b2c3ba80f0080ee800a00bb83020b83082eeec02e082c20c0bbb082c20b830e082c20bb0c3820b082eee038302ec0b082e082c20c3bb80a03b082c30e0c3ba0380ec20b0c3a082c20bbbc203b0830ee0c3830ec30e0c3bb082c20b8320c3b082ee0c3830ec30e0c3b830e0c3b0c3832ec30e0cb082e082c20bbbb082c2820cb082ec2820b0e082c3b082e082c3832c20bb082ee830c3082e020bb830382ee00a0b80ef0380ec23082e0c23b820b0c382ec20b0a08c3b082c23a0c382c20bb820b082e0c3b082c23830eec320b0e0c82f082e820b082e08f08c3836eeee⟩

def LowPriceR10B96I55S12P105 : Quote := Quote.make 10 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR10B96I55S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 577 leaves
def LowPriceR10B96I55S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1067 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf00ec00ec202c0bbb02082c0bbc02cba800b83038082eee00282e020bb80a0bf00b80b0802eec302e02c2820b080eef02c20b830e02c0bb0c3820b082eee8203b0c20b820b082ee0380ec20b082e082c20bbb080ec30e0c0bb80e0c3b02c20b820b082eec0b0a082c20bb082c20ba082c20b820b082ec20b0a082c20bbb830e0c3b082c20b820b082ee0c380ec3082e0c3bb082c20b820b082ec20b082e082c20bb820b082e0c3b082c23830eeeec20b02e0c380b02ec20c3bb02c820b0ee082c20b820b082ec0b0e082c3b820b0a08c3b0c3a0c82c20bbc20b082e082c3bb082c820b2e80e0b08c20b830ee0c280ef082c0e0b823082ec30e0b082e082c20bb830e0b0c382ee08c20b82f082c20b8230ec320b820b08ec20f2830e0f09eeee⟩

def LowPriceR10B96I55S14P105 : Quote := Quote.make 10 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR10B96I55S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 375 leaves
def LowPriceR10B96I55S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 12193 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800b02c20c03bb0c820c3b02ee802e0203bb0c30e80b03830eec0b0e0820bc20bb082e820b0c20b83082ee0380ec3082e082c20bbb082c3820b0ec32820b0e082c3b082eeee80f080ec30380ee030e83082ef0380ec20b082e08c20bb80e03b0c20b830eec20b0e082c3b082e08c3832c3b80e03b0c3830ee082c30e0c3bb0c832c3820b0eee8082e028082ef0c20b83082ec30a0c3b082c3a0c3830ec320cbb83082e0c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR10B96I55S7P105 : Quote := Quote.make 10 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR10B96I55S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 484 leaves
def LowPriceR10B96I56S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 8203 1250, Fr.frac 1 256, Fr.frac 255602813 268435456,
    0x3ba80000ee83030380ee8303082e8300e80eeeee80c203b082c30380ee0c0e03bb80e03b082c30e0c3b820b0c3830eeee820802ef0380ec30e0380ef080ec30e0c0bb80e082f0c20b80f080eeee83082e03c0e0c0bbb0c0b83082ec203b0c383082ee03830ec0b082e082c203bbb820b03830ee080ec302e02c203bbb0c20b820b080eec203b0c38302ee0c3830ec3082e082c203bbb8203b0c38302ee0c38302ec0b082e082c0e0c3bbb0c20b820b080eec203b0c3830ee0c38302ec3082e082c20bbb8203b0c38302ee0c383082ec20b082e080ec0e0c3bbb02c20b82709ec203b0c3830ee1c79c709e7b9eeeeeeee⟩

def LowPriceR10B96I56S0P105 : Quote := Quote.make 10 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR10B96I56S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 406 leaves
def LowPriceR10B96I56S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 14939 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3c0302ec02cbba80c0802ee02c303802ee082c3082e0c20bbbb02c30e80e0c0bb02c2820b082eec32082c3b0e820b080ee082c30e0c3bb0830ec20cb830e02c0bb0c832ee0380ec3082e0c20bb830e0c3b0c20b8308eec20b082e082c20bb0c3832e082c238230ec320cbbb082c820b2c820b2082cb2ee80e0380ef0c2082f0c20b83082ee820b0c0e0b83082eec30e03b0c3830ee082c20bb0c3830ec20b820b082ee083c20b820bc230e0c3bb08c832c820b2e8230c2380ee0282f082c23830ec230e820b086eeeee⟩

def LowPriceR10B96I56S10P105 : Quote := Quote.make 10 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR10B96I56S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 421 leaves
def LowPriceR10B96I56S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 22009 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc00b02ec0bba83002ec03b0c0b820b0383082eee020b830380eec0e0c20bb082c203b8203b0c3830eee02c20b820b082ec30e0c3b0c0b83082ee0c3830ec30e0c3bbbb082c3280b02e082c20bb0c820b0eec20b2820c3b0832e0c3830ec320cbb082c3820b0ee02c38230ec320cb830e0c3b0c82ec20b0e082c3bb082c820b2ee80380ee020b80ef0c20b83082ec20f082e0380ef0c382c30e0b820f082ee83082e03b082c20b820b082eec320b082e082c23b08c832e0c3823c20bb0c832e820b0c382e0282f0c82c3282309eeeee⟩

def LowPriceR10B96I56S11P105 : Quote := Quote.make 10 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR10B96I56S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 463 leaves
def LowPriceR10B96I56S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14883 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c203bbc00b0ec0bba80f000ee803082e83020b8082eeec02e02c20c0bbb082c20b830e082c20bb02c3820b082eee038302ec0b082e082c203bb83082e0380ef082c30e0c3b82082f0c380eeec203b0830ee0c3830ec30e0c3bb0832c20b830e0c3b082ee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c82c20bbbb082c283202c3b082ec32820b0e082c3b082e082c38230ec20bb082ee830c082e023b830382ee00a0b80ef0382c23082e0c23b820b0c382ec208f082e0c382f082c23830ee820b082e0c3b082c20b830eec320b08e08c3b082e820b082e08f08c2836eeee⟩

def LowPriceR10B96I56S12P105 : Quote := Quote.make 10 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR10B96I56S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 585 leaves
def LowPriceR10B96I56S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 131 250, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf00ec00ec202c0bbb020830ec20bbc02cba800b8303802eee0082e020bb80a0bf0280b080eec302e0820bc20c0bbb02c20b830e02c20bb0c3820b082eee8203b0c20b80b082ee0380ec20b082e082c20bbb080ec30e0c0bb80e0c3b0c20b820b082eec2082f082e082c20b820b082ef082c20b830e082f0c830eee830e0c3b082c20b823082ee0380ec308e0c3bb082c20b820b082ec20b082e082c20bb820b082e0c3b082c20b830eeeec20b082e0c3820b082ec3202c3bb02c3820b02ee082c20b820b082ec20b0e082c3b82082f082e0c3832f082c3830eec320cb082e0c82c23bb082c8320b2e820b0c20b830ee0c280ef082c0e0b823082ec30e0b0c82e082c20bb80e0b0c382ee08c20b82f082c20b8230ec230e820b082ec20b2830e0f09eeee⟩

def LowPriceR10B96I56S14P105 : Quote := Quote.make 10 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR10B96I56S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 381 leaves
def LowPriceR10B96I56S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 6277 1250, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800b02c20c03bb0c820c3b02ee80e0203bb0c30e80b028302eec0b0e082c20bb082e820b0c20b83082ee0380ec0b082e082c20bbb082c2820b0ec32820b0e082c3b082eeee83080ec30380ee03c30e0c3bb0380ec20b082e082c20bb80e03b08c20b8308eec20b0e082c3b082e082c3830ec23b80e03b0c3830ee0382c30e0c3bb0c832c38320b0eee8082e028082ef0c20b83082ec20f082e0c3830ef082c3820f0ee83082e0c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR10B96I56S7P105 : Quote := Quote.make 10 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR10B96I56S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 525 leaves
def LowPriceR10B96I57S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 68259 10000, Fr.frac 1 256, Fr.frac 127623585 134217728,
    0x3ba80000ee8303080ee8303082e8300e80eeeee80203b082c303802ee0c082e0c20bbb80e03b082c3082e0c23b820b0c383082eeee820802ef0380ec30e0380ef080ec3082e0c20bb830e082f0c20b820b080eeee83082e03c0e0c0bbb0c0b83082ec203b0c30e83082ee0c38302ec20b082e082c0e0c3bbb820b03830ee080ec3082e02c203bbb0c20b820b080eec0e03b0c383082ee0c38302ec0b082e082c203bbb8203b0c38302ee0c38302ec0b082e082c0e0c3bbb02c20b820b03830eec203b0c38302ee0c38302ec0b082e082c203bbb80e0c3b0c383082ee0c380b082ec20b082e080ec30e0c3bbb082c20b827079ec20c3b0c38302ee1c79c709e7b9eeeeeeee⟩

def LowPriceR10B96I57S0P105 : Quote := Quote.make 10 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR10B96I57S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
