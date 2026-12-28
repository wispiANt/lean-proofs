module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 423 leaves
def LowPriceR9B96I54S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 4991 1250, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0bbba8003b00ec0e0c20c3bb0c820c3b02ee8080ee0c0e03bb0c203b820b0c383082eec20f0e0c3820b0ef082e80e03b0c20b820b082ee0380ec20b082e082c20bbb082c3820b0ec3820b0e082c3b0eeee802f038082ec0b0c20b83082ee0c3082e830380eef0c3830ec20b082e082c20bb830e0c3b0c23830eec20b0e0c3b0e0c832c3b830e03b0c3830ee0383c30e0c3bb0c832c3820b0eee8080ee00e8082ef02c0e03b820b0382ec3082e0c3b083c3a0c3830ec320cbb820b082e08c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR9B96I54S7P105 : Quote := Quote.make 9 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR9B96I54S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 444 leaves
def LowPriceR9B96I55S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 26471 5000, Fr.frac 1 128, Fr.frac 30790485 33554432,
    0x3ba8003002ee830c3038302ee80b0c0a03b830380eeeee80f0c0e082f080ec30383082ee082c3082e0c3bb80e0c3b082c30e0c3b8203b0c3830eeee80e028082ef03802ec203b0380ec3082e0c20bba0380ec20b0c20ba082c30e0c3bbb83080ee080bc0e0c20bbb0c20b83082ec0e03b0c20b83082ee0c38302ec20b082e082c0e0c3bbb820b03830ee03830ec3082e082c203bbb0c20b820b080eec203b0c38302ee0c38302ec0b082e082c203bbb8203b0c38302ee0c383082ec0b082e082c0e0c3bbb02c20b827039ec203b0c3830ee0c39c0b082e7b9eeeeeee⟩

def LowPriceR9B96I55S0P105 : Quote := Quote.make 9 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR9B96I55S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 437 leaves
def LowPriceR9B96I55S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1561 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc0302ec02cbba800ec0383080eee080bc0b0c0b83082ee0380ec20b080ee082c0e03bbbb082c30e830e02c20bb02c0b820b082eec3203c3b0e820b0830ee03830ec30e0c0bbb0c830ec20b830e02c3b0c832ee0c3830ec20b082e082c20bb830e0c3b082c20b830eec20b0e08c3b0c832e0c3830ec20bbb02c820b2c820b20cb2ee802e020b80ef082c20b082c0e0ba082c30a0c3bb820b082c0e0b823082eec30e0c3b0c3830ee082c20bb0c82c20b820b08ee0c2832c30e820b082ef0c82c820b2e820b0c2380ee0282f08c23830ec20b820b086eeeee⟩

def LowPriceR9B96I55S10P105 : Quote := Quote.make 9 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR9B96I55S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 449 leaves
def LowPriceR9B96I55S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1163 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bbc00b02ec0bba80f028080eec200bb02c20b820c3b0c0b820b082eee02c203b830c0ba02c0a03bbc3082e082c203bb080ec20c3b830e0c3b0c3830eee082c30e0c3b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb082c3280b0e082c20bb0c832ec0b2820c3b082e0c3830ec20bb082c820b2e0c3830ec20b830e0cb082ec20b20cbb0c832ee8020b8082ee020b80ef082c0e03b823082ec20b03a0c20bb0c382c320ba0c380ec230a0c3bb83082e0c23b082c20b82308eec20b08e08c3b0c82e082c2832f0c832e80e0b0c382e0282f082c20b82309eeeee⟩

def LowPriceR9B96I55S11P105 : Quote := Quote.make 9 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR9B96I55S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 492 leaves
def LowPriceR9B96I55S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3187 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbb0202c20c3bbc00b2c3ba8083f030802ee830c0a0c20bb820b0c20b80b082eeec302e080ec30e02c20bbb082c20b80b02e082c20bb02c3820b02eee0c20b820b082ec20b080ee03830ec30e0c3bb830a0c20bb0c3830ec30e0c3ba0c20b83082ec20b0c3a082c20bbbc20c3b0830ee0c3830ec30e0c3bb082c20b8320cb082ee0c3830ec30e0c3b830e0cb0c82ec20b082e082c23bbb082c2820cb02ec28320cb082e0c832c23b082ee820f082c23082e0c20bb8230c2382ee0c0a0b80ef0c380ec20b082e0c3b820b0c382ec20b0a0c3b08c3a082c20bb820b082e0c3b082c3832ec20b0e082f082e823082e08f08c3836eeee⟩

def LowPriceR9B96I55S12P105 : Quote := Quote.make 9 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR9B96I55S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 614 leaves
def LowPriceR9B96I55S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4613 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f002ec002ec202c03bbb020832c0bbc02cba830203b830c20b83082eee00280ee020bb803a0bf0c20b820b00b80b082eec0b02e082c30e8203b02830eef082c20b830e082c20bb0c3820b082eee80e0c20bb082c203b820b03830eee0c20b83082ec20b0c3830ee082c0e0bbb0c38302ec0b082e082c20bb83082e0c20bb082c20b820b082eec20b0a082c20bb082c20ba082c20b820b082ec20b0a082c20bbb83082e0c20bb082c20b820b082ee0c3830ec2308e0c3bb082c20b820b082ec20b08e08c3b8230e0c3b0c3832eeec20b02e0c380b0ec20cbb0c820b0ee082c0b820b082ec30e0c3b8320cb0ca082c20bbc20b0e082c3bb082c820b2e830e03b082c20b8308ee08c280ef082c20b82308ec20b082e08c23b80e0b082ee08c20b82f082c3832c20b820b08ec2328320f09eeee⟩

def LowPriceR9B96I55S14P105 : Quote := Quote.make 9 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR9B96I55S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 434 leaves
def LowPriceR9B96I55S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 20539 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0bbba8003b00ec0e0c203bb0c820c3b02ee802e0c0e03bb0c203b820b0c383082eec20b0e0c2820b0ef082e80e03b0c20b820b082ee03830ec20b082e082c20bbb082c3820b0ec20b820b0e082c3b082eeee802f038082ec0b0c20b83082ee0c3082e830280eef0c3830ec20b082e082c20bb830e0c3b082c20b830eec20b0e082c3b0e0c3832c3b830e0c3b0c3830ee0380ec30e0c3bb0c832c38320b0eee8080ee00e8082ef02c0e03b820b0382ec30ca0c23b082c3a0c3830ec320cbb820b082e08c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR9B96I55S7P105 : Quote := Quote.make 9 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR9B96I55S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 594 leaves
def LowPriceR9B96I56S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 54999 10000, Fr.frac 1 256, Fr.frac 64208647 67108864,
    0x3ba8003002ee830c3038302ee80b0c0a03b8303802eeeee830c0e082f080ec0b0c20b83082ee082c3082e0c20bbb80e0c3b082c3082e0c20bb8203b0c20b83082eeee80e028082ef03802ec203b03830ec3082e0c20bba0380ec20b02c20ba082c303a0c0bbbb83080ee080bc0e0c20bbb0c20b80b080eec0e03b0c20b80b082ee0c38302ec20b080ee082c0e0c3bbb820b03830ee03830ec3082e082c203bbb02c20b820b0380eec0e0c3b0c383082ee0c383082ec20b082e082c0e0c3bbb8203b0c383082ee0c383082ec20b082e080ec0e0c3bbb082c20b820b03830eec0e0c3b0c38302ee0c383082ec0b082e082c20c3bbb80e0c3b0c380b082ee0c0b80b082ec20b080ee080ec30e0c3bbb082c20b827079ec0e0c3b0c38302ee1c79c709e7b9eeeeeeee⟩

def LowPriceR9B96I56S0P105 : Quote := Quote.make 9 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR9B96I56S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 454 leaves
def LowPriceR9B96I56S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 3167 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbc0302ec202cbba802c038080eee080bc0b00b83082ee0380ec0b080ee082c0e03bbbb082c0f02e80e02c20bb02c0b820b082eec32083c3b0e820b03830ee03830ec30e0c20bbb0c3830ec20cb830e082c3b0c832ee0c3830ec20b082e082c20bb830e0c3b082c20b82308eec20b0e082c3b0c832e08c3830ec320bbb082c820b2c820b208cb2ee802e020b80ef082c20b082c0e0ba082c30a0c3bb820b082c0e0b823082eec30e0c3b0c3830ee082c20bb0c3832c20b820b08ee0c2830ec230e820b082ef0c832c820b2e820b0c2380ee0282f082c23830ec320b820b086eeeee⟩

def LowPriceR9B96I56S10P105 : Quote := Quote.make 9 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR9B96I56S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 472 leaves
def LowPriceR9B96I56S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4683 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bbc00b02ec0bba80f028080eec200bb02c20b8203b0c0b820b082eee0c203b830c0ba0c0a03bbc3082e082c203bb080ec0e0c3b830e0c3b0c3830eee082c0e0c3b820b0c3830eec30e0c3b082c20b8230ee0c3830ec30e0c3bbbb0830ec3280b02e082c20bb0c80b2ec20b28320c3b082e0c3830ec320cbb082c3820b0ee0c3830ec320b830e0cb082ec20b0e08cbb082c8232ee8020b8082ee020b80ef082c0e03b83082ec20b03a0c20bb0c382c30e0ba0c2380ec230a0c3bb83082e0c23b082c20b823082eec20b082e08c3b0c82e082c28232f0c832e80e0b0c382e0282f0c82c20b82309eeeee⟩

def LowPriceR9B96I56S11P105 : Quote := Quote.make 9 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR9B96I56S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 507 leaves
def LowPriceR9B96I56S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12723 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbb0202c20c3bbc00b0ec0bba8083f030802ee830c0a0c20bb820b0c20b83082eeec302e080ec30e02c20bbb080ec20cb80b02e082c20bb02c3820b082eee0c0b80b082ec20b080ee0380ec30e0c3bb830a0c20bb0c3830ec30e0c3ba0c20b83082ec20b0c3a082c20bbbc0e0c3b0c830ee0c3830ec30e0c3bb0832c20b8320cb082ee0c3830ec30e0c3b830e0c3b0c382ec320cb082e082c20bbbb082c28320cb082ec280b0e082c3b082e0c832c20bb082ee820f082c3082e0c20bb8230382ee00a0b80ef0c380ec20b082e0c3b820b0c382ec20b0a0c3b08c3a0c82c20bb820b082e0c3b082c23832ec20b0e082f082e823082e08f08c3836eeee⟩

def LowPriceR9B96I56S12P105 : Quote := Quote.make 9 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR9B96I56S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 624 leaves
def LowPriceR9B96I56S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2261 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f002ec002ec202c20c3bbb020830ec20bbc02cba830203b830c20b83082eee00280ee020bb803a0bf0c20b820b0383082eec0b02e082c30e820b02830eef082c20b830e082c20bb02c3820b082eee80e03b082c20b820b0380eee0c20b8308ec20b0380ee082c0e0bbb0c3830ec0b082e082c20bb83082e0c20bb082c20b820b082eec20b0a082c20bb0832c20ba082c20b820b082ec20b0a082c20bbb83082e0c23b082c20b820b082ee0c3830ec2308e0c3bb082c20b820b082ec20b082e082c23b82308e0c3b0c3832eeec20b082e0c3820b02ec320c3bb02c3820b0ee082c20b820b082ec30e0c3b8230a0c3b0c3a0c82c20bbc20b082e082c3bb082c820b2e80e0b08c20b830ee0c280ef082c20b82308ec20b082e08c23b80e0b082ee08c20b82f082c23830ec320b820b08ec2328320f09eeee⟩

def LowPriceR9B96I56S14P105 : Quote := Quote.make 9 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR9B96I56S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 448 leaves
def LowPriceR9B96I56S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 21149 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8003b00ec0e0c203bb02c820c3b02ee802e0c0e03bb0c203b820b0c383082eec20b0e02c2820b0ef082e80e03b02c20b820b082ee03830ec20b082e082c20bbb082c3820b0ec20b820b0e082c3b082eeee802f038082ec0b0c20b83082ee0c3082e830280eef0c3830ec20b082e082c20bb830e0c3b082c20b823082eec20b0e082c3b08e08c3832c3b830e0c3b0c3830ee0c380ec30e0c3bb0c832c38320b0eee8080ee00e8082ef082c0e03b820b0380eec230c3a0c20bb082c3a0c23830ec320cbb820b082e08c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR9B96I56S7P105 : Quote := Quote.make 9 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR9B96I56S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 635 leaves
def LowPriceR9B96I57S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 28611 5000, Fr.frac 1 256, Fr.frac 128254839 134217728,
    0x3ba80000ee830c3038302ee80b0c0a03b83038082eeeee830c0e03b080ec0b0c20b83082ee082c3082e0c20bbb80e0c3b082c3082e0c20bb80e03b0c20b83082eeee80e028082ef03802ec3082e038302ef03830ec3082e0c20bb830e080ef082c0e03b820f0c3830eeee83080ee082c0e0c20bbb0c20b80b080eec0e0c3b0c20b820b082ee0c383082ec20b0380ee080ec30e0c3bbb820b038302ee03830ec3082e082c0e03bbb02c20b820b03830eec0e0c3b0c0b80b082ee0c0b83082ec20b080ee082c0e0c3bbb80e0c3b0c383082ee0c383082ec20b080ee080ec30e0c3bbb082c20b8203b03830eec0e0c3b0c380b082ee0c0b80b082ec20b082e082c0e0c3bbb830e0c3b0c0b80b082ee0c0b820b082ec20b080ee03830ec30e0c0bbbb082c203b8271c79ec0e0c3b0c383082ee1c79c2709e7b9eeeeeeee⟩

def LowPriceR9B96I57S0P105 : Quote := Quote.make 9 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR9B96I57S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 466 leaves
def LowPriceR9B96I57S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 25703 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbc0302ec202cbba802c038082ee00ec0b0383082ee080ec0b080ee082c0e03bbbb02c0f02e80e02c20bb02c0b820b082eec32080bc3b0e820b03830ee03830ec30e02c20bbb0c3830ec20cb80b0e082c20bb0c832ee0c38302ec20b082e082c20bb8308e0c3b082c20b820b082eec20b082e082c20bb0c832e082c38230ec320cbbb082c820b2c820b2082cb2ee802e0380ef082c0e082f082c0e0b820f082ee820b082c0e03b823082eec30e0c3b0c3830ee0382c320bb0c3832c20b820b08ee083c20b820bc230e0c3bb0c832c820b2e820b0c2380ee0282f082c23830ec230e820b086eeeee⟩

def LowPriceR9B96I57S10P105 : Quote := Quote.make 9 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR9B96I57S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 483 leaves
def LowPriceR9B96I57S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4713 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bbc00b02ec0cbba83028080eec200bb0c20b8203b0c0b820b082eee0c203b820f0383082eec3082e082c203bb080ec0e0c3b830e0c3b0c380b082eee082c0e0c3b820b0c3830eec30e0c23b082c20b820b082ee0c3830ec230e0c3bbbb0830ec30e80b02e082c20bb0c820b2ec20b2830e0c3b0832e0c380b0ec320cbb082c3820b0ee082c3830ec320cb830e0c3b0c82ec20b0e082cbb082c820b2ee8020b808ee020b80ef0c0e0b83082ec20f0382e0c2380ef0c382c30e0b820f082ee83082e0c23b082c20b820b082eec320b082e082c3b0c832e0c3823c20bb0c832e820b0c382e0282f0c82c3282309eeeee⟩

def LowPriceR9B96I57S11P105 : Quote := Quote.make 9 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR9B96I57S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 518 leaves
def LowPriceR9B96I57S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12689 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbb0202c20c0bbbc00b0ec0bba8083f030802ee830c3080ee820b0c20b83082eeec302e080ec0e02c20bbb080ec20c3b80b02e082c20bb02c0b820b082eee0c0b83082ec20b080ee080ec30e0c3bb820f082e0c20b8308ef0c3830ec30e0c3b80e082f0c3830eeec0e0c3b0c3830ee0c3830ec30e0c3bb0c830ec20b830e0c3b082ee0c3830ec30e0c3b830e0c3b0c3832ec30e0cb082e082c20bbbb082c283202c3b082ec32820b0e082c3b082e082c3832c20bb082ee80f082c3082e0c20bb8230382ee00a0b80ef0c380ec20b082e0c23b820b0c382ec208f082e0c82f082c3830ee820b082e0c3b082c23830eec320b0e08c3b082e823082e08f08c2836eeee⟩

def LowPriceR9B96I57S12P105 : Quote := Quote.make 9 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR9B96I57S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 457 leaves
def LowPriceR9B96I57S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 10899 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8003b00ec0e0c203bb02c3820c3b02ee802e0c0e03bb0c203b820b0c383082eec20b02e02c2820b0ef082e80e03b02c20b820b082ee03830ec20b082e082c20bbb082c3820b0ec20b820b0e082c3b082eeee802f028082ec0b0c20b83082ee083c3082e0c20bbb0c3830ec20b082e082c20bb830e0c3b082c20b820b082eec20b0e082c3b082e082c38230ec3b830e0c3b08c23830ee0c3830ec30e0c3bb0c832c38320cb0eee8082e00e8082ef082c0e03b820b0380eec0e0f0c3832e0c23830ef082c3820f0ee820b082e08c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR9B96I57S7P105 : Quote := Quote.make 9 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR9B96I57S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 663 leaves
def LowPriceR9B96I58S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 7457 1250, Fr.frac 1 256, Fr.frac 128083821 134217728,
    0x3ba80000ee830303830ee80b0c3080ee83038082eeeee80c203b080ec0b0c20b83082ee082c3082e0c20bbb80e0c3b082c3082e0c20bb80e03b0c20b83082eeee80e028082ef038082ec3082e0383082ef03830ec3082e082c0e03bb830e0280ef082c0e0c3b8203b0c3830eeee83080ee082c0e0c20bbb0c20b80b080eec0e0c3b082c30e820b080eee0c0b83082ec20b03830ee080ec30e0c0bbbb820b0c38302ee03830ec0b082e082c0e0c3bbb082c20b820b03830eec30e0c3b0c20b820b082ee0c20b80b082ec20b080ee080ec30e0c3bbb80e0c3b0c0b80b082ee0c0b80b082ec20b080ee080ec30e0c3bbb082c203b8203b0c3830eec30e0c3b0c20b820b082ee0c20b820b082ec20b080ee080ec30e0c3bbb830e0c3b0c20b820b082ee0c20b820b082ec20b03830ee03830ec30e0c0bbbb082c203b9c30e0c3b0c0b80b082ee79eeeeeeee⟩

def LowPriceR9B96I58S0P105 : Quote := Quote.make 9 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR9B96I58S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
