module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 446 leaves
def LowPriceR8B96I51S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 243 125, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc00f02ec0cbba80f0802ec0b00b80b038302eee0380e03bc0e0c3b02c20b820b03830eee0c20b80a03bc0e03b0c3830ee0380ec30e0c3bbbb082c20b8302e082c20bb02c3820b02eec2082f2820c3b0c830ee0c3830ec30e0c3bb0832c20b8320cb082ee0c3830ec30e0c3b830e0c3b0c3830eec320cb082e0c82c23bb0c832c8320b2ee80380ee020b808ef0380ec0e03b082c30e83082ee0382c30e0c3bb80e03b082c20b823082eec30e0cb0c82e08c2830ef082c3830ee082c20b820b08ef082c8232e80e0f0c23830ee0c2382f08c3830ec20b820f0836eeeee⟩

def LowPriceR8B96I51S10P105 : Quote := Quote.make 8 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR8B96I51S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 465 leaves
def LowPriceR8B96I51S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 7473 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb00c03bbc00f0ec0bba80820bf002e8020b80380eeec0e02c203bb02c20b830e02c20bb0c3820b082eee0820bc302e02c20bb820b0c283082ee082c3082e0c20bbbc20b0830ee03830ec30e0c3bb0830ec20cb830e0c3b0c3830eee0c3830ec30e0c3b820b0c3a082c20bbc30e0c3b0c832e0c3832c20bbbb082c0b830e082c3b082ec32820b02e082c20bb0832e082c3820b0ec20bb082ee830c0e03b830382ee0c0e0b808ef082c30e0c3b820b0382ec20b082e0c3b08c2830ee0c382c320bb823082e0c23b082c20b8230eec30e082f082e0c832f082e80e0f0c82e0382f082c382309eeeee⟩

def LowPriceR8B96I51S11P105 : Quote := Quote.make 8 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR8B96I51S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 497 leaves
def LowPriceR8B96I51S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 5311 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c20cbbc032cba80e00b80a0bf0c02f0380f0830eee8203b0380ec20b080ee082c30e0c0bbb802e0c20bb082c3082e0c20bb820b0c23830eeeec0b082e0c380b02ec30e082c20bbb082c20b830e082c0bb0c832ee082c203b820b0c3a082c20bbc20c3b0832e0c3830ec30e0c3bb820b082e082c20bb082c30e820b082ee082c20b823082ec20b082e08c3bbc20b082e0832c20bb0c38230ee082c20b830a0cbc30e0cbbb0c820b2c820b2082cb0ee80e082f0c2380ec20b0c382e082c20bb80e0f0c2380eee08c08e0b808ef0c3830ec30e0cb820b082ec20b082e082c3b82308e0c3b0c82ec32082f0e82308e08f0c836eeee⟩

def LowPriceR8B96I51S12P105 : Quote := Quote.make 8 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR8B96I51S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 564 leaves
def LowPriceR8B96I51S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2079 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f0002eec0302ec202c0bbb0202c3bc0ba80f0c0e0c20bb80e082f082c0e0c0bb82082f0c20b83082eeee0c20b082c20b83082ee0c0e0bb8023a0bf082c203b80e0c20bb02c20b820b080eeec02f02e082c20b820c3b0830eef02c0b830e082f0830eee820b082e082c0e03bb03830ec30e0c0bb830e0c3b02c20b820b082eee082c0e03b820b0382ec30e0c3b08c20b830ee0c382c30e0c3bbb0c380b02ec30e0c3b820b082e082c20bb082c3820b0eec320c3b082e0c3832c20bb820b08e0c3b0c3830ee0c3832c320bb0c82c20b820b082eeec30e082c3b0832e0820bc20b82320cbc320cbb0c832e823082e082f082c20b82308ee08c20b830ef082c20b830ec230e0cb820f08ee08c2382f082c38230ec32820f09eeee⟩

def LowPriceR8B96I51S14P105 : Quote := Quote.make 8 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR8B96I51S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 458 leaves
def LowPriceR8B96I52S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 3941 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc00f02ec0cbba80f0802ec0b00b80b038302eee0380e03bc0e0c3b02c20b820b03830eee0c20b80a03bc203b0c3830ee0380ec30e0c3bbbb082c20cb8302e082c20bb02c3820b02eec32082f2820c3b0c3830ee0c3830ec30e0c3bb0832c20b8320cb082ee0c3830ec30e0c3b830e0c3b0c3830eec320cb082e0c82c20bbb0c832c8320cb2ee80380ee020b808ef0380ec0e03b082c30e823082ee0382c308e0c3bb80e03b082c0e0b820b082eec30e0c3b0c382e08c2830ef082c38230ee0c82c20b820b08ef082c8232e80e0f0c23830ee0c2382f08c3830ec20b820f0836eeeee⟩

def LowPriceR8B96I52S10P105 : Quote := Quote.make 8 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR8B96I52S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 482 leaves
def LowPriceR8B96I52S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3763 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb00c03bbc00f0ec0bba800bf002e800b80380eeec0e02c203bb02c203b830e02c20bb02c0b820b082eee0820bc302e02c20bb820b0c283082ee082c3082e0c20bbbc20b0830ee03830ec30e0c3bb03830ec20c3b830e0c3b0c3830eee0c3830ec30e0c3b820b0c3a082c20bbc30e0c3b0c3830ee0c3830ec320bbbb082c0b830e082c3b082ec32820b082e082c20bb0c832e082c23820b0ec320bb0c832ee830c0e03b830382ee0c0e0b808ef082c30e0c3b820b0382ec20b082e0c23b082c2830ee0c382c320bb823082e0c23b082c20b8230eec230e082f082e08c832f082e80e0f0c382e0382f082c382309eeeee⟩

def LowPriceR8B96I52S11P105 : Quote := Quote.make 8 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR8B96I52S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 509 leaves
def LowPriceR8B96I52S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2123 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0200ec20c3bbc032cba80e03820bf0c02f0380f080eee8203b080ec20b080ee082c0e0c0bbb80e020bb082c3082e0c20bb820b0c23830eeeec0b082e0380b02ec30e082c20bbb082c20b830e082c20bb0c830eee082c203b820b0c3a082c20bbc20c3b0830ee0c3830ec30e0c3bb820b082e082c20bb082c30e820b082ee082c20b823082ec20b082e082c23bbc20cb082e0c832c20bb082c3820b0ee0c82c20b8230a0cbc230e0c3bbb0c820b2c2820b0e082c3b0ee80e082f02380ec20b0c380ee082c20bb80e0f0c2380eee08c08e0b80ef0c3830ec30e0cb820b082ec320b082e082c3b82308e0c3b0c82ec232082f0e82308e08f0c836eeee⟩

def LowPriceR8B96I52S12P105 : Quote := Quote.make 8 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR8B96I52S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 592 leaves
def LowPriceR8B96I52S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 511 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f0002eec0302ec202c0bbb0202c0bbc0cba80f0c0e0c20bb82082f082c0e0c3b82082f0c20b8308eeee0c20b08c20b83082ee0c0e0bb8023a0bf082c203b80e0c20bb02c20b820b080eeec02f02e082c20b820c3b0c830eef082c0b830e0832f0c830eee820b082e082c203bb03830ec30e0c0bb830e0c3b02c20b820b082eee082c0e03b820b082ec30e0c3b08c20b8308ee0c382c30e0c3bbb0c0b820b082ec30e082c0bb820b082e082c20bb082c20b820b082eec30e0c3b082e0c3830ec20bb820b082e08c3b082c3830ee0c3830ec30e0bb0c3832c20b820b082eeec0b0e082c0bb0832e0c820bc20b820b0e0cbc320cbb0c832e823082e082f082c20b8308ee08c20b80ef082c20b8230ec20b0e0cb820f08ee08c2382f0c82c238230ec32820f09eeee⟩

def LowPriceR8B96I52S14P105 : Quote := Quote.make 8 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR8B96I52S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 466 leaves
def LowPriceR8B96I53S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2497 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc00f02ec0cbba80f0802ec0b00b80b038302eee0380e03bc0e03b02c20b820b03830eee0c20b80a03bc203b0c3830ee0380ec30e0c3bbbb080ec20cb8302e082c20bb02c3820b082eec320832f2820c3b0c3830ee0c3830ec30e0c3bb0832c20b830e0c3b082ee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c832c20bbb0c832c8320cb2ee80380ee020b808ef0380ec0e03b082c30e823082ee0382c308e0c3bb80e03b082c0e0b820b082eec30e0c3b0c382e082c2830ef082c238230ee0c82c20b820b08ef082c8232e80e0f0c23830ee0c2382f08c3830ec20b820f086eeeee⟩

def LowPriceR8B96I53S10P105 : Quote := Quote.make 8 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR8B96I53S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 489 leaves
def LowPriceR8B96I53S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 7577 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb00c03bbc00f0ec0bba803f002e800b8080eeec0e0c203bb02c203b830e02c20bb02c0b820b082eee0820bc302e0c20bb820b0c283082ee082c3082e0c20bbbc20b080ee0380ec30e0c3bb03830ec320c3b830e0c3b0c3830eee0c3830ec30e0c3b820b0c3a082c20bbc30e0c3b0c3830ee0c3830ec320bbbb0832c0b80b0e082c0bb0832ec32820b082e0c832c20bb0c832e082c20b820b0ec320cbb0c832ee830c0e03b830382ee00e0b808ef082c30e0c3b820b0382ec20b082e08c23b082c28230ee0c380ec30e0bb823082e0c23b082c20b82308eec230e082f082e08c832f082e80e0f0c382e0382f082c382309eeeee⟩

def LowPriceR8B96I53S11P105 : Quote := Quote.make 8 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR8B96I53S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 518 leaves
def LowPriceR8B96I53S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 5301 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0200ec20c3bbc032c3ba80e03820bf0c02f0380f080eee8203b080ec0b080ee082c0e0c3bb80e03b082c302e0c20bb820b0c3830eeeec0b082e038302ec302e082c20bbb082c20b80b0e082c20bb0c80b0eee082c203b820b0c3a082c20bbc20c3b0830ee0c3830ec30e0c3bb820b082e082c20bb082c30e820b082ee082c20b820b082ec20b082e082c20bbbc20c3b082e0c3830ec20bb082c3820b0ee0c3832c20b820b0a0c3bc20b0e0c3bbb02c820b0ec2820b0e082c3b0ee80e082f0380ec20b0382e082c20bb80e0f0c2380eee0c08e0b80ef0c3830ec30e0c3b820b082ec320b082e082c23b82308e0c3b0c382ec232082f0e82308e08f0c3836eeee⟩

def LowPriceR8B96I53S12P105 : Quote := Quote.make 8 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR8B96I53S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 619 leaves
def LowPriceR8B96I53S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2007 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f0002eec0302ec200ec0c3bbb0202c0bbc0cba80f0c0e0c20bb8202f082c0e03b8208f0c3830eeee0c230c20b83082ee0c0e0bb8023a0bf02c203b80e0c0bb02c20b820b080eeec02f082e082c20b80e0c3b0c3830eef082c20b830e0c830ef0c3830eee80b082e082c20bb0380ec30e0c0bb830e0c3b0c20b820b082eee082c0e0b820b082ec30e0c3b08c20b8308ee0c382c30e0c3bbb02c0b820b082ec20b02e082c20bb820b082e082c20bb082c20b820b082eec30e082c3b0c832e082c3820b0ec320cbb820b082e08c23b082c20b8230ee0c3830ec30e0cbb0c3830ec320b8320b082eeec0b0e0832c20bb0832e0c3820bc20b820b0e08c3bc320cbb0c832e823082e082f082c20b8308ee08c20b80ef082c20b8230ec20b08e0c3b820f082ee08c20b82f0c82c238230ec32820f09eeee⟩

def LowPriceR8B96I53S14P105 : Quote := Quote.make 8 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR8B96I53S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 464 leaves
def LowPriceR8B96I53S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 31753 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0c0bbba80200bb080ec0e0383082ef02c82082f0ee830380ee02c302e0c20bbb082c0e0c3b80e03b0c0b83082eec320cb0e0c80b0ec3b830e0c3b082c20b820b082ee0c3830ec20b082e082c20bbb082c3820b0ec3820b0e082c3b0eeee82080ef020b8080eec0e02f0c20b83082ee082c0a03b820b0380eef0c3830ec20b082e082c20bb830e0c3b0c3830eec320cb0e0c832c3b830e0c3b0c3830ee082c30e83082ef0c832c3820b0eee830380ee020b83082ef082c0e03b820b0380eec308e0c3b0c832e0c3830ec320cbb820b0382e0c0e80ef0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR8B96I53S7P105 : Quote := Quote.make 8 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR8B96I53S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 543 leaves
def LowPriceR8B96I54S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 5201 1250, Fr.frac 1 128, Fr.frac 124578257 134217728,
    0xbba8030308300eee80b0c03a0c203bb820b0c0e03b80b0c383082eeeee802f02c0e0280ef0380ec20b0c20b83082ee082c3082e0c20bbb830e0c0bb080ec3082e0c20bb80e03b0c20b83082eeee802e028082ef0383082ec0e03b0c3820bc3082e0c20bba0c38302ec20b0c3830ee080ec30e0c0bbbb80b0380ee0820bc302e03c203bbb0c20b820b080eec0e0c3b0c20b80b082ee0c383082ec20b080ee082c30e0c3bbb8203b0c38302ee0c38302ec0b082e082c0e0c3bbb02c20b820b03830eec0e0c3b0c383082ee0c383082ec20b082e082c0e0c3bbb80e0c3b0c383082ee0c0b80b082ec20b080ee0830ec30e0c0bbbb082c20b827039ec0e0c3b0c38302ee0c39c20b082e7b9eeeeeee⟩

def LowPriceR8B96I54S0P105 : Quote := Quote.make 8 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR8B96I54S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 479 leaves
def LowPriceR8B96I54S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 20251 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc00f02ec02cbba830802ec300b80b08302eee0380a03bc0e03b02c20b820b03830eee0c0b83082ec203b0c3830ee0380ec30e0c3bbbb080ec20cb8302e082c20bb02c3820b082eec320832f0e80e0c3b0c3830ee0c3830ec30e02c3bb0c830ec20b830e0c3b082ee0c20b83082ec20b0e082c3b8308e0c3b0c3830eec30e0c3b082e0c3832c20bbb0c832c8320cb2ee80380ee020b808ef0380ec0e03b0820bc30e03ba0382c3082e0c3bb80e03b082c30e0b820b082eec30e0c3b0c3832e083c20bb082c238230ee0c382c30e820b082ef082c820b2e80e0b0c23830ee0c282f08c3830ec20b820b086eeeee⟩

def LowPriceR8B96I54S10P105 : Quote := Quote.make 8 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR8B96I54S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 498 leaves
def LowPriceR8B96I54S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3813 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb00c03bbc00f02ec0bba803f00e800b8080eeec0e0c203bb02c203b80e02c20bb02c0b820b082eee080ec302e0c20bb820b083c20ba082c3082e0c20bbbc20b080ee080ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e082f0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbb0832c20b80b0e082c20bb0832ec0f2820cb082e0c832c20bb0c832e0c832c20b820b08ec320cbb0c832ee8300e03b830382ee00a0b808ef082c308e0c3b820b0382ec20b082e08c20bb0c823c20ba0c3830ec30e0bb823082e0c23b082c20b82308eec20b0e0c3b082e08c2832f0c82e80e0b0c382e082f082c382309eeeee⟩

def LowPriceR8B96I54S11P105 : Quote := Quote.make 8 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR8B96I54S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 525 leaves
def LowPriceR8B96I54S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10583 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0200ec20c3bbc032c3ba80e03820bf0c0f0380b080eee8203b080ec0b0c0ba082c0e03bb80e03b082c30e0c3b820b0c3830eeeec0b082e038302ec302e082c20bbb0830ec20b80b02e082c20bb0c3820b0eee082c203b82082f0c3830eec20c3b0c3830ee0c3830ec30e0c3bb820b082e082c20bb0c3820bc30e0c3ba082c20b820b082ec20b082e082c20bbbc320c3b082e0c3830ec320cbb082c3820b0ee0c3830ec20b8208f082ec20b0e08c3bbb02c820b0ec28320cb0e082c3b0ee80e082f0380ec20b0382e082c20bb820b0c2380eee0c0a0b80ef0c23830ec230e0c3b820b082ec320b0ca082c23b82308e0c3b08c382ec230e082f0e82308e08f0c3836eeee⟩

def LowPriceR8B96I54S12P105 : Quote := Quote.make 8 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR8B96I54S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 486 leaves
def LowPriceR8B96I54S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 32639 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0c0bbba80200bb080ec0e0283082ef02c820c3b02ee830380ee02c302e0c20bbb082c0e0c3b80e03b0c0b80b082eec320cb0a0c3820b0ec3b830e0c3b082c20b820b082ee0c20b83082ec20b082e082c20bbb082c3820b0ec3820b0e082c3b0eeee82080ef020b8080eec203b0c203b830380eee082c3082e820b0380eef0c20b8308ec20b082e082c20bb830e0c3b082c23830eec230e0cb0e0c832c3b830e0c3b0c3830ee0c3820bc30e0c3bb0c832c3820b0eee830380ee00e83082ef082c0e03b820b0380eec3082e0c23b083c3a0c3830ec320cbb820b0380ee08c0e0bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR8B96I54S7P105 : Quote := Quote.make 8 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR8B96I54S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 572 leaves
def LowPriceR8B96I55S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 43173 10000, Fr.frac 1 128, Fr.frac 124321879 134217728,
    0xbba8030308302ee80b0c03a0c203bb820b0c0e03b80b0c0b83082eeeee802f02c0e0280ef0380ec20b0c20b83082ee082c3082e0c20bbb830e0c0bb0380ec3082e0c20bb80e03b0c20b83082eeee80e028082ef00b83082ec0e03b0c3820bc3082e02c20bba0c383082ec20b0c0e830ee0380ec302e0c20bbbb80b0380ee0820bc302e02c203bbb0c20b820b0380eec0e0c3b0c20b820b082ee0c0b83082ec20b0380ee080ec30e0c3bbb8203b0c38302ee0c38302ec0b082e082c0e0c3bbb082c20b820b03830eec30e0c3b0c0b80b082ee0c0b80b082ec20b080ee080ec30e0c3bbb80e0c3b0c0b80b082ee0c0b80b082ec20b080ee03830ec30e0c0bbbb082c203b8270c39ec30e0c3b0c383082ee0c0b9c20b082e7b9eeeeeee⟩

def LowPriceR8B96I55S0P105 : Quote := Quote.make 8 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR8B96I55S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
