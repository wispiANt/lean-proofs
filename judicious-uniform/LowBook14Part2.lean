module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 416 leaves
def LowPriceR13B96I60S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2627 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300eec080b02ef032ea8028080eec203b0c0e8203b0380b082eee0c20b830380eec302e0c20bb082c20b8203b0c3830eee082c20b820b0382ec30e0c3b02c20b820b082ee0c3830ec2308e0c3bbbb0c382082f082ec32082c3b820cb082e0c3830ec20cbb0820bc20ba082c3820b0ec320cb830e0c3b0c82ec20b0e082c3bbc20b2082cba800b80ee02382f0c0e83082ec20b082e08c20bb0c382c30e0b820b082ee8082e03b082c30e823082eec320b082e082c23b08c832e0c382c20bb08c832e8230382e08f082c282309eeeee⟩

def LowPriceR13B96I60S12P105 : Quote := Quote.make 13 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR13B96I60S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 504 leaves
def LowPriceR13B96I60S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3377 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3002c00bbb0080ef00b02eec032f02ea800ee020b823f080ec203b0c0b820b080eee8082e0c20bb028082ec0e0c3b0c0b820b082ee83082e0c20bb082c20f082e820b0c20b830eeeec0b082e038302ec30e082c20bbb082c32830e082c20bb0c80b0eee082c20b820b080eec20b082e0830ec20c3bb820b0380ee0820bc20bb0c3830ec30e0c3b820b082eec20b082e082c20bb082c3820b082ee0c82c20b820b082ec20b0e082c3bbb0832c0b820b0a082c3bc20ba83082e082f02380ec20b0382e08c20bb820b0c2382ee0c20b82f0c23830ec20f082e820b082ec20b08e0c3b0c82e82308e0b08c282ec20b0e0cb082e82308e08f08c2836eeee⟩

def LowPriceR13B96I60S14P105 : Quote := Quote.make 13 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR13B96I60S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 332 leaves
def LowPriceR13B96I60S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 84587 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc03b03820b082ee0203b80f0c20b83080eeec302e082c20bb0832e080ec20cb830e0c3b0c832ec0b2082cbbba8002e0203bb02c3082e0c20bb820b0c20b83082eec30e082f0c832e082c20b820b082ef082c832e820b0c20b83082ee082c30e0c3bb082c20b820b0ec20b8230e0c3b082eee82080ef00e8082ec20b0c380ee083c20bb0c82c23820b0ee83082e0c23b0c3830ec20f0e80e0b0c3831eeeeeee⟩

def LowPriceR13B96I60S7P105 : Quote := Quote.make 13 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR13B96I60S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 482 leaves
def LowPriceR13B96I61S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 121933 10000, Fr.frac 1 256, Fr.frac 15591281 16777216,
    0xa80002e002e0c0e020bbbba800b0c0f0c0e03b830380eee820b0c082e0c20bb820b0c20b83082eeee802f080ec0e0c0bb080ec3082e0c20bb80e0c3b02c0e03b820b03830eeee802e0c203bb00b83082ec3082e028302ef080ec30e0c3b830e0c3b0c20b820b080eeee80b080ee082c302e0c20bbb0c20b820b080eec0e03b080bc30e0c3ba0c383082ec20b080ee082c0e0c3bbb820b0c38302ee03830ec0b082e082c203bbb082c20b820b03830eec0e0c3b0c0b80b082ee0c0b83082ec20b082e082c0e0c3bbb8203b0c383082ee0c383082ec20b082e082c0e0c3bbb082c20b9c0e1c7b0c0b8709ee79eeeeeeee⟩

def LowPriceR13B96I61S0P105 : Quote := Quote.make 13 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR13B96I61S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 410 leaves
def LowPriceR13B96I61S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 32793 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0302ef002f2ea800802ee02c303802ee082c3082e0c20bbbb0380f082ec30e0830ec20bb820b080ee080ec30e0c20bbb03c0b80b0e082c20bbc30e083c3ba03830ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b082e082c20bb0c832e082c20b820b08ec320cbbbc202cb2082c382082f0ec3ba820f082c20b082c20b83082ee820b082c308e83082eec30e0c3b082c20b830ee0382c30e0bb08c3830ec20b820b082ee082c20b830ec230e0cbb0c832c820b2e8302382e0282f08c282c3282309eeeee⟩

def LowPriceR13B96I61S11P105 : Quote := Quote.make 13 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR13B96I61S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 429 leaves
def LowPriceR13B96I61S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 20967 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300eec080b02ef032ea808080eec203b0c0e820b0380b082eee020b830380eec02e0c20bb082c203b8203b0c38302eee082c20b820b082ec30e0c3b02c20b820b082ee0c3830ec20b082e0c3bbbb0c382082f0832ec32082c3b820c3b082e0c380b0ec320cbb0c820bc20ba082c20b820b082ec30e0cb820b0e0c3b0c832ec20b0e082c3bbc20b20832cba80380ee02382f00e8082ec20b082e0c20bb0c382c30e0b820b082ee808e03b082c2308e823082eec30e0b082e082c23b082c832e0c382c20bb08c832e8230382e08f0c82c282309eeeee⟩

def LowPriceR13B96I61S12P105 : Quote := Quote.make 13 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR13B96I61S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 516 leaves
def LowPriceR13B96I61S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 53 80, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3002c00bbb0080ef00b02eec0832f02ea800ee020b823f080ec203b00b80b080eee802e020bb02802ec203b0c0b80b082ee8082e020bb082c20f082e820b0c380eeeec0b082e038302ec302e082c20bbb082c30e80b02e082c20bb0c820b0eee082c20b820b082ec20b082e03830ec30e0c3bb820b0380ee0820bc20bb0c3830ec30e0c3b820b0c82eec20b082e0c830ec20bb082c20b820b082ee0c3832c20b820b082ec20b082e082c23bbb0830ec20b8320cb0a0c832c20bbc20cba8082e082f0380ec20b0382e08c20bb820b0382ee0c20b82f0c2380ec20f082e820b082ec20b08e0c3b08c382e82308e0b08c282ec20b0e0cb082e82308e08f08c2836eeee⟩

def LowPriceR13B96I61S14P105 : Quote := Quote.make 13 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR13B96I61S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 340 leaves
def LowPriceR13B96I61S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 43739 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc03b03820b082ee0203b80f0c20b83080eeec302e082c20bb0832e080ec20cb830e0c3b0c830eec20b2082cbbba8002e0203bb02c3082e0c20bb820b0c20b83082eec30e082f0c3832e082c20b820b082ef082c832e820b0c20b83082ee082c308e0c3bb082c20b820b08ec20b820b0e0c3b082eee82080ef00e8082ec20b0c380ee083c20bb0c832c23820b0ee83082e0c23b0c3830ec20f02e80e0b0c3831eeeeeee⟩

def LowPriceR13B96I61S7P105 : Quote := Quote.make 13 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR13B96I61S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 391 leaves
def LowPriceR13B96I62S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 47603 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xef002f02eea8020200bbb02c0e02c203bb8200bb038203bc302e082c20bba020b83082ec02e0c20bb082c2820b082ee0c20b83082ec20b082e082c20bbbbc0b0e0832c20bb082e02c3820b082ec20cb820b082e082c2820b0ef0c832ec320cbba80082e8028082eec0b0380ee082c0e0bb082c20b83082ec20b082e082c20bb83082e0c3b082c23830eee0c20b8308ec0e0b0c82e082c20bbb082c38232c20b8320b08ec32820b0e0cb08ee80382e023b082c30e82308ec20b0e80e0b0c86eeeee⟩

def LowPriceR13B96I62S10P105 : Quote := Quote.make 13 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR13B96I62S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 418 leaves
def LowPriceR13B96I62S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 33001 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec0302ef002f2ea800802ee02c303802ee082c3082e0c20bbbb0380f082ec302e0830ec20cbb820b080ee080ec30e0c20bbb02c0b80b0a082c20bbc0b0e082c3ba03830ec20b082e082c20bb8302e0c20bb082c20b820b082eec20b082e082c20bb0c832e082c20b820b082ec320cbbbc32082cb0e082c3832082f0ec3ba80f02c20b0c20b83082ee820b082c308e83082eec30e0c3b082c20b8308ee0382c30e0bb082c3830ec320b8320b082ee082c20b830ec20b0e0cbb08c832c820b2e8302382e023b082c282c3282309eeeee⟩

def LowPriceR13B96I62S11P105 : Quote := Quote.make 13 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR13B96I62S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 450 leaves
def LowPriceR13B96I62S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 20901 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300eec080b02ef00f2ea808080eec203b0c0e820b0380b082eee020b83080eec0e0c20bb082c203b8203b0c38302eee02c20b820b082ec0e0c3b02c20b820b082ee0c3830ec20b082e0c23bbbb0c0b82082f0830eec32082c0bb820c3b0832e0c3820b082ec30e0c3bb0c820bc20ba082c20b820b082ec20b0e08c3b820b082e08c3b0c3832ec20b082e082c3bbc20b20c832cba80380ee0282f00e8082ec23082e0c20bb0382c30e0c3b820b082ee808e03b082c2308e823082eec30e0b082e082c20bb082c3832e08c382c20bb082c832e8230382e03b0c82c282309eeeee⟩

def LowPriceR13B96I62S12P105 : Quote := Quote.make 13 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR13B96I62S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 562 leaves
def LowPriceR13B96I63S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 134389 10000, Fr.frac 1 256, Fr.frac 15516199 16777216,
    0xa8000e002e00e00bbbba800b0c0f0c0e03b830380eee820b02c30c3a0c0a03bb820b0c0e03b830380eeeee80b080ec0e0c20bb0380ec0b0380ee082c0e03bb80e0c0bb082c30e0c3b8203b0c3830eeee802e0c203bb00e83082ec3082e082c0e0c3bb03830ec3082e0c20bb830e0c20bb082c203b820b0c3830eeee80b0380ee082c302e0c20bbb02c30e820b0380eec20b080ee080bc30e0c3bb0c3830ec30e0c0bb830e0c20bb02c20b820b03830eeee8203b0c383082ee038302ec0b082e082c0e03bbb082c203b820b0c3830eec20f080ee0c20b820b082ef03830ec30e0c3b830e03830ef02c20b820f0830eeee80e0c3b0c20b80b082ee0c0b83082ec20b080ee082c30e0c3bbb09c279c71e71c279e79eeeeeeee⟩

def LowPriceR13B96I63S0P105 : Quote := Quote.make 13 (Fr.frac 21 11) (Fr.nat 2) LowPriceR13B96I63S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 397 leaves
def LowPriceR13B96I63S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 48353 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xef002f02eea8020203bb02c0e02c203bb8200bb038203bc302e082c20bba020b83082ec02e0c20bb082c2820b082ee0c20b83082ec20b082e082c20bbbbc0b0e0830ec20bb082e02c0b820b082ec320cb820b082e082c2820b08ef0c832ec320cbba80082e802808eec3080ee0c20bb082c20b83082ec20b082e082c20bb83082e0c3b082c20b8230eee0c20b8308ec0e0b0c82e082c20bbb082c3820b0ec20b8320cb082ec32820b0e08cb08ee80382e023b082c30e82308ec320b0e80e0b0c286eeeee⟩

def LowPriceR13B96I63S10P105 : Quote := Quote.make 13 (Fr.frac 21 11) (Fr.nat 2) LowPriceR13B96I63S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 429 leaves
def LowPriceR13B96I63S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6641 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec0302ef002f2ea800802ee0c30802ee02c082e0c20bbbb0380f082ec302e0830ec20cbb820b080ee082c30e0c20bbb02c20b820b0a082c20bbc0b0e082c0bba0380ec20b082e082c20bb830e0c3b082c20b820b082eec20b082e082c20bb082c2820b0ee082c20b820b082ec20b0e0cbbbc32082c3b0e0832c3832082f0ec0bba80f0c20b0c20b83082ee82308c308e83082eec30e0c3b082c20b82308ee0382c30e0bb082c20b8230ec320b8320b082ee082c20b830ec20b08e0cbb082c832c820b2e8302382e023b082c2832c23282309eeeee⟩

def LowPriceR13B96I63S11P105 : Quote := Quote.make 13 (Fr.frac 21 11) (Fr.nat 2) LowPriceR13B96I63S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 358 leaves
def LowPriceR13B96I63S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 93923 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc03b03820b082ee0203b80f00b83080eeec302e082c20bb0c832e080ec20cb830e0c3b0c3830eec20b2082cbbba8002e0203bb02c303a0c20bb820b0c20b83082eec3082e0c20bb0c3830ee0282c30e820b082ef082c820b2e820b08c20b83082ee082c3082e0c20bbb082c20b820b082ec20b820b08e082c3b082eee8203b00e8082ec20b0c3830ee082c0e0bb0c3832c20b820b0ee83082e0c23b0c2830ec20b02e80e0b0c28309eeeeeee⟩

def LowPriceR13B96I63S7P105 : Quote := Quote.make 13 (Fr.frac 21 11) (Fr.nat 2) LowPriceR13B96I63S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 583 leaves
def LowPriceR13B96I64S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 70783 5000, Fr.frac 1 256, Fr.frac 123801423 134217728,
    0xa000e002e00e00bbbba00bc0b0c0b0c0e03b83038302eee8203b02c20f0c20b83082ee820b0c0e03b830380eeeee00b802e0203bbc0e0c20bb0380ec20b0380ee082c0e0c3bb830e0c20bb082c30e0c3b80e03b0c0b83082eeee03c0e0c3b80b0380ee082c3082e0c20bbbc3082e082c0e0c3bb0c3830ec3082e082c20bb8302e0c20bb082c0e03b8203b0c3830eeee03820bc30e03c20bb8203b0c0b83082ee038302ec20b082e082c0e03bbbc20b080ee080ec30e0c3bb0c3830ec30e02c20bb8302e02c20bb082c20b8203b0c3830eeee0c38203bc3082e083c203bb80e0c3b0c20b820b082ee0c0b80b082ec20b080ee080ec30e0c3bbbc20b0830ee03830ec30e0c3bb0c3830ec30e0c0bb8302e02c20bb082c20b8203b03830eeee7bbbbbba⟩

def LowPriceR13B96I64S0P105 : Quote := Quote.make 13 (Fr.nat 2) (Fr.frac 65 31) LowPriceR13B96I64S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 377 leaves
def LowPriceR13B96I64S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 24379 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea000bc0b03820b082ee0203b80b00b83080eeec302e02c20bb0c80b2e080ec20cb830e0c0bb0c3830eec20b2082cbbba0203bc02e0203bb02c20f03830ee820b0c20b820b082eec3082e082c20bb082c3820b0ee083c20b830e0bc30e0c3bb082c820b2e820b082c20b820b082ee0380ec3082e0c20bbb082c20b820b082ec232820b082e082c3b082eee0c0e03b83082e0c23bc20b0c23830ee082c0e0bb08c3832c20b8320b08ee083c20b80e0bc20b02e083c21bbbbbba⟩

def LowPriceR13B96I64S7P105 : Quote := Quote.make 13 (Fr.nat 2) (Fr.frac 65 31) LowPriceR13B96I64S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
