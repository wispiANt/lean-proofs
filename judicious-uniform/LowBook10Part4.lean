module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 472 leaves
def LowPriceR9B96I58S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 13039 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbc0302ec202cbba802c08082ee02c0b0383082ee080ec3082e082c0e03bbbb02c0b02e80e02c20bb02c2820b082eec32082c3b0e820b03830ee0380ec302e02c20bbb0c3830ec20cb820b02e082c20bb0c830eee0c38302ec20b082e082c20bb83082e0c3b082c20b820b082eec20b082e082c20bb0c3832e082c23820b0ec320cbbb082c820b2c820b2082cb2ee802e0380ef082c0e082f082c0e0b820f082ee820b082c0e03b823082eec30e0c3b0c3830ee0382c30e0bb0c3830ec20b820b082ee083c20b820bc20b0e0c3bb0c832c820b2e820b0c20b80ee0282f082c23830ec230e820b086eeeee⟩

def LowPriceR9B96I58S10P105 : Quote := Quote.make 9 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR9B96I58S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 494 leaves
def LowPriceR9B96I58S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 18967 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc2080b02ec0cbba8308080eec203b0c20b8203b0c0b820b082eee0c203b820f03830eec3082e02c20bb080ec0e0c3b830e0c3b0c0b820b082eee082c0e03b820b0c3830eec302e0c20bb082c20b820b082ee0c3830ec20b08e0c3bbbb0830ec30e80b02e082c20bb0c820b0eec20b2830e0c3b0832e02c3820b02ec30e0c3bb082c3820b0ee082c23820b0ec30e0cb830e0c3b0c82ec20b0e082c3bb082c820b2ee800b808ee020b80ef0c20b83082ec20f0382e0c2380ef0c380ec30e0cb820f082ee83082e03b082c320b820b082eec320b082e082c23b0c832e0c3823c20bb0c832e820b0c382e0282f0c82c3282309eeeee⟩

def LowPriceR9B96I58S11P105 : Quote := Quote.make 9 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR9B96I58S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 530 leaves
def LowPriceR9B96I58S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12647 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbb0202c20c0bbbc2080b0ec0bba803f03080ee830c3080ee80b0c20b83082eeec302e080ec0e0c20bbb080ec20c3b80b02e082c20bb082c0b820b082eee0c0b83082ec20b080ee080ec30e0c3bb820f082e0c20b8308ef0380ec30e0c3b80e082f0c3830eeec0e0c3b0c3830ee0c3830ec30e02c3bb0c3830ec20cb830e0c3b0c832ee0c23830ec230e0c3b830e0c3b0c3830eec30e0c3b0c82e0c82c20bbbb082c2832082c3b082ec32820b0e082c3b082e082c38230ec20bb082ee83082c3082e0c20bb8230382ee00a0b80ef0380ec20b082e0c23b820b0c382ec208f082e0c382f082c23830ee820b082e0c3b082c23830eec320b08e08c3b082e823082e08f08c2836eeee⟩

def LowPriceR9B96I58S12P105 : Quote := Quote.make 9 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR9B96I58S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 475 leaves
def LowPriceR9B96I58S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 2811 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8003b02c0e0c203bb02c3820c3b02ee802e0c0e03bb0c302e820b0c383082eec20b02e0820bc20bb0832e80e03b02c20b820b082ee03830ec20b082e082c20bbb082c3820b082ec32820b082e082c3b082eeee80f028082ec0b0c20b83082ee080bc3082e0c20bbb0c20b83082ec20b082e082c20bb83082e0c3b082c20b820b082eec20b0e082c3b082e082c3820b0ec23b830e0c3b082c20b830ee0c3830ec30e0c3bb0c3832c38320cb0eee8082e00e8082ef082c0e03b820b0380eec30e082f0c3830ee0c20b830ef082c3820f0ee820b0382e08c20bb0c3830ec320cb830e0b0c3831eeeeeee⟩

def LowPriceR9B96I58S7P105 : Quote := Quote.make 9 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR9B96I58S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 717 leaves
def LowPriceR9B96I59S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 12459 2000, Fr.frac 1 256, Fr.frac 63951773 67108864,
    0x3ba80000ee83030380ee80b0c3080ee8300b8082eeeee80c203b080ec0b0c20b83082ee082c3082e0c20bbb80e0c3b080ec3082e0c20bb80e03b0c20b83080eeeee80e0203bb038082ec3082e00e83082ef03830ec20b0380ee082c0e03bb830e0c20bb082c30e0c3b80e03b0c3830eeee83080ee082c0e0c20bbb0c20b820b0380eec30e0c0bb0c3820bc30e0c20bba0c20b80b082ec20b0c3830ee03830ec302e0c20bbbb820b0c383082ee03830ec0b082e082c0e0c3bbb082c203b820b0c3830eec30e0c0bb082c20b820b082ee0c20b820b082ec20b03830ee03830ec30e0c0bbbb80e0c3b0c20b80b082ee0c0b80b082ec20b080ee080ec30e0c0bbbb082c0e0c3b8203b0c38302eec30e0c0bb02c20b820b082ee02c20b820b082ec20b03830ee03830ec30e0c0bbbb830e0c0bb02c20b820b082ee02c20b820b082ec20b03830ee03830ec30e0c20bbbb082c0e0c3b9c30e0c0bb02c20b820b082ee79eeeeeeee⟩

def LowPriceR9B96I59S0P105 : Quote := Quote.make 9 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR9B96I59S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 487 leaves
def LowPriceR9B96I59S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 26459 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbc0302ec202cbba802c08082ee02c30383082ee080ec3082e082c203bbbb02c0b02e80e0c20bb02c2820b082eec32082c3b0e820b03830ee0380ec302e02c20bbb0c3830ec320cb820b082e082c20bb0c380b0eee0c38302ec20b082e082c20bb83082e0c3b082c20b820b082eec20b082e082c20bb082c3830ee082c20b820b08ec320cbbb082c820b2c2820b2082cb0eee802e0280ef082c0e082f082c0e0b820b082ee820b082c0a03b823082eec30e0c3b08c23830ee0c382c30e0bb08c3830ec320b8320b082ee082c20b820bc20b0e0c3bb08c832c820b2e820b0c20b80ee0c23b082c23830ec230e820b086eeeee⟩

def LowPriceR9B96I59S10P105 : Quote := Quote.make 9 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR9B96I59S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 512 leaves
def LowPriceR9B96I59S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4769 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc2080b02ec0cbba8308080eec203b0c20b8203b0c0b80b082eee0c203b80f03830eec3082e02c20bb080ec0e0c3b830e0c3b0c0b820b082eee082c0e03b820b0380eec302e0c20bb082c20b820b082ee0c23830ec20b082e0c3bbbb0830ec0b0e820b082e082c20bb02c820b0eec20cb2830e0c3b0c830ee082c20b820b082ec30e0c3bb082c3820b0ee082c20b820b082ec30e0c3b820b0e0c3b0c832ec20b0e082c3bb082c820b2ee80380ee00e80ef0c20b83082ec20b0382e0c280ef0c3830ec30e0c3b820b082ee83082e03b082c30a0b820b082eec30e0b082e082c23b08c832e0c3823c20bb08c832e820b0c382e0c23b0c82c3282309eeeee⟩

def LowPriceR9B96I59S11P105 : Quote := Quote.make 9 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR9B96I59S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 484 leaves
def LowPriceR9B96I59S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 46447 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8003b02c0e0c203bb02c3820c3b02ee802e0c0e03bb0c302e820b0c383082eec20b02e0820bc20bb0832e80e03b02c20b820b082ee038302ec20b082e082c20bbb082c20b820b082ec32820b082e082c20bb082eeee80f02802ec0b0c20b83082ee080bc3082e0c20bbb0c20b83082ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b08e082c3b082e082c3820b0ec23b830e0c3b082c20b82308ee0c3830ec30e0c3bb08c3832c38320cb0eee8082e0c0e03bb082c0a03b820b0380eec30e03b0c3830ee08c28308ef0c82c3820b0ee820b0382e08c20bb0c3830ec320cb830e0b0c3831eeeeeee⟩

def LowPriceR9B96I59S7P105 : Quote := Quote.make 9 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR9B96I59S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 781 leaves
def LowPriceR9B96I60S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 4073 625, Fr.frac 1 256, Fr.frac 255426481 268435456,
    0x3ba80000ee83030380ee80b0c3080ee8300e8082eeeee80c203b080ec0b0c20b83082ee082c3082e0c0e03bbb80e0c0bb080ec30380ee0c0e03bb80e03b0c0e03b820b0380eeeee80e020bb038082ec3082e00e83082ef0c3830ec20b0380ee082c0e0c3bb8302e0c20bb080ec30e0c3b80e0c3b0c3830eeee83080ee082c0e0c20bbb0c20b820b0380eec303a0c20bb0c3830ec3082e02c20bba0c20b820b082ec203b083c203ba03830ec3082e02c20bbbb820b0c383082ee038302ec0b082e082c0e0c3bbb082c0e03b8203b0c38302eec30e0c20bb082c20b820b0380eee02c20b820b082ec203b0c3830ee0c3830ec302e02c20bbbb80e0c3b0c20b820b082ee0c20b80b082ec20b0380ee080ec30e0c0bbbb082c0e0c3b80e0c3b0c383082eec30e0c20bb082c20b820b080eee082c20b820b080eec203b0c3830ee0c3830ec30e0c20bbbb830e0c0bb082c20b820b080eee02c20b820b080eec203b0c3830ee0c3830ec302e02c20bbbb081ec30e1c7b9c30e1c27b082c20b82709ee79eeeeeeee⟩

def LowPriceR9B96I60S0P105 : Quote := Quote.make 9 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR9B96I60S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 507 leaves
def LowPriceR9B96I60S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1678 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbc0302ec202cbba80c0802ee02c30383082ee082c3082e02c20bbbb02c0b02e80e0c20bb082c2820b082eec320832c3b02e820b03830ee080ec302e02c20bbb0c38302ec320c3b820b082e082c20bb02c3820b0eee0c3830ec20b082e082c20bb83082e0c23b082c20b820b082eec20b082e082c20bb082c3820b0ee082c20b820b082ec230e0cbbb082c2820b0ec2820b0e082cb0eee80e0280ef082c0e082f082c20b820b082ee820b082c0a03b823082eec30e0c3b082c20b830ee0c382c30e0c3bb082c3830ec320b8320b082ee082c20b830a0bc20b08e0c3bb082c832c38320b0ee820b0c20b80ee0c23b082c20b830ec230e820b086eeeee⟩

def LowPriceR9B96I60S10P105 : Quote := Quote.make 9 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR9B96I60S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 491 leaves
def LowPriceR9B96I60S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 48019 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800b02c0e0c203bb02c3820c3b02ee802e0c0e03bb0c302e820b0c283082eec20b02e0830ec20bb0832e80e03b02c20b820b082ee038302ec20b082e082c20bbb082c2820b082ec32820b082e082c20bb082eeee8302802ec0b020b83082ee080bc3082e0c20bbb0c20b83082ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b082e082c23b082e082c3820b0ec20bb83082e0c3b082c20b820b082ee0c3830ec230e0c3bb082c3830ec38320cb0eee8082e00e03bb082c0a03b820b0380eec30e0c3b0c3830ee08c328308ef0c82c3820b0ee820b0380ee08c20bb0c3830ec320cb830e0b0c3831eeeeeee⟩

def LowPriceR9B96I60S7P105 : Quote := Quote.make 9 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR9B96I60S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 843 leaves
def LowPriceR9B96I61S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 68303 10000, Fr.frac 1 256, Fr.frac 127512045 134217728,
    0x3ba80000ee83030380ee830c3080ee8300e8082eeeee80c200bb080ec0b0c20b83082ee082c30380ee0c0e03bbb80e0c0bb080ec30380ee02c0e03bb80e03b082c0e03b820b0380eeeee80e020bb028082ec3082e03c0e0c3bb0c38302ec20b0c3830ee082c30e0c3bb83082e02c20bb0380ec30e0c3b830e0c3b0c0b83082eeee83080ee082c02e0c20bbb0c20b820b0380eec20f03830ee02c20b820b082ef0c3830ec0b082e082c203bb83082e0c3830ef082c0e0c3b80e082f0c3830eeee8203b0c0b83082ee038302ec20b082e082c0e0c3bbb082c0e0c3b8203b0c38302eec3082e0c20bb082c203b820b03830eee082c20b820b080eec0e03b0c38302ee0c3830ec3082e082c20bbbb830e0c3b02c20b820b082ee0c20b80b082ec20b03830ee0380ec30e0c20bbbb082c30e0c3b80e0c3b0c0b83082eec3082e02c20bb082c20b820b03830eee082c20b820b080eec0e03b0c3830ee0c3830ec3082e082c20bbbb830e0c20bb082c20b820b080eee082c20b820b080eec203b0c3830ee0c3830ec302e02c20bbbb081ec30e1c7b9c3082e1c27b082c20b82709ee79eeeeeeee⟩

def LowPriceR9B96I61S0P105 : Quote := Quote.make 9 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR9B96I61S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 513 leaves
def LowPriceR9B96I61S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 6811 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbc20302ec202cbba80c0802ee02c303802ee082c3082e0c20bbbb02c0b02e80e0c20bb082c2820b082eec0b20832c3b02e820b0830ee080ec302e02c20bbb0c380b02ec30e0c3b820b082e082c20bb082c3820b0eee03830ec20b082e082c20bb8302e0c20bb082c20b820b082eec20b082e082c20bb082c3820b0ee082c20b820b082ec20b0e0c3bbb082c2820b0ec2820b0e082c3b0eee80e0282f02c0e03b082c20b820b082ee820b082c3082e823082eec30e0c3b082c20b82308ee0c380ec30e0c3bb082c238230ec320cb830e0b082ee082c20b82308ec20b08e0c3bb082c832c38320b0ee8230c20b80ee0c23b082c32830ec20b0e820b086eeeee⟩

def LowPriceR9B96I61S10P105 : Quote := Quote.make 9 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR9B96I61S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 500 leaves
def LowPriceR9B96I61S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 497 100, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800b02c0e0c203bb02c3820c3b082ee802e00e03bb0c302e820b0283082eec20b02e0830ec20bb0832e8203b02c20b820b082ee03802ec20b082e082c0e03bbb082c2820b082ec32820b082e082c20bb082eeee830802ec0b020b83082ee080ec3082e0c20bbb0c20b83082ec20b0c3830ee082c0e0bb83082e0c20bb082c20b820b082eec20b082e082c20bb082e082c3820b0ec20bb83082e0c20bb082c20b820b082ee0c3830ec20b08e0c3bb082c38230ec238320cb0eee8082e00e03bb082c3082e820b0380eec30e0c3b0c3830ee0383c320bb0c82c3820b0ee820b0380ee08c20bb0c3830ec20f0e830e0b0c3831eeeeeee⟩

def LowPriceR9B96I61S7P105 : Quote := Quote.make 9 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR9B96I61S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
