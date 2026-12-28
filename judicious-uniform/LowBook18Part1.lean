module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 286 leaves
def LowPriceR17B96I58S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14397 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea802c3083082ee080ec20b0383082ee0380ec20b082e082c20bbbb080b02ec202c3b820b0a082c20bb082c20ba082c20b830e0c3b0c832ec20b0a082c23bbc0b20832cba802e08f0280ec0e03b082c20b820b082ee80e0b082c308e823082eec0e0b082e082c20bb082c3820b2e08c23832c320bb082c8232e82302382e08f08c282c3282309eeeee⟩

def LowPriceR17B96I58S12P106 : Quote := Quote.make 17 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR17B96I58S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 388 leaves
def LowPriceR17B96I58S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9199 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f0ea80e0383f02c0b080ee8203b082c0b082e820b02c0e820b082eeec0e02c20bb02c2820b082ee0830ec30e082c20bb83082e083c20bb082c20b820b082eec0b02e082c20bb02c3820b02ee082c20b820b082ec20b082e082c20bbbb082c0b820cb0a0c832c20bbc20ba80e082f082c20b082e0c20bb820f02382ee0c08e0b823f0c380ec208f082e820b0c382ec20b082e08c23b082c23830ee820b082e0c23b082c28230eec320b08e08c3b082e823082e08f082c2836eeee⟩

def LowPriceR17B96I58S14P106 : Quote := Quote.make 17 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR17B96I58S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 204 leaves
def LowPriceR17B96I58S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 2921 250, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c080b02ee038080eec203b0832e0c20b820b082ec32082cbbba800b00e8082ec20b082e083c20bb082c832e8082e020bb0c3830ec32830e0b082eee802f080ec3082e0c20bb082c23820b0ee80e0282f0380ec20f02e80e03b0c38309eeeeeee⟩

def LowPriceR17B96I58S7P106 : Quote := Quote.make 17 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR17B96I58S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 257 leaves
def LowPriceR17B96I59S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 8337 500, Fr.frac 1 256, Fr.frac 122684057 134217728,
    0x200e0203bbba8000380ee8300e80380eeee830c203b0c0e03b820b0c38302eee80e00bb080ec0e082f0c20b820f03830eee83082e02c0e00bbb038302ec20b0280ee080ec302e0c20bbb80b080ee080ec30e0c20bbb0c383082ec20b080ee080ec30e0c20bbb820b080ee080ec302e02c20bbb0c39c20b080ee79eeeeeeee⟩

def LowPriceR17B96I59S0P106 : Quote := Quote.make 17 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR17B96I59S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 263 leaves
def LowPriceR17B96I59S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 45107 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xef00f2ea8002e002e020bbb00ec202c0bb80a020bb0830ec20c3ba02c20b820b080eec0e0c3b03c3a0c3830ec320cbbbc202cb2082c3820cb0ec0bba83030380ee800e8082eec20b0380ee082c20bb0c3830ec320b8320b082ee08c20b8308ec20b082e08c3bb082c820b2c8320b2e80382e0282f082c2830ec232820b086eeeee⟩

def LowPriceR17B96I59S11P106 : Quote := Quote.make 17 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR17B96I59S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 291 leaves
def LowPriceR17B96I59S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14397 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec00ef02ea802c308082ee080ec20b0383082ee080ec20b082e082c20bbbb080b02ec202c3b820b0a082c20bb0832c20ba080ec20cb830e0c3b0c832ec20b0a082c20bbbc20b20c832cba80e08f082c0e03b082c20b820b082ee820b082c308e823082eec30e0b0c82e082c20bb082c23820b0ee08c23832c320bb082c8232e82302382e08f08c282c3282309eeeee⟩

def LowPriceR17B96I59S12P106 : Quote := Quote.make 17 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR17B96I59S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 395 leaves
def LowPriceR17B96I59S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9073 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f02ea80e0383f02c0b080ee8203b082c0b082e820b0c0e80b082eeec0e02c20bb02c2820c3b0832ee0830ec302e082c20bb83082e0c20bb082c20b820b082eec0b082e082c20bb02c0b820b082ee082c20b820b082ec20b082e082c20bbbb0832c0b8320cb0a082c8232c20bbc20cba80e082f082c3082e0c20bb8230382ee0c0a0b82f0380ec208f082e820b0c382ec20b082e08c23b082c20b8230ee820b082e0c23b082c282308eec320b082e08c3b082e823082e08f082c2836eeee⟩

def LowPriceR17B96I59S14P106 : Quote := Quote.make 17 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR17B96I59S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 210 leaves
def LowPriceR17B96I59S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 120447 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800080b02ee038082ec203b0832e0c20b820b082ec0b2082cbbba8003b00e8082ec20b082e0820bc20bb082c8232e8082e020bb0c20b830ec32830e0cb082eee802f080ec3082e0c20bb082c20b820b0ee80e023b0380ec20f02e80e03b0c38309eeeeeee⟩

def LowPriceR17B96I59S7P106 : Quote := Quote.make 17 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR17B96I59S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 286 leaves
def LowPriceR17B96I60S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 86951 5000, Fr.frac 1 256, Fr.frac 244711617 268435456,
    0x200e003bbba8000380ee830082e830280eeee830c203b0c0e03b820b0c0b83082eee80e020bb080ec0e080ef02c203b8203b0c3830eee83082e02c0e0c0bbb0383082ec20b03c20ba080ec3082e02c20bbb80b080ee080ec30e0c20bbb0c0b83082ec20b03830ee03830ec302e02c20bbb820b03830ee03830ec302e02c20bbb0c0b9c20b03871ee79eeeeeeee⟩

def LowPriceR17B96I60S0P106 : Quote := Quote.make 17 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR17B96I60S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 264 leaves
def LowPriceR17B96I60S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 32749 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00b0eea800b0203b8302c203ba082c20b0c0ba082c0a0c20bbbbc202c0bb0ca0830ec20cb820b082e082c20bb0c832ec320cbba802802ec0e03b082c3082e0c20bb820b0c3830eee0380ec20b082e08c20bbb082c2820b0ec32830e0cb082ec32820b082e082c3b082ee8082e082f082c30e83082ec320b08e80e0b0c2836eeeee⟩

def LowPriceR17B96I60S10P106 : Quote := Quote.make 17 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR17B96I60S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 274 leaves
def LowPriceR17B96I60S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 22719 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xef00b2ea8002e00e020bbb00ec202c0bb80a020bb0830ec20c3ba02c20b820b080eec0a0c3b082c0ba0c383082ec30a0c3bbbc202cb0a082c38320cb082ec20bba800380ee8028082eec20b0380ee082c20bb0c3830ec320cb830e0b082ee08c20b8308ec20b082e08c3bb082c820b2c28320b2e80382e0282f082c2830ec230e820b086eeeee⟩

def LowPriceR17B96I60S11P106 : Quote := Quote.make 17 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR17B96I60S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 300 leaves
def LowPriceR17B96I60S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14387 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec002ef032ea802c308082ee080ec20b0383082ee080ec0b082e082c20bbbb080b02ec202c0bb820b0a082c20bb0832c20ba080ec320c3b830e0c3b0c3830eec20b0a082c20bbbc20b20c832cba80e08f082c0e03b082c20b820b082ee820b082c308e823082eec30e0b0c382e082c20bb082c20b820b0ee082c23832c320bb082c8232e82302382e08f08c282c3282309eeeee⟩

def LowPriceR17B96I60S12P106 : Quote := Quote.make 17 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR17B96I60S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 213 leaves
def LowPriceR17B96I60S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 31071 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea80000bc0ba038082ec203b0832e0c20b820b082ec0b2082cbbba8003b00e8082ec20b082e082c20bb082c820b2e8082e0c20bb082c28308ec32830e0c3b082eee802f080ec3082e0c20bb082c20b820b08ee802e023b0380ec20f02e80e03b0c38309eeeeeee⟩

def LowPriceR17B96I60S7P106 : Quote := Quote.make 17 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR17B96I60S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 309 leaves
def LowPriceR17B96I61S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 90833 5000, Fr.frac 1 256, Fr.frac 122009207 134217728,
    0x200e003bbba80003802ee8303082e830280eeee80c203b02c0e0c0bb8203b0c20b83082eee80e020bb0280ec0e0c0bb082c0e03b8203b0c38302eee83082e02c0e0c0bbb0383082ec30e03830ef082c203b82082f0c38302eee80b080ee080ec302e0c20bbb0c0b80b082ec20b03830ee03830ec3082e082c20bbb820b03830ee03830ec3082e082c20bbb0c20b9c20b03871ee79eeeeeeee⟩

def LowPriceR17B96I61S0P106 : Quote := Quote.make 17 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR17B96I61S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 317 leaves
def LowPriceR17B96I61S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1796 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec0302ef00b2ea80c3028082ee080ec0b0383082ee082c0b082e082c20bbbb080b02ec2082c0bb820b0a082c20bb0830ec20ba080ec30e0c3b830e0c3b0c3830eec20cb0ca0c832c20bbbc20b202c820b2cba80e08f082c0e03b082c20b820b082ee820b082c308e823082eec30e03b0c3832e082c20bb082c20b820b08ee082c20b830ec2320bb082c820b2e82302382e08f08c282c3282309eeeee⟩

def LowPriceR17B96I61S12P106 : Quote := Quote.make 17 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR17B96I61S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 416 leaves
def LowPriceR17B96I61S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 8799 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f00eec032f02ea80e0383f02c0b080ee820b082c3082e820b0c283082eeec02e082c203bb02c2820c0bb080b02eee080ec302e082c20bb83082e0c20bb082c20b820b082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbb080b0ec20b820b0a082c3b0ca082c20b820b0ec20bbc3202cba8208f082c3082e023b8230382ee020b82f0282c20b082e820b0282ec20b082e08c20bb082c20b82308ee823082e03b082c3282308eec20b0e0cb082e082c23b082e823082e08f082c2836eeee⟩

def LowPriceR17B96I61S14P106 : Quote := Quote.make 17 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR17B96I61S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 222 leaves
def LowPriceR17B96I61S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 64189 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea80000bc0ba038082ec203b0832e0c20b820b082ec0b2082cbbba8003b00e8082ec20b082e082c20bb082c820b2e80380ee0c20bb082c2820b082ec232830e0c3b082eee802f080ec3082e0c20bb0c382c20b820b082ee802e023b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR17B96I61S7P106 : Quote := Quote.make 17 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR17B96I61S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 302 leaves
def LowPriceR17B96I62S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 23029 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ef00b2ea8002e00e020bbb00ec202c20bb80a020bb0830ec30e02c0bba0c20b820b080eec0a0c0bb082c20ba0c20b83082ec20b0a082c3bbbc2082c3b0a0832c20b8320cb082ec20bba80082e8028082eec20b0380ee082c20bb0c20b8308ec20b0e0c3b830e0b0c82ee08c20b8308ec20b082e08c23bb082c2820b2c282320b0ee80382e08f082c28308ec20b0e820b086eeeee⟩

def LowPriceR17B96I62S11P106 : Quote := Quote.make 17 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR17B96I62S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 327 leaves
def LowPriceR17B96I62S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 7169 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec0302ef00b2ea80c028082ee082c0b038082ee082c3082e082c20bbbb080b082ec2082c0bb820b0c3a082c20c3bb0c80b0ec20cba0380ec30e0c3b830e0c3b0c3830eec320cb0ca0c832c20bbbc20cb2082c820b2c3ba80e08f082c20b082c20b823082ee820b082c308e83082eec30e03b0c3830ee082c20bb0c82c20b820b082ee082c20b830ec230e0bb0c82c820b2e82302382e08f08c282c3282309eeeee⟩

def LowPriceR17B96I62S12P106 : Quote := Quote.make 17 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR17B96I62S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 430 leaves
def LowPriceR17B96I62S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2163 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f0302eec080b0ef02ea80e0383f02c0b080ee820b02c3082e820b0283082eeec02e082c203bb082c2820c0bb0c280b02eee080ec302e082c20bb830e0c23b082c20b820b082eec20b082e082c20bb082c20b820b082ee082c203b820b0382ec20cb082e082c20bbbb080b02ec20cb820b0a082c20bb02ca082c20b820b082ec320cbbc32082cba8208f082c082e023b83082ee020b82f082c20b082e820b0282ec20b082e08c20bb082c20b820b08ee823082e03b082c3282308eec20b0e0cb082e082c23b0c82e823082e08f082c2836eeee⟩

def LowPriceR17B96I62S14P106 : Quote := Quote.make 17 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR17B96I62S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 464 leaves
def LowPriceR17B96I63S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 7981 400, Fr.frac 1 512, Fr.frac 127571749 134217728,
    0x202003bbba8003c038082ee03c30380ee0c0e03bbba80c203b02c3082e0c20bb8203b0c203b820b0380eeee80e020bb02802ec30e0c20bb082c30e0c3b80e0c3b0c20b80b082eee83082e02c0e0c0bbb0c0e83082ec302e03c203bb082c0e0c3b830e0c3b0c380b082eee820b0380ee080ec302e02c20bbb0c20b820b080eec302e0c283082ef082c0e0c3b830e0c3b0c380b082eee820b0c38302ee03830ec3082e082c203bbb02c20b820b080eec0e03b083c20c3ba0c383082ec20b082e082c0e0c3bbb8203b0c383082ee0c38302ec0b082e082c203bbb09c279c1e71c79e79eeeeeeeee⟩

def LowPriceR17B96I63S0P106 : Quote := Quote.make 17 (Fr.frac 21 11) (Fr.nat 2) LowPriceR17B96I63S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 283 leaves
def LowPriceR17B96I63S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 68509 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00b02eea8030203b8082f0c203b82082f0c0b80f082eeec0e082c20bb03ca0380b02ec20cb820b082e082c20bb082c3820b0eec20b2082cbba8080ec203b082c3082e0c20bb820b0c20b8308eee0380ec20b0382e082c20bbb0820bc20b820b08e08c3bc20b0e0cb8320b082e082c23bc2320cba80e08f082c308e83082ec320b082e80e0b0c2836eeeee⟩

def LowPriceR17B96I63S10P106 : Quote := Quote.make 17 (Fr.frac 21 11) (Fr.nat 2) LowPriceR17B96I63S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 310 leaves
def LowPriceR17B96I63S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 5793 1250, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ef00b2ea800a00e020bbb00ec0e02c20bb83082e0c20b80b082ef08302ec30e02c0bb80f082e0c20b83082ef082c20b82082f082eeec32082c3b0a0832c20b820b0e082c3b082ec20bba80082e802808eec20b0380ee082c20bb0c20b83082ec20b08e082c3b830e03b0c382ee08c20b8308ec20b082e08c23bb08c820bc20b820b20cbc20ba80382e08f082c28308ec20b0e823086eeeee⟩

def LowPriceR17B96I63S11P106 : Quote := Quote.make 17 (Fr.frac 21 11) (Fr.nat 2) LowPriceR17B96I63S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 340 leaves
def LowPriceR17B96I63S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 28597 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec08302ef00b2ea80c0c203ba082c0b038082ee082c3082e02c20bbbb080b082ec30e082c20bb82082f0c380f02ee0380ec30e0c20bb80e0c3b082c20b820b082eef0c380b0ec20cb8202f082e082c3830ef0c832eec20cb2082c820b2c3ba80e0f082c20b082c20b83082ee820b082c308e83082eec0e03b0c3830ee082c20bb0c832c20b820b082ee082c20b830ec230e0cbb08c820bc3a8302382e08f08c282c3282309eeeee⟩

def LowPriceR17B96I63S12P106 : Quote := Quote.make 17 (Fr.frac 21 11) (Fr.nat 2) LowPriceR17B96I63S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 232 leaves
def LowPriceR17B96I63S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 137451 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea80000bc0ba08082ec203b0832e0c20b820b082ec20b2082cbbba8003b00e00bb80380ee0c0e03bbc20b0832e082c320cbb082c820b2e0820bc320b820b082e08c23bc20b20cbba80f0280ec30382e0c20bb0c3832c20b820b082ee8082e023b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR17B96I63S7P106 : Quote := Quote.make 17 (Fr.frac 21 11) (Fr.nat 2) LowPriceR17B96I63S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 484 leaves
def LowPriceR17B96I64S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 52497 2500, Fr.frac 1 512, Fr.frac 31838721 33554432,
    0x20200bbba003c3038082ee03c30380ee0c0e0c3bbba08200bbc203b082c3082e0c203bb8203b02c0e03b820b03830eeee0c203b83082e02c0e0c0bbbc302e0c20bb080ec30e0c0bb80e0c3b0c20b820b080eeee080bc0e0c3b820b03830ee080ec3082e02c20bbbc3082e082c203bb080ec30e0c3b830e0c3b0c0b820b082eee03820bc30e0c0bb8203b0c383082ee03830ec0b082e082c203bbbc0b082e082c0e0c3bb080ec30e0c3b830e0c3b0c0b80b082eee0c3820bc30e03c20bb8203b0c383082ee0c383082ec20b082e082c0e03bbbc0b082e080ec0e0c3bb080ec0e0c3b830e0c3b0c380b082eee7bbbbbbba⟩

def LowPriceR17B96I64S0P106 : Quote := Quote.make 17 (Fr.nat 2) (Fr.frac 65 31) LowPriceR17B96I64S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 244 leaves
def LowPriceR17B96I64S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 71251 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea0000bc20ba0802ec203b0832e0c20b820b082ec20b2082cbbba00fc03b00e00bb80380ee0c0e03bbc20b0830ee0380ec30e0c3bb082c820b2e03820bc320cb820b082e082c20bbc20b208cbba020b8082e023bc30380ee02c20bb0c3830ec20b8320b082ee08c20b80e0bc20b082e083c20dbbbbbba⟩

def LowPriceR17B96I64S7P106 : Quote := Quote.make 17 (Fr.nat 2) (Fr.frac 65 31) LowPriceR17B96I64S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
