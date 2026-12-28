module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 257 leaves
def LowPriceR16B96I58S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 73527 5000, Fr.frac 1 256, Fr.frac 247240389 268435456,
    0xe00e0203bbba8000380ee8300e83082eee80f02c203b0c0e03b820b03830eee80e020bb080ec0e082f0c20b820f03830eee83082e02c0e0c0bbb038302ec20b080ee080ec30e0c20bbb80b080ee080ec30e0c20bbb0c383082ec20b080ee080ec30e0c20bbb820b080ee080ec302e02c20bbb0c39c20b080ee79eeeeeeee⟩

def LowPriceR16B96I58S0P106 : Quote := Quote.make 16 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR16B96I58S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 238 leaves
def LowPriceR16B96I58S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 59153 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea8000bb0c200bb80b02c20c3ba080ec20b0c0ba082c30e0c3bbbc202c0bb02e0830ec20b820b0e083c3b0832ec20cbba800e8082ec0e023b082c30e0c3b820b0c382ee0380ec20b082e08c23bb0c832c2820b08ec2820b0e08cb08ee8082e0282f082c30e8308ec20b0e80e0b0c836eeeee⟩

def LowPriceR16B96I58S10P106 : Quote := Quote.make 16 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR16B96I58S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 250 leaves
def LowPriceR16B96I58S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 41837 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc00ef00f2ea8002e002e0203bbb080ec202c0bb80a0c20bb0830ec20cba082c20b820b0380eec20c3b0c3a0c3830ec20bbbc20cb2082c820b0ec3ba83030380ee8300e8082eec20b0380ee082c20bb0c3832c20b820b082ee08c20b830ec20b08e0cbb08c832c820b2e830382e0282f082c2830ec232820b09eeeee⟩

def LowPriceR16B96I58S11P106 : Quote := Quote.make 16 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR16B96I58S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 287 leaves
def LowPriceR16B96I58S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 13519 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec00ef02ea800ec0b0283082ee03802ec20b0c0b80b082ee03802ec20b082e082c20bbbb080b02ec202c3b820b0a082c20bb082c0ba082c20b830e0cb082ec20b0a082c3bbc0b2082cba8082e0382f0280ec3082e03b082c20b820b082ee80e0b082c308e823082eec20b082e082c20bb082c38232e08c382c20bb082c832e8230382e08f0c82c3282309eeeee⟩

def LowPriceR16B96I58S12P106 : Quote := Quote.make 16 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR16B96I58S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 386 leaves
def LowPriceR16B96I58S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 8713 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f0ea802e0383f02c0b0802ee8203b082c0b080ee8203b082c30e820b082eeec0e082c20bb02c2820c3b082ee038302ec302e082c20bb820b082e083c20bb082c20b820b082eec0b02e082c20bb0c3820b0ee082c20b820b082ec20b082e082c3bbb082c0b820b0a0c82c20bbc20ba80e082f0382c20b082e08c20bb820b0c2382ee0c0a0b82f0c2380ec20f082e820b0c382ec20b082e08c3b08c3832e820b082e0c3b082c2830eec20b0e08cb082e82308e08f08c2836eeee⟩

def LowPriceR16B96I58S14P106 : Quote := Quote.make 16 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR16B96I58S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 203 leaves
def LowPriceR16B96I58S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 107769 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c3080b02ee038080eec20c3b0832e0c20b820b082ec320cbbba80203b00e8082ec20b082e083c20bb0c832e8082e0c20bb0c3830ec328320b082eee802f080ec3082e0c20bb082c3820b0ee802e0c23b0380ec20f0e80e03b0c38309eeeeeee⟩

def LowPriceR16B96I58S7P106 : Quote := Quote.make 16 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR16B96I58S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 281 leaves
def LowPriceR16B96I59S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 76551 5000, Fr.frac 1 256, Fr.frac 246649301 268435456,
    0xe00e0203bbba8000380ee83002e830380eeee80f02c203b0c0e03b820b0c383082eee80e020bb080ec0e080ef02c203b8202f0c3830eee83082e02c0e0c0bbb0383082ec20b02830ee080ec302e02c20bbb80b080ee080ec30e0c20bbb0c383082ec20b03830ee080ec302e02c20bbb820b0830ee03830ec302e02c20bbb0c0b9c20b080ee79eeeeeeee⟩

def LowPriceR16B96I59S0P106 : Quote := Quote.make 16 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR16B96I59S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 250 leaves
def LowPriceR16B96I59S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1201 200, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f2ea8003b0c200bb80b02c20c3ba080ec20b0c20ba082c30e0c3bbbc202c0bb082e0830ec20b820b02e083c20bb0c832ec20cbba800e8082ec0e03b082c30e0c3b820b0c382ee0380ec20b082e08c20bbb0c832c328320b082ec32820b0e08cb08ee8082e0282f082c30e8308ec320b0e80e0b0c2836eeeee⟩

def LowPriceR16B96I59S10P106 : Quote := Quote.make 16 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR16B96I59S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 258 leaves
def LowPriceR16B96I59S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8431 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc00ef00f2ea8002e002e0203bbb080ec202c0bb80a0c20bb0830ec20c3ba082c20b820b0380eec0e0c3b03c3a0c3830ec320cbbbc202cb2082c3820b0ec3ba83030380ee800e8082eec20b0380ee082c20bb0c3830ec20b820b082ee08c20b830ec20b08e0c3bb082c832c820b2e80382e0282f082c2830ec232820b09eeeee⟩

def LowPriceR16B96I59S11P106 : Quote := Quote.make 16 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR16B96I59S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 294 leaves
def LowPriceR16B96I59S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2703 1000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec030ef02ea800ec0b0283082ee0802ec20b00b80b082ee0380ec20b082e082c20bbbb080b02ec202c3b820b0a082c20bb082c20ba0830ec20cb830e0c3b0c82ec20b0a082c23bbc20b20832cba8082e038f0280ec08e03b082c20b820b082ee80e0b082c308e823082eec320b082e082c20bb082c38232e08c2382c320bb082c832e8230382e08f0c82c3282309eeeee⟩

def LowPriceR16B96I59S12P106 : Quote := Quote.make 16 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR16B96I59S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 400 leaves
def LowPriceR16B96I59S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 8587 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f02ea802e0383f02c0b0802ee8203b082c0b080ee820b082c0e820b082eeec02e082c203bb02c2820c3b0832ee038302ec0b02e082c20bb820b082e083c20bb082c20b820b082eec20b082e082c20bb02c3820b082ee082c20b820b082ec20b082e082c20bbbb0832c0b820cb0a0c832c20bbc20cba80e082f082c20b082e0c20bb82302382ee0c0a0b82f0c380ec20f082e820b0c382ec20b082e08c23b082c3832e820b082e0c3b082c2830eec20b08e08c3b082e823082e08f08c2836eeee⟩

def LowPriceR16B96I59S14P106 : Quote := Quote.make 16 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR16B96I59S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 212 leaves
def LowPriceR16B96I59S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 111123 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c3080b02ee038080eec203b0832e0c20b820b082ec32082cbbba80203b00e8082ec20b082e0820bc20bb082c832e8082e0c20bb0c3830ec32830e0cb082eee802f0280ec3082e0c20bb082c23820b0ee802e023b0380ec20f02e80e03b0c38309eeeeeee⟩

def LowPriceR16B96I59S7P106 : Quote := Quote.make 16 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR16B96I59S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 303 leaves
def LowPriceR16B96I60S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 79841 5000, Fr.frac 1 256, Fr.frac 246025971 268435456,
    0x200e0203bbba800303802ee8303082e830380eeee80f02c203b02c0e03b8203b0c0b83082eee80e020bb0380ec0e080ef02c203b8203b0c38302eee83082e02c0e0c0bbb0383082ec20b03c203ba0380ec3082e082c20bbb80b080ee080ec302e0c20bbb0c0b80b082ec20b03830ee03830ec3082e02c20bbb820b03830ee03830ec302e082c20bbb0c0b9c20b03871ee79eeeeeeee⟩

def LowPriceR16B96I60S0P106 : Quote := Quote.make 16 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR16B96I60S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 269 leaves
def LowPriceR16B96I60S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 60957 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f0eea8003b0c200bb80b02c203ba080ec20b0c20ba082c302e0c20bbbbc2082c0bb082e0830ec20b820b082e0820bc20bb0c832ec320cbba8028082ec0e03b082c3082e0c23b820b0c3830eee0380ec20b082e08c20bbb082c3830ec328320b082ec32820b08e08c3b082ee8082e082f082c30e83082ec320b0e80e0b0c2836eeeee⟩

def LowPriceR16B96I60S10P106 : Quote := Quote.make 16 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR16B96I60S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 271 leaves
def LowPriceR16B96I60S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 21231 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc00ef002f2ea8002e002e0203bbb080ec202c20bb80a0c20bb0830ec20c3ba082c20b820b0380eec30e0c3b083c3a0c3830ec320cbbbc202cb0e082c38320cb0ec0bba83030380ee800e8082eec20b0380ee082c20bb0c3830ec320b8320b082ee08c20b830ec20b08e0c3bb082c8232c8320b2e80382e0282f082c2830ec232820b086eeeee⟩

def LowPriceR16B96I60S11P106 : Quote := Quote.make 16 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR16B96I60S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 306 leaves
def LowPriceR16B96I60S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 5401 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec0302ef032ea800ec0b0283082ee080ec20b00b80b082ee0380ec20b082e082c20bbbb080b02ec202c3b820b0a082c20bb0832c20ba03830ec320c3b830e0c3b0c3832ec20b0a082c20bbbc20b20c832cba802e08f0280ec0e03b082c20b820b082ee820b082c308e823082eec30e0b082e082c20bb082c23820b0ee08c2382c320bb082c8232e8230382e08f08c282c3282309eeeee⟩

def LowPriceR16B96I60S12P106 : Quote := Quote.make 16 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR16B96I60S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 411 leaves
def LowPriceR16B96I60S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4227 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f030eec032f02ea80e0383f02c0b0802ee8203b082c0b082e820b02c0e820b082eeec302e082c203bb02c2820c0bb0830eee038302ec0b082e082c20bb80b082e083c20bb082c20b820b082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbb0832c0b83202cb0a082c8232c20bbc20cba80e082f082c23082e0c20bb8230382ee0c20b82f0380ec20f082e820b0382ec20b082e08c23b082c23830ee820b082e03b082c28230eec320b082e08c3b082e823082e08f082c2836eeee⟩

def LowPriceR16B96I60S14P106 : Quote := Quote.make 16 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR16B96I60S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 224 leaves
def LowPriceR16B96I60S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 22939 2000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c3080b02ee038080eec203b0832e02c20b820b082ec32082cbbba8003b00e80380eec20b082e0820bc20bb082c8232e80380ee0c20bb082c20b830ec32830e0c3b082eee802f0280ec3082e0c20bb082c20b820b0ee8082e023b0380ec20f02e80e03b0c38309eeeeeee⟩

def LowPriceR16B96I60S7P106 : Quote := Quote.make 16 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR16B96I60S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 335 leaves
def LowPriceR16B96I61S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 41717 2500, Fr.frac 1 256, Fr.frac 245367689 268435456,
    0x200e0203bbba8003038082ee8303082e830380eeee8302c203b02c0e0c20bb8203b0c20b83082eee80e020bb03802ec30e0280ef082c0e0c3b80e0c3b0c383082eee83082e02c0e0c0bbb0c0b83082ec20b082c203ba03830ec0b0c3a082c203bbb820b080ee080ec302e02c20bbb0c20b80b082ec203b0c38302ee03830ec3082e082c203bbb820b03830ee03830ec3082e082c203bbb0c20b9c207b0c3871ee79eeeeeeee⟩

def LowPriceR16B96I61S0P106 : Quote := Quote.make 16 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR16B96I61S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 311 leaves
def LowPriceR16B96I61S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 26961 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec0302ef00f2ea802c30283082ee080ec20b00b83082ee0380ec20b082e082c20bbbb080b082ec2082c0bb820b0c3a082c20bb0830ec20ba03830ec30e0c3b830e0c3b0c3830eec20b0a082c20bbbc20b20c832cba80e08f082c0e03b082c20b820b082ee820b082c308e823082eec30e0b0c82e082c20bb082c20b820b0ee08c2382c320bb082c8232e8230382e08f08c282c3282309eeeee⟩

def LowPriceR16B96I61S12P106 : Quote := Quote.make 16 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR16B96I61S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 418 leaves
def LowPriceR16B96I61S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1663 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f030eec032f02ea80e0383f02c0b0802ee8203b082c0b082e820b0c0e83082eeec302e082c203bb082c28202c0bb080b02eee038302ec0b082e082c20bb83082e0c20bb082c20b820b082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbb080b0ec20b80b2082c3b0ca082c3820b0ec20bbc20cba80e082f082c3082e0c20bb8230382ee020b82f0382c20f082e820b0382ec20b082e08c23b082c20b8230ee823082e03b082c282308eec320b082e08c3b082e823082e08f082c2836eeee⟩

def LowPriceR16B96I61S14P106 : Quote := Quote.make 16 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR16B96I61S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 234 leaves
def LowPriceR16B96I61S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 29627 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c3080b082ee038080eec200bb0832e02c20b820b082ec0b2082cbbba8003b00e80380eec20b082e0820bc20bb082c820b2e830380ee0c0e0bb082c20b820b08ec32830e0c3b082eee802f0280ec3082e0c20bb0c82c20b820b08ee8082e023b0380ec20f02e80e0b0c38309eeeeeee⟩

def LowPriceR16B96I61S7P106 : Quote := Quote.make 16 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR16B96I61S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 283 leaves
def LowPriceR16B96I62S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 31411 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f02eea8003b0200bb80b02c203ba082c20b0c20ba082c30a0c20bbbbc2082c20bb082e0c380b02ec20cb820b082e082c20bb0c832ec320cbba8028082ec0e03b082c3082e0c20bb820b0c23830eee0380ec20b0382e082c20bbb082c2820b0ec328230e0cb082ec32820b082e082c3b082ee8082e082f082c30e83082ec320b08e80e0b0c2836eeeee⟩

def LowPriceR16B96I62S10P106 : Quote := Quote.make 16 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR16B96I62S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 308 leaves
def LowPriceR16B96I62S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8607 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc002ef002f2ea8002e002e020bbb080ec0e02c20bb80a0c20bb038302ec30e02c3ba02c20b820b0380eec30a0c20bb082c20ba02c20b820b082ec20b0a082c3bbbc2082c3b02e0832c0b8320cb082ec20bba800380ee800e8082eec20b0380ee082c20bb08c20b830ec30e0cb830e0b082ee08c20b8308ec20b082e08c3bb082c820b2c28320b2e80382e08f082c2830ec230e823086eeeee⟩

def LowPriceR16B96I62S11P106 : Quote := Quote.make 16 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR16B96I62S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 330 leaves
def LowPriceR16B96I62S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 13449 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec08302ef00f2ea802c30283082ee080ec20b00b83082ee080ec20b082e082c20bbbb080b082ec32082c0bb820b0c3a082c20c3bb0c830ec20ba03830ec30e0c3b830e0c3b0c3830eec320cb0ca0c832c20bbbc20cb202c820b2cba80e08f082c0e03b082c20b820b082ee820b082c308e823082eec30e03b0c3832e082c20bb082c20b820b08ee08c23832c320bb082c820b2e8230382e08f08c282c3282309eeeee⟩

def LowPriceR16B96I62S12P106 : Quote := Quote.make 16 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR16B96I62S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 441 leaves
def LowPriceR16B96I62S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1021 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3bb002f0302eec080b0ef02ea80e0383f02c0b0802ee8203b082c0b082e820b0c283082eeec302e082c203bb082c3280e02c20bb0c2820b082eee038302ec0b082e082c20bb83082e0c20bb082c20b820b082eec20b082e082c20bb082c20b820b082ee082c20c3b820b082ec20b082e082c20bbbb080b0ec20b820b0a082c20bb0ca082c20b820b0ec20bbc32082cba80e08f082c3082e023b823082ee020b82f082c20b082e820b0282ec20b082e08c23b082c20b82308ee823082e03b082c282308eec230e0cb082e082c23b082e823082e08f082c2836eeee⟩

def LowPriceR16B96I62S14P106 : Quote := Quote.make 16 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR16B96I62S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 393 leaves
def LowPriceR16B96I63S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 183529 10000, Fr.frac 1 256, Fr.frac 121966911 134217728,
    0x800200e0203bbba800300b8082ee83030380ee8300e8082eeee802c203b082c3082e0c20bb80e03b0c203b820b0380eeee80e020bb02802ec302e0c20bb080ec30e0c3b80e0c3b0c20b820b080eeee83082e082c0e0c0bbb0c0e80b082ec3082e083c203bb080ec30e0c3b830e0c3b0c0b80b082eee820b03830ee080ec3082e02c20bbb02c20b820b080eec3082e0c283082ef080ec0e0c3b830e0c3b0c380b082eee8203b0c38302ee038302ec0b082e082c203bbb09c279c1e709c1e7a79eeeeeeee⟩

def LowPriceR16B96I63S0P106 : Quote := Quote.make 16 (Fr.frac 21 11) (Fr.nat 2) LowPriceR16B96I63S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 297 leaves
def LowPriceR16B96I63S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 31889 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f02eea800b0200bb8302c203ba082c20b0c20ba082c30a0c20bbbbc0e082c20bb0832e0c380b02ec20cb820b082e082c20bb082c820b2ec0b2082cbba8028082ec0e03b082c3082e0c20bb820b0c20b830eee0380ec20b0382e082c20bbb082c2820b082ec232820b0e0c3b082ec328320b082e082c3b082ee8082e08f082c30e83082ec320b082e80e0b0c2836eeeee⟩

def LowPriceR16B96I63S10P106 : Quote := Quote.make 16 (Fr.frac 21 11) (Fr.nat 2) LowPriceR16B96I63S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 319 leaves
def LowPriceR16B96I63S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 433 100, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc002ef002f2ea8002e002e020bbb080ec0e02c20bb80a020bb038302ec30e082c0bba02c20b820b0380eec30a0c20bb082c20ba02c20b820b082ec20b0a082c3bbbc32082c3b02e0832c20b8320cb082ec20bba80080ee8028082eec20b0380ee082c20bb082c20b8308ec20b0e0c3b830e0b0c82ee08c20b8308ec20b082e08c3bb082c2820b2c282320b0ee80382e08f082c2830ec20b0e823086eeeee⟩

def LowPriceR16B96I63S11P106 : Quote := Quote.make 16 (Fr.frac 21 11) (Fr.nat 2) LowPriceR16B96I63S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 248 leaves
def LowPriceR16B96I63S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 63483 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800080b082ee038080eec200bb0832e0c20b820b082ec20b2082cbbba8003b00e80280eec20b0832e0380ec320cbb082c820b2e830380ee0c0e03bb082c2820b082ec232820b082e08c3b082eee802f02802ec30382e0c20bb0c3832c20b820b082ee8082e023b0c280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR16B96I63S7P106 : Quote := Quote.make 16 (Fr.frac 21 11) (Fr.nat 2) LowPriceR16B96I63S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 515 leaves
def LowPriceR16B96I64S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 96571 5000, Fr.frac 1 512, Fr.frac 15967575 16777216,
    0x202003bbba003c300b8080eee083c30380ee03c0e0c3bbba080e020bbc203b082c3082e0c203bb80e03b02c0e03b820b03830eeee0c203b83080ee082c0e0c20bbbc302e0c203bb080ec30e0c20bb830e0c3b02c20b820b080eeee080bc30e0c3b820b03830ee080ec3082e02c20bbbc3082e082c20c3bb080ec30e0c3b830e0c0bb0c20b820b080eeee03820bc30e0c20bb8203b0c383082ee038302ec0b082e082c203bbbc0b082e082c0e0c3bb080ec30e0c3b830e0c0bb0c0b820b082eee0c3820bc30e03c20bb80e03b0c0b83082ee0c383082ec20b082e082c0e0c3bbbc0b082e080ec0e0c3bb080ec30e0c3b830e0c0bb0c0b820b082eee7bbbbbbba⟩

def LowPriceR16B96I64S0P106 : Quote := Quote.make 16 (Fr.nat 2) (Fr.frac 65 31) LowPriceR16B96I64S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 251 leaves
def LowPriceR16B96I64S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 65837 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea0000bc0ba038080eec200bb0832e0c20b820b082ec20b2082cbbba00bc03b0c0e020bb830380ee0c0e03bbc203b0c830ee0380ec30e0cbb082c820b2e03820bc320b820b082e082c23bc20b20cbba020b8082e023bc20b0380ee082c20bb0c3830ec20b820b082ee083c20b80e0bc20b082e083c20dbbbbbba⟩

def LowPriceR16B96I64S7P106 : Quote := Quote.make 16 (Fr.nat 2) (Fr.frac 65 31) LowPriceR16B96I64S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
