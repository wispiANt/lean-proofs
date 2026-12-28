module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 239 leaves
def LowPriceR17B96I50S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 28171 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f2a8002ec30802ee038082ec20b0830ee0383082ec0b082e082c20bbbb02c0b820cb0a082c3820b082ec20bbc20cba80380ee023823f020b8082ec3082e0380ef082c20b820f082ee8082e03b082c320b820b082eec20b08e082c3b082e0c820bc23b082e820f0c382e0382f0c82c282309eeeee⟩

def LowPriceR17B96I50S12P106 : Quote := Quote.make 17 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR17B96I50S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 293 leaves
def LowPriceR17B96I50S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 993 1000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb02c2a80e00b823f02c302e8200bb082c0f082e80e00bb082c20b820b080eeeec20c3b0832e082c20b830e0c3830ef0c3820f0eec20b02e0832c20bbb0820cbca8082e02380ef0c20b83082ec20b0380ee082c20bb80e082f082c20b8308eee082c23082e0b80a3f0c3830ec320cb830e0b082ec32082f082e820b082e08c23b082c3832ec320b2820f08e08f0c9eeee⟩

def LowPriceR17B96I50S14P106 : Quote := Quote.make 17 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR17B96I50S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 249 leaves
def LowPriceR17B96I51S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 5661 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f2a8002ec30802ee038082ec20b08302ee0383082ec20b082e082c20bbbb02c0b8202c3b0ca082c0b820b082ec20cbbc20cba80380ee023823f020b8082ec3082e0380ef082c20b820f082ee8082e03b082c30e0b820b082eec20b082e082c3b082e0c820bc20bb082e820f0c382e0382f0c82c282309eeeee⟩

def LowPriceR17B96I51S12P106 : Quote := Quote.make 17 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR17B96I51S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 307 leaves
def LowPriceR17B96I51S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1973 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00ec2a80e03823f02c0b02e8200bb082c0f082e80e00bb082c20b820b080eeeec20c0bb0832e082c20b830e0c3830ef0c3820f082eec20b082e0c830ec20bbb08320cbc3a8082e0382f0c20b83082ec20b0380ee082c20bb80e082f082c20b8308eee08c3082e0b80a3f0c3830ec30e0c3b830e0b0c82ec30e082f082e820b082e08c23b082c3832ec320cb0e820f08e08f08c836eeee⟩

def LowPriceR17B96I51S14P106 : Quote := Quote.make 17 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR17B96I51S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 213 leaves
def LowPriceR17B96I52S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 42437 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e002e0c203bbb02c20b820c0bb0820bc0ba082c20b820b082ec20b082e082c20bbbc0b20c832cba80f00f00b80ee830c20b8082eec20b082e082c20bb082c20b820b08ee08c20b820bc230e0cbb082c820b2e830382e0382f08c23832c32820f09eeeee⟩

def LowPriceR17B96I52S11P106 : Quote := Quote.make 17 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR17B96I52S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 255 leaves
def LowPriceR17B96I52S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3553 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f0ea800ec30802ee038082ec20b08302ee0383082ec20b082e082c20bbbb02c0b8202c3b0ca082c20b820b082ec320cbbc202cba8080ee023823f020b8082ec3082e0380ef082c20b820f082ee8082e03b082c30e0b820b082eec20b082e082c23b0c82e0c3820bc20bb0c82e820f0c382e0382f0c82c282309eeeee⟩

def LowPriceR17B96I52S12P106 : Quote := Quote.make 17 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR17B96I52S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 318 leaves
def LowPriceR17B96I52S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9793 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002ec32a80e03823f02c0b02e8200bb082c0f082e80e00bb082c20b820b080eeeec20c0bb080b0ee080ec20c3b8302e0c3830ef02c0b8202f082eec20b082e0c3820b0ec20bbb0832082cbc3a8082e0382f020b808ec20b0380ee082c20bb80e082f08c20b830eee08c308e0b823f0c3830ec30e0c3b830e0b0c82ec230e082f082e820b082e08c23b082c3832ec2320cb0e820f08e08f08c836eeee⟩

def LowPriceR17B96I52S14P106 : Quote := Quote.make 17 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR17B96I52S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 200 leaves
def LowPriceR17B96I53S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 29479 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xf02ea8000bb0c03b80b03c20ba080ec20b082e082c203bbbc20cb0e082c0b832082f082ec20bba800e8082ec0e03b082c0e0b820b082ee03820bc20b082e0c3bb082c23820b0ec282320cb0ee8082e0382f08c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR17B96I53S10P106 : Quote := Quote.make 17 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR17B96I53S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 222 leaves
def LowPriceR17B96I53S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 21427 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e002e0c203bbb02c20c3b80e0c20bb0820bc20ba082c20b820b082ec20b082e082c20bbbc0b20c820f2cba80f00f0380ee830c20b8082eec20b082e082c20bb082c20b820b082ee08c20b820bc230e0cbb0c82c820b2e830382e0382f08c23830ec32820f09eeeee⟩

def LowPriceR17B96I53S11P106 : Quote := Quote.make 17 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR17B96I53S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 262 leaves
def LowPriceR17B96I53S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1783 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec02f02ea800ec308302ee038082ec20b08302ee0383082ec20b082e082c20bbbb02c0b830e082c0bb03ca082c20b820b082ec320cbbc2082cba8080ee03823f020b8082ec3082e0282f082c20b820b082ee808e03b082c30a0b820b082eec20b082e082c23b0c832e0c3820bc20bb0c82e820f0c382e0382f0c82c282309eeeee⟩

def LowPriceR17B96I53S12P106 : Quote := Quote.make 17 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR17B96I53S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 338 leaves
def LowPriceR17B96I53S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9713 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb0302ec0f2a80e03823f02c0b080ee8200bb082c0f082e80e03b082c20b820b080eeeec202c0bb080b02ee080ec20c3b80b02e0c283082ef082c20b820b082eec20cb082e02c3820b0ec20cbbb0c80b2082cbc0ba8082e0382f0380ec20b0380ee082c20bb80e082f08c20b80eee08c308e0b823f0c20b830ec20b0a0c3b830e0b0c382ec20b0e082f0c82e820b082e08c23b082c23832ec20b20cb0e823082e08f08c836eeee⟩

def LowPriceR17B96I53S14P106 : Quote := Quote.make 17 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR17B96I53S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 171 leaves
def LowPriceR17B96I53S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 10153 1000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea800c0830ee038080eec203b082e0c0b80b082ec320cbbba8003b020b8082ec20b082e0c282f0c832e8082e023b082c20b820b0eee802f082c0e082f082c38230ee80e082f082c20cb80e08f0c3831eeeeeee⟩

def LowPriceR17B96I53S7P106 : Quote := Quote.make 17 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR17B96I53S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 186 leaves
def LowPriceR17B96I54S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 27541 2000, Fr.frac 1 256, Fr.frac 248190071 268435456,
    0x200e0203bbba8000380ee80380eee802f0c0f00b83080eee820802ef082c30c3a02c0e03bb802e03c203bb080ec302e02c203bb8302e082c0e0c0bbb0830ec302e02c203bb83082e080ec0e0c0bbb03871ec302e1c27b9eeeeeeee⟩

def LowPriceR17B96I54S0P106 : Quote := Quote.make 17 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR17B96I54S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 206 leaves
def LowPriceR17B96I54S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 59861 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xf02ea8000bb0c03b80b03c20ba080ec20b082e082c0e03bbbc20cb0e082c0b830e082f082ec20bba800e8082ec0e03b082c0e0b820b082ee03820bc20b082e0c23bb082c20b820b0ec2820b20cb0ee8082e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR17B96I54S10P106 : Quote := Quote.make 17 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR17B96I54S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 222 leaves
def LowPriceR17B96I54S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 21629 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e002e0c203bbb02c20c3b80e0c20bb0820bc20ba082c20b820b082ec20b082e082c20bbbc20b20c820f2cba80f030380ee83020b8082eec20b082e082c20bb082c20b820b082ee08c20b820bc230e0cbb0c82c820b2e830382e0382f082c23830ec32820f09eeeee⟩

def LowPriceR17B96I54S11P106 : Quote := Quote.make 17 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR17B96I54S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 272 leaves
def LowPriceR17B96I54S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3577 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec02f02ea800ec3083082ee0802ec20b0383082ee03802ec20b082e082c20bbbb0830ec20b830e082c20bb03c3a082c20b820b082ec0b2082cbbc32082cba8082e0383f020b8082ec3082e0282f082c20b820b082ee80e03b082c30a0b820b082eec20b082e082c20bb0c832e08c3820bc20bb0c832e820f0c2382e0382f0c82c282309eeeee⟩

def LowPriceR17B96I54S12P106 : Quote := Quote.make 17 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR17B96I54S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 346 leaves
def LowPriceR17B96I54S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4813 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00f02ec02f2a80e03823f02c0b080ee8203b082c0f082e8203b082c20b820b080eeeec202c0bb0820b02ee0830ec20c3b80b082e0c283082ef082c20b820b082eec20c3b082e082c0b820b082ec320cbbb02c820b2082cbc0ba8082e082f0380ec20b0382e082c20bb8208f08c20b80eee08c08e0b823f0c20b830ec20b0a08c3b830e0b0c382ec20b08e082f0c82e820b082e08c23b082c23832ec20b20cb0e823082e08f08c836eeee⟩

def LowPriceR17B96I54S14P106 : Quote := Quote.make 17 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR17B96I54S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 178 leaves
def LowPriceR17B96I54S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 20857 2000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea800c0830ee038080eec203b082e0c0b80b082ec320cbbba8003b020b8082ec20b082e0c2830ef0c832e8082e020bb082c20b820b0eee802f082c0e082f082c3820b0ee80e082f082c320cb80e03b0c38309eeeeeee⟩

def LowPriceR17B96I54S7P106 : Quote := Quote.make 17 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR17B96I54S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 205 leaves
def LowPriceR17B96I55S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 142541 10000, Fr.frac 1 256, Fr.frac 247679739 268435456,
    0x200e0203bbba8000380ee8020b8082eee80f0c0f0c20b83080eee820802ef080ec30c3a02c0a0c3bb802e03c203bb080ec3082e082c0e0c3bb83082e082c0e0c0bbb03830ec3082e082c20c3bb80b082e080ec30e0c0bbb03871ec302e09c27b9eeeeeeee⟩

def LowPriceR17B96I55S0P106 : Quote := Quote.make 17 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR17B96I55S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 220 leaves
def LowPriceR17B96I55S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 30387 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xf032ea8003b003b80b03c203ba080ec20b082e082c0e0c3bbbc202c3b02e0832c20b830e0c832f082ec20bba800e8082ec0e03b082c30e03b820b082ee03820bc20b082e08c23bb0c82c20b820b08ec2820b0e0cb0ee8082e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR17B96I55S10P106 : Quote := Quote.make 17 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR17B96I55S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 227 leaves
def LowPriceR17B96I55S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 10913 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e002e0203bbb00ec20c3b80e0c20bb0820bc20ba082c20b820b082ec20b082e0832c20bbbc20b202c8208f2cba83030380ee83020b8082eec20b082e082c20bb0c82c20b820b082ee08c20b820bc20b0e0cbb0c832c820b2e830382e0382f082c23830ec32820f09eeeee⟩

def LowPriceR17B96I55S11P106 : Quote := Quote.make 17 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR17B96I55S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 278 leaves
def LowPriceR17B96I55S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 5737 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea800ec3083082ee0802ec20b0383082ee03802ec20b082e082c20bbbb0830ec20b80b02e082c20bb080bc3a082c20b820b082ec20b2082cbbc32082cba8082e0383f00b808ec3082e0282f082c20b820b082ee80e03b082c30a0b820b082eec20b082e082c20bb082c832e08c3820bc20bb08c832e820f0c2382e082f0c82c282309eeeee⟩

def LowPriceR17B96I55S12P106 : Quote := Quote.make 17 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR17B96I55S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 361 leaves
def LowPriceR17B96I55S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 953 1000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00f02ec02f2a80e0383f02c0b080ee8203b082c0f082e8203b082c20b820b082eeec202c20bb0820b082ee0830ec202c0bb80b082e0c283082ef082c20b820b082eec3202c3b0832e082c20b820b082ec320c3bbb02c820b2082c3bc20ba808e082f0380ec20b082e082c20bb8208f0c20b80eee08c08e0b823f0c20b830ec20b0a08c23b80e0b0c382ec20b082e0c82f0c832e820b082e08c23b082c20b8230eec20b0e0cb08e823082e08f08c2836eeee⟩

def LowPriceR17B96I55S14P106 : Quote := Quote.make 17 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR17B96I55S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 184 leaves
def LowPriceR17B96I55S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 10717 1000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea800c308302ee038080eec203b082e0c0b80b082ec320cbbba8003b020b8082ec20b082e0c2830ef0c832e8082e020bb0382c20b820b08eee802f082c08e082f082c3820b0ee80e082f080ec320cb80e03b0c38309eeeeeee⟩

def LowPriceR17B96I55S7P106 : Quote := Quote.make 17 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR17B96I55S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 212 leaves
def LowPriceR17B96I56S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 74283 5000, Fr.frac 1 256, Fr.frac 61786091 67108864,
    0x200e003bbba8000380ee800e8082eee80f0c0f0c20b830380eee820802ef080ec30c3a082c0a0c0bbb802e02c203bb0380ec3082e082c0e0c3bb83082e082c0e0c0bbb038302ec3082e082c0e0c3bb80b082e080ec30e0c20bbb03871ec3082e09c1e7b9eeeeeeee⟩

def LowPriceR17B96I56S0P106 : Quote := Quote.make 17 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR17B96I56S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 225 leaves
def LowPriceR17B96I56S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 15423 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f032ea8003b003b80b02c203ba080ec20b0c0ba082c0e0c3bbbc202c3b02e0832c20b80b0e083c3b082ec20bba8028082ec0e03b082c30e0c3b820b0382ee03820bc20b082e08c23bb0c832c2820b08ec2820b0e0cb08ee8082e0382f082c20b8308ec208f0e80e08f0c836eeeee⟩

def LowPriceR17B96I56S10P106 : Quote := Quote.make 17 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR17B96I56S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 236 leaves
def LowPriceR17B96I56S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 22017 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e002e0203bbb00ec202c0bb80a0c20bb0830ec20ba02c20b820b080eec20b0ca0c3830ec20bbbc20cb2082c820b2c3ba83030380ee8020b8082eec20b0382e082c20bb0c82c20b820b082ee08c20b820bc20b08e0cbb08c832c820b2e80382e0382f082c20b830ec232820f09eeeee⟩

def LowPriceR17B96I56S11P106 : Quote := Quote.make 17 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR17B96I56S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 277 leaves
def LowPriceR17B96I56S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1437 500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea800ec3083082ee0802ec20b0383082ee0380ec20b082e082c20bbbb0830ec20cb80b0a082c20bb082c3a082c20b820b082ec20b0a082c3bbc0b2082cba8082e0383f0380ec3082e082f082c20b820b082ee80e0b082c30a0b820b082eec20b082e082c20bb082c832e08c3820bc20bb082c832e8230c2382e082f08c82c3282309eeeee⟩

def LowPriceR17B96I56S12P106 : Quote := Quote.make 17 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR17B96I56S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 381 leaves
def LowPriceR17B96I56S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9427 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f2a80e0383f02c0b080ee8203b082c0f082e8203b082c20b820b082eeec202c20bb0c2820b082ee0830ec30e02c20bb80b082e0c283082ef082c20b820b082eec30e082c0bb0830ee082c20b820b082ec20b0e082c3bbb02c3820b0a082c3bc20ba80e082f0380ec20b082e082c20bb8208f0c20b80eee08c08e0b823f0c20b830ec20b0a08c20bb80e0b0c382ec20b082e0c82f08c3832e820b082e0c23b082c20b8230eec20b0e08cb082e823082e08f08c2836eeee⟩

def LowPriceR17B96I56S14P106 : Quote := Quote.make 17 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR17B96I56S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 191 leaves
def LowPriceR17B96I56S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 55111 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea800c3080b02ee038080eec203b082e0c20b820b082ec320cbbba8003b00e8082ec20b082e083c20bb0c832e8082e020bb0c382c32820b082eee802f080ec3082e0282f082c3820b0ee80e082f080ec320cb80e03b0c38309eeeeeee⟩

def LowPriceR17B96I56S7P106 : Quote := Quote.make 17 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR17B96I56S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 226 leaves
def LowPriceR17B96I57S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 154187 10000, Fr.frac 1 256, Fr.frac 246582061 268435456,
    0x200e003bbba8000380ee800e8082eee80f0c02f0c203b80b03830eee820802ef080ec30c0ba082c0a0c20bbb802e02c203bb03830ec0b082e082c0e0c0bbb83082e082c0e0c0bbb038302ec0b082e082c0e0c0bbb80b080ee080ec30e0c20bbb0c3871ec0b082e09c1e7b9eeeeeeee⟩

def LowPriceR17B96I57S0P106 : Quote := Quote.make 17 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR17B96I57S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 234 leaves
def LowPriceR17B96I57S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 501 80, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea8003b0203b80b02c203ba080ec20b0c0ba082c0e0c3bbbc202c3b02e0830ec20b80b0e083c3b0832ec20cbba8028082ec0e03b082c30e0c3b820b0382ee03820bc20b082e08c23bb0c832c2820b082ec2820b0e08cb08ee8082e0382f082c20b8308ec3208f0e80e08f0c3836eeeee⟩

def LowPriceR17B96I57S10P106 : Quote := Quote.make 17 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR17B96I57S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 246 leaves
def LowPriceR17B96I57S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 11101 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f032ea8002e002e0203bbb00ec202c0bb80a0c20bb0830ec20cba02c20b820b080eec203b0c3a0c3830ec20bbbc20cb2082c820b0ec3ba83030380ee8020b8082eec20b0382e082c20bb0c3832c20b820b082ee08c20b820bc20b08e0c3bb082c832c820b2e80382e0382f082c20b830ec232820f086eeeee⟩

def LowPriceR17B96I57S11P106 : Quote := Quote.make 17 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR17B96I57S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 278 leaves
def LowPriceR17B96I57S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1151 400, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea800ec3083082ee080ec20b0383082ee0380ec20b082e082c20bbbb08302ec20cb80b0a082c20bb082c0ba082c20b820b082ec20b0a082c3bbc0b2082cba802e0383f0380ec0e082f082c20b820b082ee80e0b082c0a0b820b082eec20b082e082c20bb082c38232e08c23820bc320bb082c832e8230c2382e082f08c382c3282309eeeee⟩

def LowPriceR17B96I57S12P106 : Quote := Quote.make 17 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR17B96I57S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 381 leaves
def LowPriceR17B96I57S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9317 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f2a80e0383f02c0b080ee8203b082c0f082e820b02c20b820b082eeec202c20bb0c2820b082ee0830ec30e02c20bb80b082e0c283082ef082c20b820b082eec30e082c20bb0c80b0ee082c20b820b082ec20b02e082c23bbb02c3820b0a082c20bbc20ba80e082f0382c20b082e08c20bb820f0c2382ee0c08e0b823f0c2380ec20b0a08c20bb80e0b0c382ec20b082e0c282f082c3832e820b082e0c23b082c20b8230eec20b0e08cb082e823082e08f082c2836eeee⟩

def LowPriceR17B96I57S14P106 : Quote := Quote.make 17 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR17B96I57S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 194 leaves
def LowPriceR17B96I57S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 113439 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c080b02ee038080eec203b082e0c20b820b082ec320cbbba800b00e8082ec20b082e083c20bb0c832e8082e020bb0c3830ec32820b082eee802f080ec3082e0280ef082c3820b0ee80e082f0380ec320cb80e03b0c38309eeeeeee⟩

def LowPriceR17B96I57S7P106 : Quote := Quote.make 17 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR17B96I57S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 242 leaves
def LowPriceR17B96I58S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 160213 10000, Fr.frac 1 256, Fr.frac 245990745 268435456,
    0x200e003bbba8000380ee8300e8082eee80f0c03b0c0e03b80b03830eee820802ef080ec0e082f0c20b820f03830eee8302e02c0e03bb038302ec0b080ee080ec30e0c20bbb80b082e082c0e0c20bbb0c383082ec20b080ee080ec30e0c0bbb820b080ee080ec30e02c20bbb0c39c20b080ee79eeeeeeee⟩

def LowPriceR17B96I58S0P106 : Quote := Quote.make 17 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR17B96I58S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 246 leaves
def LowPriceR17B96I58S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 63569 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea8003b0203b80b02c203ba082c20b0c0ba082c0e0c3bbbc202c0bb082e0830ec20b820b02e083c20bb0c832ec20cbba8028082ec0e03b082c30e0c3b820b0c382ee0380ec20b082e08c20bbb0c3832c328320b082ec32820b08e08cb082ee8082e082f082c30e83082ec320b0e80e08f0c2836eeeee⟩

def LowPriceR17B96I58S10P106 : Quote := Quote.make 17 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR17B96I58S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 253 leaves
def LowPriceR17B96I58S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 22381 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00f2ea8002e002e020bbb00ec202c0bb80a0c20bb0830ec20cba02c20b820b080eec20c3b0c3a0c3830ec320cbbbc20cb2082c3820b0ec3ba83030380ee800e8082eec20b0380ee082c20bb0c3830ec320b820b082ee08c20b830ec20b082e0c3bb082c8232c8320b2e80382e0382f082c2830ec232820f086eeeee⟩

def LowPriceR17B96I58S11P106 : Quote := Quote.make 17 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR17B96I58S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
