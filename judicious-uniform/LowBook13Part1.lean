module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 435 leaves
def LowPriceR12B96I52S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 6971 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3002c00bbb002f02ec0cba8038080eee0082e023b808e0bf08082ec208302ef0c3820b080eee80b03802ee082c3082e0c20bbb02c20b820b080eec20b02c0ba0c3830ec30a02c0bbb820b0c3830ee082c30e0c3bb0c20b820b082ec20b082e082c20bb83082e0c3b082c23830eeeec30e082c20bb080b0ee0c3820b02ec320c3b830a0c3b0c3a0c3832c20bbc20b0e082c3bb0820bca82082f0c20b830ee0c20b80ef082c0e0b820b082ec30e0b0c382e082c20bb830e082f08c382ee08c0e0b823f082c20b820b08ec320b8320b082ec20f2830e08f09eeee⟩

def LowPriceR12B96I52S14P105 : Quote := Quote.make 12 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR12B96I52S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 312 leaves
def LowPriceR12B96I53S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 3723 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec0cbba8000ee0082e0c0e03bbb08203bc0e00bc20bb83082e02c20bb082c20b80e0c3b0c832ee082c0e0c3b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbc202cb0e0820bc3820b2082cbc3ba8083f003a020bb83020b8082eec20b0c380ee082c20bb0c3830ec320b820b082ee0c280ec230e820b082ef082c832c8320b2e830380ee02382f082c20b830ec320cb80e0f0836eeeee⟩

def LowPriceR12B96I53S10P105 : Quote := Quote.make 12 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR12B96I53S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 343 leaves
def LowPriceR12B96I53S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6941 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec030ec0bba800ec30380b080eee0380a03bc203b0c20b820b082ee00b83082ec20b03830ee082c30e0c3bbbb080e02c0bbc203c3b820b082e0830ec20cbb082c3820b0ee0c3830ec320cb830e0c3b0c832ec20b0e082c3bbc0b20c820bcba802e03823f00b808ec0a03b082c30e0ba0382c230a0c3bb80e03b082c0e0b823082eec30e0b082e082c20bb082c3832e082c2820b0ef08c832e820f0c382e0382f0c82c20b82309eeeee⟩

def LowPriceR12B96I53S11P105 : Quote := Quote.make 12 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR12B96I53S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 374 leaves
def LowPriceR12B96I53S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4759 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300f00eec032c3ba83002e8020b8080eeec20c20bb02c0b820c3b080b02eee082c0e0c20bb820b082c20ba082c30a0c20bbbc0b082e082c20bb082c20b820b082ee080ec30e0c3b80e03b0c3830eec30e0c3b082e0c82c20bbbb0820cbc0b80b0e082c3b082e082c3820b0ec20bbc20cba800e03b80382ee00e0b823f082c3082e0c3b820b0382ec20b0a082c20bb082c20ba0c382c320bb823082e0c23b082c20b8230eec320cb08e08c82f082e820f082e08f082c3831eeeee⟩

def LowPriceR12B96I53S12P105 : Quote := Quote.make 12 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR12B96I53S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 455 leaves
def LowPriceR12B96I53S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 6891 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3002c0c0bbb002f02ec0cba8038080eee0082e023b808e0bf08082ec208302ef0c3820b0830eee80b0380ee082c3082e0c20bbb02c20b820b080eec203b02c0ba0c38302ec30a082c20bbb820b03830ee082c30e03bb0c20b83082ec20b082e082c20bb83082e0c3b082c20b830eeeec0b0e0830ec20bb0c820b0ee02c3820b082ec30e02c3b820b0a082c3b08c3a0c3830ec20bbc20b082e082c20bbb0c820bc3a8208f0c20b80ee0c20b80ef082c20b823082ec30e0b0c382e082c20bb830e08f08c382ee08c0e0b823f082c20b820b08ec2320cb8320b082ec20f2830e08f09eeee⟩

def LowPriceR12B96I53S14P105 : Quote := Quote.make 12 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR12B96I53S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 288 leaves
def LowPriceR12B96I53S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 15273 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800200bbc00bb0c820b02ee03c0e0c0bb830280ee02c302e0c20bbbc30e082c20bb082e082c20b820b0a082c3bc320cbbba802c082e00e802ef082c308e0c3b820b0c3830eec20b0e08c3b082e0c3832c23b820b0382e0c20bb0c82c3820b0eee80e0380ef020b8082ec0a03b082c3a0380ec320cbb83082e0280ef0380ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR12B96I53S7P105 : Quote := Quote.make 12 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR12B96I53S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 315 leaves
def LowPriceR12B96I54S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 81419 10000, Fr.frac 1 256, Fr.frac 253930245 268435456,
    0x3a800c00ee0c00ee0c0e0c0bbbba800b0c0280ee0c0e03bb80b0c0e03b830380eeee8080ef082c0e082f0c0e03b820f0c3830eee802e028082ef0380ec0b0380ee080ec30e0c20bbb83082e080ec0e0c20bbb038302ec0b080ee080ec30e0c0bbb80b080ee0830ec30e02c20bbb0c383082ec0b080ee080ec30e0c0bbb820b0830ee03830ec302e02c203bbb0c38709ec0b082e09c30e7b9eeeeeeee⟩

def LowPriceR12B96I54S0P105 : Quote := Quote.make 12 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR12B96I54S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 321 leaves
def LowPriceR12B96I54S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 9449 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec0cbba8000ee0082e0c0e03bbb08203bc0e00bc20bb83082e02c20bb082c20b80e0c3b0c830eee082c0e03b820b0c3830eec30e0c20bb0c3830ee0c20b830ec30e0c3bbbc202c3b0e0c820bc3820b2082cbc0bba8082f030380ee83020b8082eec20b0c380ee082c20bb0c3830ec320b820b082ee08c20b820bc20b08e0c3bb082c832c8320b2e830380ee02382f082c20b830ec20f0e80e0f0836eeeee⟩

def LowPriceR12B96I54S10P105 : Quote := Quote.make 12 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR12B96I54S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 343 leaves
def LowPriceR12B96I54S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3501 1250, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec030ec0bba802c30383080eee03802ec203b0c20b820b082ee00b83082ec20b03830ee082c30e0c3bbbb080e02c20bbc200bc3b820b082e0830ec20cbb082c3820b0ee0c3830ec30e0c3b830e0c3b0c3832ec20b0e082c3bbc20b20c820bcba802e0380ef0380ec3082e0382f082c30e0b820f082ee80e03b082c0e0b823082eec30e0b082e082c20bb082c3832e08c3820bc20bb082c832e820f0c382e0382f0c82c3282309eeeee⟩

def LowPriceR12B96I54S11P105 : Quote := Quote.make 12 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR12B96I54S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 373 leaves
def LowPriceR12B96I54S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 9533 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300f00eec032c3ba83002e800e8080eeec20c20bb02c0b820c3b080b02eee082c0e0c20bb80e082f02c20b820f082eec0b082e082c203bb082c20b820c3b082ee080ec30e0c3b80e03b0c3830eec30e0c3b082e0c3832c20bbbb0820cbc20b820b0e082c3b082e082c3820b0ec20bbc20cba800e03b8082ee00e0b80ef082c3082e03b820b0382ec2082f082e0c380ef082c20b8230ee823082e0c23b082c20b8230eec230e0cb082e08c3b082e820f082e08f082c2831eeeee⟩

def LowPriceR12B96I54S12P105 : Quote := Quote.make 12 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR12B96I54S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 461 leaves
def LowPriceR12B96I54S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1701 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3002c0c0bbb002f02ec02cba8038080eee0082e023b80a3f08082ec203c0bb0c0b8203b0830eee80b080ee082c082e0c20bbb02c20b820b080eec302e0c38302ef02c20b82082f082ee820b0380ee082c0e03bb0c20b83082ec20b082e082c20bb83082e0c3b082c20b82308eeeec0b02e0830ec20cbb0c820b02ee082c0b820b082ec30e082c3b82082f082e082c3830ef082c38230eec20cb082e0c82c20bbb0c820cbc3a820f0c2380ee020b80ef082c20b823082ec30e0b0c382e082c20bb830e08f0c2382ee08c0e0b82f0c82c20b820b08ec20f0e830e0b082ec20b28230e08f09eeee⟩

def LowPriceR12B96I54S14P105 : Quote := Quote.make 12 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR12B96I54S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 300 leaves
def LowPriceR12B96I54S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 3924 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800203bc00bb0c820b02ee0c0e0c0bb830280ee02c3082e0c20bbbc30e082c20bb0832e082c20b820b0a082c23bc320cbbba802c082e0c0e03bb082c3082e0c23b820b0c3830eec20b0e082c3b082e08c3830ec20bb820b0c380ee082c20bb0c832c3820b0eee80e0380ef020b8082ec3082e0380ef082c3820f0ee83082e0280ef0380ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR12B96I54S7P105 : Quote := Quote.make 12 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR12B96I54S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 340 leaves
def LowPriceR12B96I55S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 16879 2000, Fr.frac 1 256, Fr.frac 126776491 134217728,
    0x3a80000ee0c00ee0c0e0c20bbbba800b0c0280ee0c0e03bb80b0c0e03b830380eeee8080ef080ec0e082f02c0e03b820f0c3830eee802e028082ef038302ec20b03830ee080ec302e0c20bbb83080ee080ec30e0c20bbb0c383082ec20b080ee080ec30e0c20bbb820b080ee03830ec302e02c203bbb0c380b082ec20b080ee0830ec30e0c20bbb820b03830ee03830ec302e082c203bbb0c38709ec20b080ee09c30e7b9eeeeeeee⟩

def LowPriceR12B96I55S0P105 : Quote := Quote.make 12 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR12B96I55S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 338 leaves
def LowPriceR12B96I55S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 38373 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc00ec02cbba8002e002e0c0e03bbb08203bc0e080bc20bb8082e02c20bb082c20b80e0c3b0c830eee082c0e03b820b0c3830eec302e02c20bb0c3820b0ee082c20b82308ec30e0c3bbbc32082c3b0e0c820bc0b820b0e082c3bc20bba802f030380ee8020b8082eec20b0c380ee082c20bb0c3830ec320cb8320b082ee08c20b820bc20b08e0c3bb082c8232c38320b2e8302380ee02382f082c20b830ec20f0e80e0f0836eeeee⟩

def LowPriceR12B96I55S10P105 : Quote := Quote.make 12 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR12B96I55S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 358 leaves
def LowPriceR12B96I55S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 28247 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec030ec0bba802c30383080eee03802ec203b0c20b820b082ee0383082ec20b03830ee082c30e0c3bbbb0380e02c20bbc32080bc0bb820b082e03830ec320c3bb082c3820b082ee0c3830ec30e0c3b830e0c3b0c3830eec20b082e082c23bbc20b20c820bcba802e0382f0380ec3082e082f082c30e0b820f082ee80e03b082c0e0b823082eec30e0cb0c82e082c20bb082c38232e08c3820bc320bb082c832e820f0c382e0382f0c382c3282309eeeee⟩

def LowPriceR12B96I55S11P105 : Quote := Quote.make 12 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR12B96I55S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 389 leaves
def LowPriceR12B96I55S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 19087 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300f00eec032c0bba8300e800e8082eec20c20bb02c20b820c0bb0c380b02eee082c0e0c20bb80e082f0c20b820f082eec0b082e082c203bb082c20b820c3b0832ee080ec30e0c3b80e0b0c3830eec30e0c3b0c832e0c3830ec320bbbb08202c3bc20cb820b0e082c20bb082e082c20b820b0ec20bbc320cba800e03b8082ee00e0b80ef082c308e03b820b0382ec2082f082e0c2380ef082c20b82308ee823082e0c3b082c20b82308eec230e0cb082e083c3b082e820f082e08f082c2831eeeee⟩

def LowPriceR12B96I55S12P105 : Quote := Quote.make 12 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR12B96I55S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 470 leaves
def LowPriceR12B96I55S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 671 1000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3002c0c0bbb002f02ec02cba8038082ee0082e03b80a3f08082ec203c0bb0c0b8203b0830eee80b080ee082c0e03bb02c20b820b082ec302e0c38302ef02c20b82082f082ee820b0380ee082c0e03bb0c20b83082ec20b082e082c20bb83082e0c3b082c20b82308eeeec0b02e0830ec20c3bb02c3820b02ee082c20b820b082ec0b0e082c20bb82082f082e082c238230ef082c20b820f0eec320cb082e0c832c20bbb0c8320cbc3a820f0380ee020b80ef082c20b823082ec30e0b0c382e082c20bb80e08f0c2382ee08c0e0b82f0c382c20b820b082ec20f08e830e0b082ec20b0e8230e08f0c9eeee⟩

def LowPriceR12B96I55S14P105 : Quote := Quote.make 12 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR12B96I55S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 312 leaves
def LowPriceR12B96I55S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 16143 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800203bc00bb0c820b02ee0c0e0c0bb8302802ee02c3082e0c20bbbc30e082c20bb0832e0830ec20b820b0a082c20bbc320cbbba802c082e0c0e03bb082c3082e0c20bb820b0c23830eec20b08e082c3b082e082c3830ec20bb820b0c380ee082c0e0bb0c832c3820b0eee80e0380ef020b8082ec20f082e0c380ef082c3820f0ee83082e0280ef0380ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR12B96I55S7P105 : Quote := Quote.make 12 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR12B96I55S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 367 leaves
def LowPriceR12B96I56S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 43797 5000, Fr.frac 1 256, Fr.frac 253156973 268435456,
    0x3a80000ee0c00ee0c0e0c20bbbba800b0c0c203ba0c0e03bb820b0c0e03b830380eeee8080ef080ec0e082f02c0e0c3b8202f0c383082eee802e0c203bb038302ec20b02830ee080ec3082e02c20bbb80b080ee080ec30e0c20bbb0c383082ec20b03830ee03830ec302e02c20bbb820b03830ee03830ec302e02c203bbb0c0b80b082ec20b03830ee03830ec30e02c20bbb820b03830ee0c38302ec3082e082c203bbb0c0b8709ec20b0830ee079c71e7b9eeeeeeee⟩

def LowPriceR12B96I56S0P105 : Quote := Quote.make 12 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR12B96I56S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 346 leaves
def LowPriceR12B96I56S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 38961 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc00ec02cbba8002e002e0203bbb08203bc0e082c20bb802e0c20bb082c30e80e0c3b0c3830eee082c0e03b820b0c3830eec3082e02c20bb082c3820b0ee082c20b820b082ec20b0e08c3bbbc32082c3b0e0c830ec20b820b0a082c3bc20bba802f030380ee8020b8082eec20b0c380ee082c0e0bb0c3830ec30e0cb830e0b082ee08c20b820bc20b08e0c3bb082c8232c38320b0ee8302380ee0282f082c20b830ec20f0e80e0b0836eeeee⟩

def LowPriceR12B96I56S10P105 : Quote := Quote.make 12 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR12B96I56S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 360 leaves
def LowPriceR12B96I56S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 28481 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0302ec0bba802c30383080eee0802ec203b0c20b80b082ee03802ec20b03830ee082c30e0c3bbbb0380a02c20bbc32082c0bb820b082e03830ec30e0c3bb082c2820b082ee0c3830ec30e0c3b830e0c3b0c3830eec320cb082e082c20bbbc20b20c820bcba802e0382f0380ec3082e082f082c30e03b820f082ee80e0b082c0e0b823082eec30e0c3b0c82e082c20bb082c38230ee08c3820bc320bb082c832e820b0c382e0282f0c382c3282309eeeee⟩

def LowPriceR12B96I56S11P105 : Quote := Quote.make 12 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR12B96I56S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 391 leaves
def LowPriceR12B96I56S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2387 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300f00eec030ec0bba8300e8028082eec20c0bb02c20b820c0bb0c380b082eee02c0e0c0bb82082f0c20b83082eec0b082e082c203bb082c20b80e0c3b0832ee080ec30e0c3b80e0b0c3830eec30e0c3b0c3830ee0c3830ec320bbbb0c83202c3bc20cb820b02e082c20bb0832e082c20b820b08ec320bbc320cba8020b8082ee020b80ef082c08e03b820b0382ec2082f082e0c2380ef082c20b820f08ee823082e03b082c20b82308eec20b0e0cb082e083c3b082e820b082e08f082c28309eeeee⟩

def LowPriceR12B96I56S12P105 : Quote := Quote.make 12 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR12B96I56S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 478 leaves
def LowPriceR12B96I56S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 6609 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3002c0c0bbb002f032ec02cba8038082ee0082e03b80a3f0802ec20c0bb0c0b8203b0830eee83080ee082c0e03bb02c20b820b082ec302e0c38302ef082c20b82082f082ee820b0380ee082c0e0bb0c20b83082ec20b082e082c20bb8308e0c3b082c20b82308eeeec0b02e080b02ec20c3bb02c3820cb082ee082c20b820b082ec20b02e082c20bb82082f082e082c20b82308ef082c20b820f08eec30e02c3b082e0c3832c20bbb03c8320cbc3a820b0382e0282f082c20b83082ec0e0b0c382e082c20bb80e0b0c2382ee08c0a0b82f0c382c20b820b082ec208f08e8230e0b082ec320b0e8230e08f0c86eeee⟩

def LowPriceR12B96I56S14P105 : Quote := Quote.make 12 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR12B96I56S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 317 leaves
def LowPriceR12B96I56S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 66463 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800203bc00bb0c820b02ee0c0e0c0bb830c20ba02c3082e0c20bbbc30e082c20bb0832e0830ec20b830e082f082ec320cbbba802c082e0c0e03bb082c3082e0c20bb820b0c20b8308eec20b082e082c23b0ca082c38230ec20bb820b0c3830ee082c0e0bb0c3832c238320b0eee80e0280ef020b8082ec20f082e0c380ef082c3820f0ee83082e0c20bb0380ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR12B96I56S7P105 : Quote := Quote.make 12 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR12B96I56S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 396 leaves
def LowPriceR12B96I57S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 91049 10000, Fr.frac 1 256, Fr.frac 252740783 268435456,
    0x3a80000ee0c00ee0c0e0c20bbbba800b0c0c0e03ba0c0e03bb820b0c0e03b830380eeee8080ef080ec0e080ef082c30e0c3b80e03b0c0b83082eee802e0c203bb0383082ec20b083c0e0c3ba0380ec3082e082c203bbb80b080ee080ec30e0c20bbb0c0b80b082ec20b03830ee03830ec3082e082c20bbb820b03830ee03830ec3082e082c203bbb0c20b820b082ec20b03830ee03830ec302e02c20bbb8203b03830ee0c38302ec0b082e082c20c3bbb0c20b82709ec20b03830ee079c71e7b9eeeeeeee⟩

def LowPriceR12B96I57S0P105 : Quote := Quote.make 12 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR12B96I57S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 361 leaves
def LowPriceR12B96I57S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 39557 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc00ec202cbba8002e002e0203bbb08203bc0e082c20bb802e0c20bb082c0f0e80e0c3b0c380b0eee082c0e03b820b03830eec3082e082c20bb082c3820b0ee082c20b820b082ec20b0e082c3bbbc32082c3b02e0c830ec20b8320cb0a082c3bc20bba802f030380ee8020b8082eec20b0c380ee082c0e0bb08c23830ec30e0cb830e0b082ee082c20b80a0bc20b082e08c3bb082c3820b2c38320b0ee8302380ee0282f082c20b830ec20f0e80e0b0836eeeee⟩

def LowPriceR12B96I57S10P105 : Quote := Quote.make 12 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR12B96I57S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 369 leaves
def LowPriceR12B96I57S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 28709 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0302ec0cbba802c30383080eee080ec20b0c20b80b082ee0380ec20b0380ee082c30e0c3bbbb0380a02c20bbc32082c0bb820b082e03830ec30e0c3bb082c2820cb082ee0c383082ec0b0e082c3b83082e0c3b08c3830eec320cb082e0c82c20bbbc20cb20c820bcba80e0382f0380ec30e082f082c0e03b820b082ee80e0b082c0a0b823082eec30e0c3b0c382e082c20bb082c238230ee08c23820bc320bb082c8232e820b0c382e0282f08c382c3282309eeeee⟩

def LowPriceR12B96I57S11P105 : Quote := Quote.make 12 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR12B96I57S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
