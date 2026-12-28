module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 369 leaves
def LowPriceR11B96I51S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3393 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00c0bbc02cba80f002e80203b83020b8082eeec0e02c203bb02c0b820c3b0830eee03830ec302e082c20bb80e03b0820bc20ba0380ec20b082e082c20bbbc20b082e082c20bb082c0b820b082ee0c3830ec320cb830e082f082ec20b082e082c23bbb0c820b0ec28320cb0e0c832c3b082ee830c082e023b830382ee00e0b820bf0382c3082e0c3b820b0382ec20b08e0c3b08c3a0c82c20bb820b082e0c3b082c23830eec20b0e082f08e820f082e08f08c3831eeeee⟩

def LowPriceR11B96I51S12P105 : Quote := Quote.make 11 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR11B96I51S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 429 leaves
def LowPriceR11B96I51S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1279 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x30c02c0c0bbb0202c0bbc0ba800b803802eee00382e020bb808e0bf0380b080eec0e0280b082ef0c3820c3b0832ee820b0c0b83082ee0380ec20b082e082c20bbb082c20b8203b0c3830eec20c3b03c3a0c3830ec30e0c3bb80e03b0c3830ee0380ec30e0c3bb02c38230ec30e0c3b830e0c3b0c3832eeec30e082c20bb0832e0c3830ec20cb820b0ca082c20bbc20b0e082c3bb02c820b2e80e082f08c20b8308ee08c20b808ef082c0e0b820b082ec320b082e082c23b830e08f0c382ee08c20b823f082c238232c20b820b08ec232830e0f09eeee⟩

def LowPriceR11B96I51S14P105 : Quote := Quote.make 11 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR11B96I51S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 335 leaves
def LowPriceR11B96I52S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 32459 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc00ec0cbba80c002ee0c3080ee02c302e0c20bbbb02c30e8203b0c2820b082eec202cb280b082e082c203bb082c20b830e0c3b0832ee080ec30e0c3b80e03b0c3830eec30e0c3b0c832e0c3830ec320bbb02c820b2c820b2082cb2ee80e0820bf0c30c20ba0c0a0bb830c20b83082eec0e0b0c380ee082c20bb0c382c20b820b08ee0c282c230e820b082ef0c832c820b2e830380ee02382f08c23830ec320b820f0836eeeee⟩

def LowPriceR11B96I52S10P105 : Quote := Quote.make 11 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR11B96I52S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 349 leaves
def LowPriceR11B96I52S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 12241 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc030ec0bba8002ec0b00b80b08302eee00b80a020bbc0e0c0bb02c20b820b0830eee0c20b80b082ec203b0c3830ee0380ec30e0c3bbbb02c2830e02c0bb0832ec0b2820b082e0830ec20bb02c820b2e0c3830ec20b830e0cb082ec20b208cbb02c832ee80380ee020b820bf020b8082ec0a03b082c20ba0382c30a0c3bb808e03b082c20b823082eec20b082e08c3b0c832e082c28230ef0c832e820f0c382e0382f0c82c20b82309eeeee⟩

def LowPriceR11B96I52S11P105 : Quote := Quote.make 11 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR11B96I52S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 372 leaves
def LowPriceR11B96I52S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 8501 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb020c0bbc032cba80f002e80203b8300b8082eeec0e02c203bb02c0b820c0bb080b0eee080ec302e082c20bb8203b082c20ba0380ec20b0a082c20bbbc20b082e082c20bb082c20b820b082ee0c3830ec30e0c3b830e0b0c82ec20b082e082c20bbbb02c820b0ec28320cb082e0c832c23b082ee830c082e023b830382ee00e0b823f0382c3082e0c3b820b0382ec20b0a0c3b082c3a0c82c20bb823082e0c3b082c23830eec320b0e0c82f082e820f082e08f08c3836eeee⟩

def LowPriceR11B96I52S12P105 : Quote := Quote.make 11 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR11B96I52S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 447 leaves
def LowPriceR11B96I52S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 79 125, Fr.frac 176338579 268435456, Fr.nat 0,
    0x30c02c0c0bbb0202c0bbc0cba800b803802eee0082e020bb808e0bf0380b080eec0e0280b082ef0c0b820c3b0830eee820b0c0b83082ee0380ec20b082e082c20bbb082c20b820b0c3830eec20c3b02c0ba0c380b02ec30a0c3bb80e03b0c3830ee0382c30e0c3bb082c20b820b082ec20b0e0c3b830e0c3b0c3832eeec30e0832c20bb080b2e0c3820b0ec320cb8320cb0ca082c20bbc20b0e082c3bb02c820b2e80e082f08c20b8308ee0c20b80ef082c0e0b820b082ec320b082e082c20bb830e08f0c382ee08c20b823f082c238230ec20b820b08ec232830e0f09eeee⟩

def LowPriceR11B96I52S14P105 : Quote := Quote.make 11 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR11B96I52S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 339 leaves
def LowPriceR11B96I53S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 32949 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc00ec0cbba80002ee0c3080ee02c02e0c20bbbb02c30e8200bb0c2820b082eec202cb0e83082e082c203bb082c20b830e0c3b0832ee082c30e0c3b80e03b0c3830eec30e0c3b0c832e0c3830ec320cbbb082c820b2c820b2082cb2ee80e080ef0c30c20ba0c0a0bb830c20b83082eec0e0b0c3830ee082c20bb0c3832c20b820b082ee0c282c230e820b082ef0c832c820b2e8302380ee02382f082c23830ec320b820f0836eeeee⟩

def LowPriceR11B96I53S10P105 : Quote := Quote.make 11 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR11B96I53S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 363 leaves
def LowPriceR11B96I53S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3087 1250, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc030ec0bba8002ec0b00b80b08302eee00b80a020bbc0e0c0bb02c20b820b0830eee0c20b83082ec203b0c3830ee0380ec30e0c3bbbb082c2830e02c0bb0832ec0b2820b082e0c830ec20bb082c820b0ee0c3830ec320cb830e0c3b082ec20b0e082cbb082c820b2ee8080ee020b80ef020b8082ec0a03b082c30e0ba0382c230a0c3bb808e03b082c20b823082eec20b082e082c23b0c832e082c28230ef0c832e820f0c382e0382f0c82c20b82309eeeee⟩

def LowPriceR11B96I53S11P105 : Quote := Quote.make 11 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR11B96I53S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 388 leaves
def LowPriceR11B96I53S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 17027 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb020c0bbc032c3ba80f002e80203b83038082eeec0e02c203bb02c0b820c0bb0c80b0eee080ec302e082c20bb8203b082c20ba0380ec20b0a08c20bbbc20b082e080ec20c3bb082c20b820b082ee0c3830ec30e0c3b830e0b0c382ec320b082e082c20bbbb02c820cb02ec2832082c3b082e08c832c20bb082ee830c082e023b830382ee00e0b80ef0382c3082e0c3b820b0382ec20b0a08c3b082c23a0c382c20bb823082e0c3b082c20b830eec320b0e0c82f082e820f082e08f08c3836eeee⟩

def LowPriceR11B96I53S12P105 : Quote := Quote.make 11 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR11B96I53S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 458 leaves
def LowPriceR11B96I53S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 78 125, Fr.frac 176338579 268435456, Fr.nat 0,
    0x30c02c0c0bbb0202c0bbc0cba800b80380eee0082e020bb80a0bf0383082ec0e0280b082ef0c0b820c3b0830eee820b00b83082ee080ec3082e0c20bbb082c20b820b03830eec20c3b082c0ba0c380b082ec0b0a082c0bbb80e03b0c3830ee0382c30e0c3bb082c20b820b082ec20b082e082c3b8308e0c3b0c3830eeeec0b0e0830ec20bb0c820b0ee02c3820b02ec320c3b830a0cb0c3a0c82c20bbc20b0e082c3bb082c820b2e82082f0c20b830ee0c20b80ef082c20b823082ec30e0b082e082c20bb830e08f0c382ee08c20b82f082c20b8230ec320b820b08ec20f2830e0f09eeee⟩

def LowPriceR11B96I53S14P105 : Quote := Quote.make 11 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR11B96I53S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 326 leaves
def LowPriceR11B96I53S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 1071 200, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8030c20c0bb0c820cb02ee80e020bb030e830280eec0b0e082c20bb082e80b0c383082ee082c3082e0c20bbb082c2820b0ec32820b0e082c3b082eeee83080ec30380ee00e8082ef082c3082e0c3b820b0c3830eec20b0e08c3b08e0c3832c3b820b0c380ee082c20bb0c82c3820b0eee802e03808ef0c20b83082ec30a0c3b082c3a0380ec320cbb83082e0280ef0380ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR11B96I53S7P105 : Quote := Quote.make 11 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR11B96I53S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 291 leaves
def LowPriceR11B96I54S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 35517 5000, Fr.frac 1 128, Fr.frac 121206827 134217728,
    0xba800c00ee03c3080ee0c02e0c20bbbba800f0c30380ee0c0e03bb8203b0c0e03b830380eeee82080ef080ec20b082c0e0c3ba082c30c3a0c203bbb802e00e83080eef038302ec20b03830ee080ec302e0c20bbb80b080ee080ec30e0c20bbb0c383082ec20b080ee080ec30e0c20bbb820b0830ee03830ec302e02c203bbb0c38709ec20b080ee09c30e7b9eeeeeee⟩

def LowPriceR11B96I54S0P105 : Quote := Quote.make 11 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR11B96I54S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 334 leaves
def LowPriceR11B96I54S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 6689 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc00ec0cbba8000ee0c080ee0c02e0c20bbbb08200bbc30e0820bc20cbb83082e082c203bb082c20b830e0c3b0c832ee082c30e0c3b80e03b0c3830eec30e0c3b0c832e0c3830ec320cbbbc202c3b0e0820bc3820b2082cbc3ba82080ef0c30c20ba0c0a0bb830c20b83082eec20b0c3830ee082c20bb0c3832c20b820b082ee0c280ec230e820b082ef08c832c820b2e8302380ee02382f082c23830ec320b820f0836eeeee⟩

def LowPriceR11B96I54S10P105 : Quote := Quote.make 11 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR11B96I54S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 368 leaves
def LowPriceR11B96I54S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 12453 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec030ec0bba800ec0b00b80b08302eee00b80a020bbc0e00bb02c20b820b0830eee0c20b83082ec203b0c3830ee0380ec30e0c3bbbb0c3830e082c20bbc3200bc3b820b082e0c3830ec20cbb082c3820b0ee0c3830ec320cb830e0c3b0c82ec20b0e082c3bbc0b20c820bcba8080ee02380ef020b8082ec0a03b082c30e0ba0382c230a0c3bb808e03b082c20b823082eec320b082e082c23b08c832e082c28230ef0c832e820f0c382e0382f0c82c20b82309eeeee⟩

def LowPriceR11B96I54S11P105 : Quote := Quote.make 11 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR11B96I54S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 393 leaves
def LowPriceR11B96I54S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 8523 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00f030eec032c3ba80f002e80203b803802eeec0e02c203bb02c20b80e0c0bb0c380b02eee080ec302e02c20bb820b082c20ba0382c20b0a0c20bbbc20b082e080ec20c3bb082c20b820cb082ee0c3830ec30e0c3b830e0b0c382ec320cb082e082c20bbbb0820cbc20b80b0e082c3b082e082c38232c20bbc20cba830c082e03b830382ee00e0b80ef082c3082e0c3b820b0382ec20b0a08c23b082c23a0c382c20bb823082e0c3b082c20b830eec320b08e0c82f082e820f082e08f082c3836eeee⟩

def LowPriceR11B96I54S12P105 : Quote := Quote.make 11 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR11B96I54S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 473 leaves
def LowPriceR11B96I54S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1231 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x30c02c0c0bbb002f02ec02cba800b80380eee0082e023b80a0bf0383082ec0e0280b082ef02c0b820c3b0830eee820b0383082ee082c3082e0c20bbb082c20b820b03830eec0a0c3b082c20ba0c0b80b082ec20b0a082c20bbb820b0c3830ee082c30e0c3bb082c20b820b082ec20b082e082c20bb8308e0c3b08c3830eeeec0b02e0830ec20cbb0c820b0ee082c0b820b082ec30e0c3b8230a0c3b0c3a0c832c20bbc20b082e082c23bb0c820bc3a8208f0c20b80ee0c20b80ef082c20b823082ec30e0b0c82e082c20bb830e08f0c382ee08c20b82f082c20b8230ec320b8320b082ec20f2830e0f09eeee⟩

def LowPriceR11B96I54S14P105 : Quote := Quote.make 11 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR11B96I54S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 329 leaves
def LowPriceR11B96I54S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 688 125, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8030380e020bbc200bb0c820cb02ee03c0e0c20bb80b0c383082ee082c3082e0c20bbbc0b0e082c20bb082e0820bc20b820b0e082c3bc320cbbba83080ec30380ee00e8082ef082c3082e0c20bb820b0c3830eec20b0e082c3b082e0c3832c3b820b0c3830ee082c20bb0c832c3820b0eee802e03808ef0c20b83082ec30a0c3b082c3a0c380ec320cbb83082e0280ef0380ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR11B96I54S7P105 : Quote := Quote.make 11 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR11B96I54S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 386 leaves
def LowPriceR11B96I55S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 18413 2500, Fr.frac 1 256, Fr.frac 127372127 134217728,
    0xba800c00ee03c3080ee0c02e0c20bbbba8003b0c30380ee0c0e03bb8203b0c0e03b830380eeee82080ef080ec0e080ef082c30e0c3b8202f0c383082eee802e00e83080eef038302ec20b03830ee0380ec3082e02c20bbb80b080ee080ec30e0c20bbb0c383082ec20b03830ee03830ec302e02c20bbb820b03830ee03830ec302e082c203bbb0c0b80b082ec20b0830ee03830ec30e02c20bbb8203b03830ee0c38302ec3082e082c20c3bbb0c0b8709ec20b0830ee039c30e7b9eeeeeeee⟩

def LowPriceR11B96I55S0P105 : Quote := Quote.make 11 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR11B96I55S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 351 leaves
def LowPriceR11B96I55S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 33953 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc002ec02cbba8000ee0c080ee0c0e0c20bbbb08203bc30e0820bc20cbb83082e082c203bb082c20b830e0c3b0c830eee082c30e0c3b80e03b0c3830eec302e082c20bb0c3830ee082c23830ec320cbbbc32082c3b0e0c820bc3820b2082cbc3ba82082f0c20f0c20b8308ee830c20b83082eec20b0c3830ee082c20bb0c3830ec320b820b082ee08c20b820bc20b0e0c3bb08c832c820b2e8302380ee02382f082c20b830ec230e820f0836eeeee⟩

def LowPriceR11B96I55S10P105 : Quote := Quote.make 11 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR11B96I55S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 370 leaves
def LowPriceR11B96I55S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 25109 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0302ec0bba800ec0b00b80b08302eee00b83082ec0e03b02c20b820b080eee0c20b83082ec203b0c3830ee0380ec30e0c3bbbb0c3830e082c20bbc32080bc3b820b082e0c3830ec320cbb082c3820b0ee0c3830ec320cb830e0c3b0c832ec20b0e082c3bbc20b20c820bcba8080ee02380ef020b8082ec3082e0382f082c30e0b820f082ee808e03b082c20b823082eec30e0b082e082c23b08c832e0c3820bc20bb08c832e820f0c382e0382f0c82c3282309eeeee⟩

def LowPriceR11B96I55S11P105 : Quote := Quote.make 11 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR11B96I55S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 397 leaves
def LowPriceR11B96I55S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 17053 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00f030eec032c0bba80f002e800e80380eeec0e02c203bb02c20b80e0c0bb0c3820b082eee080ec302e02c20bb80e082f082c20b820f082eec20b082e080ec0e0c3bb082c20b8320c3b082ee0c3830ec30e0c3b830e03b0c3830eec30e0c3b082e0c82c20bbbb0c820cbc20b820b0e082c3b082e082c3820b0ec20bbc20cba830c0e03b830382ee00e0b80ef082c3082e0c3b820b0382ec208f082e0c382f082c20b8230ee823082e0c3b082c20b830eec320b08e08c3b082e820f082e08f082c2836eeee⟩

def LowPriceR11B96I55S12P105 : Quote := Quote.make 11 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR11B96I55S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 483 leaves
def LowPriceR11B96I55S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 379 625, Fr.frac 176338579 268435456, Fr.nat 0,
    0x30c02c02c0bbb002f032ec02cba800b8080eee0082e023b80a0bf0283082ec0e00bc203bb02c0b820c3b0830eee820b0383082ee082c3082e0c20bbb082c20b820b03830eec0f082e0c20b80b082ef082c20b82082f082ee820b0c3830ee082c30e03bb082c20b820b082ec20b082e082c20bb8308e0c3b082c23830eeeec0b02e0830ec20c3bb02c820b02ee082c20b820b082ec0b0e082c3b82082f082e0c3832f082c3830eec20cb082e0c82c20bbb0c820bc3a8208f0c2380ee020b80ef082c20b823082ec0e0b0c82e082c20bb80e08f0c382ee08c20b82f082c20b820b08ec230e8320b082ec20b2830e0f09eeee⟩

def LowPriceR11B96I55S14P105 : Quote := Quote.make 11 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR11B96I55S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 344 leaves
def LowPriceR11B96I55S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 28307 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8030380e020bbc200bb0c820c3b02ee03c0e0c20bb80b0c0b83082ee082c3082e0c20bbbc0b0e082c20bb0832e0820bc20b820b082e082c3bc320cbbba8080ec30380ee0c0e03bb080ec3082e0c20bb80e0b0c20b830eec20b0e082c3b082e08c3830ec23b820b0c3830ee082c30e0bb0c832c3820b0eee802e03808ef0c20b83082ec20f082e0c3830ef082c3820f0ee83082e0280ef0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR11B96I55S7P105 : Quote := Quote.make 11 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR11B96I55S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 419 leaves
def LowPriceR11B96I56S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 19117 2500, Fr.frac 1 256, Fr.frac 254376951 268435456,
    0xba800c00ee03c3080ee0c02e0c203bbbba8003b02c30380ee0c0e03bb8203b0c0e03b80b03830eeee82080ef080ec0e080ef082c30e0c3b80e082f0c0b83082eee8082e03c0e0c0bbb0383082ec20b0c0e8302ee03830ec3082e082c203bbb80b080ee080ec302e02c20bbb0c0b80b082ec20b03830ee03830ec3082e082c20bbb820b03830ee03830ec3082e082c203bbb0c20b820b080eec20b03830ee03830ec302e02c20bbb8203b0c3830ee0c38302ec0b082e082c0e0c3bbb0c20b82709ec20b03830ee079c71e7b9eeeeeeee⟩

def LowPriceR11B96I56S0P105 : Quote := Quote.make 11 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR11B96I56S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 361 leaves
def LowPriceR11B96I56S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 3447 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc002ec02cbba8000ee0c080ee0c0e020bbbb08203bc30e0820bc20cbb83082e082c203bb080ec20cb830e0c3b0c830eee082c30e0c3b8203b0c3830eec0b082e082c20bb0c3830ee082c20b82308ec30e0cbbbc32082c3b0e0c820bc3820b2082cbc20bba82082f00f0c20b8308ee830c20b83082eec20b0c3830ee082c20bb0c3830ec320b820b082ee083c20b820bc20b08e0c3bb082c832c8320b2e8302380ee0282f082c20b830ec20f0e820b0836eeeee⟩

def LowPriceR11B96I56S10P105 : Quote := Quote.make 11 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR11B96I56S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 375 leaves
def LowPriceR11B96I56S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 2531 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec00b02ec0bba800ec0b00b80b08302eee038082ec203b02c20b820b080eee0c20b83082ec203b0c3830ee0380ec30e0c3bbbb0c3830e082c20bbc320820bc0bb820b082e0c3830ec320c3bb082c3820b0ee0c3830ec30e0c3b830e0c3b0c3832ec20b0e082c3bbc20b20c820bcba8082e0380ef020b8082ec3082e0382f082c30e0b820f082ee80e03b082c0e0b823082eec30e0b082e082c20bb082c3832e0c3820bc20bb08c832e820b0c382e0282f0c82c3282309eeeee⟩

def LowPriceR11B96I56S11P105 : Quote := Quote.make 11 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR11B96I56S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
