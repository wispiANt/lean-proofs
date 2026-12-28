module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 243 leaves
def LowPriceR16B96I49S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 211 80, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f2a8000eec0b08302ee00b83080eec20b0830ee0c0b83082ec20b082e082c20bbbb02c3820cb0a02c3820b0ec20bbc20cba800b8082ee020b823f0c20b83082ec20f082e0380ef082c20b820f08ee83082e03b082c20b820b082eec20b0e0cb082e0823c23b082e820f0c382e082f082c282309eeeee⟩

def LowPriceR16B96I49S12P106 : Quote := Quote.make 16 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR16B96I49S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 285 leaves
def LowPriceR16B96I49S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1189 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb02c2a800ee00e03b80e3f02c0b02e80e020bb082c02f082e802e0c20bb082c20b820b080eeeec20c3b082e082c20b830e0830ef0c830eec20b0e082c20bbb0820bca83082e020b80ef0c20b83082ec20b0c380ee082c20bb8308e082f082c20b830eee082c2308e0b80a3f0c3832c20b820b082ec2082f08e820b082e0c3b0c82ec20b282308e08f0c9eeee⟩

def LowPriceR16B96I49S14P106 : Quote := Quote.make 16 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR16B96I49S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 242 leaves
def LowPriceR16B96I50S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 26509 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f2a8000eec0b08302ee00b83082ec20b08302ee0c0b83082ec20b082e082c20bbbb02c0b820cb0a082c3820b0ec20bbc20cba803808ee020b823f020b83082ec3082e0380ef082c20b820f082ee8082e03b082c20b820b082eec20b0e0c3b082e0c823c23b082e820f0c382e082f082c282309eeeee⟩

def LowPriceR16B96I50S12P106 : Quote := Quote.make 16 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR16B96I50S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 295 leaves
def LowPriceR16B96I50S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9453 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb02c2a800ee020b823f02c0b00ee80e020bb082c02f082e802e0c20bb082c20b820b0380eeeec20c3b0832e082c20b830e0c3830ef0c3830eec20b02e0832c20bbb0820cbca83082e020b80ef0c20b83082ec20b0c380ee082c20bb8308e082f082c20b830eee082c308e0b80a3f0c3830ec20b820b082ec32082f082e820b082e0c3b08c82ec320b282308e08f0c9eeee⟩

def LowPriceR16B96I50S14P106 : Quote := Quote.make 16 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR16B96I50S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 245 leaves
def LowPriceR16B96I51S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 26629 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec02f2a8002ec0b08302ee00b83082ec203b08302ee0c0b83082ec20b082e082c20bbbb02c0b8202c3b0ca082c3820b0ec20bbc20cba80380ee020b823f020b8082ec3082e0380ef082c20b820f082ee8082e03b082c20b820b082eec20b0e08c3b082e0c823c23b082e820f0c382e082f082c282309eeeee⟩

def LowPriceR16B96I51S12P106 : Quote := Quote.make 16 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR16B96I51S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 305 leaves
def LowPriceR16B96I51S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9387 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00ec2a800ee020b823f02c0b080ee80e020bb082c02f082e802e0c20bb082c20b820b0380eeeec202c0bb080b2e0830ec20cb80f02e0c3830ef0c3820f0eec20b082e0c832c20bbb0820cbca83082e02380ef0c20b83082ec20b0c380ee082c20bb80e082f082c20b830eee08c308e0b823f0c3830ec320b820b082ec32082f082e820b082e0c3b08c82ec320b282308e08f0c9eeee⟩

def LowPriceR16B96I51S14P106 : Quote := Quote.make 16 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR16B96I51S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 222 leaves
def LowPriceR16B96I52S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 39691 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e0c082e02c0e00bbbb00ec20cb80e0c20bb0820bc0ba082c20b820b082ec20b082e082c20bbbc0b20c832cba80f0c20f0c20b8308ee830c20b83082eec20b082e082c20bb082c20b820b0ee08c23820bc320bb082c8232e830382e0382f08c3832c32820f09eeeee⟩

def LowPriceR16B96I52S11P106 : Quote := Quote.make 16 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR16B96I52S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 254 leaves
def LowPriceR16B96I52S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 13367 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec02f0ea8002ec0b083082ee0383082ec203b0380b02ee0c0b83082ec20b082e082c20bbbb02c0b83202c3b0ca082c20b820b082ec20cbbc20cba80380ee023823f020b8082ec3082e0380ef082c20b820f082ee8082e03b082c20b820b082eec20b08e08c3b082e0c823c23b082e820f0c382e082f082c282309eeeee⟩

def LowPriceR16B96I52S12P106 : Quote := Quote.make 16 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR16B96I52S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 318 leaves
def LowPriceR16B96I52S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9313 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb0302ec32a800ee020b823f02c0b080ee80e020bb082c02f082e802e0c20bb082c20b820b0380eeeec202c0bb080b0ee0830ec20c3b80f02e0c3830ef02c0b820f082eec20b082e0c830ec20bbb08320cbc3a83082e02382f0c20b83082ec20b0380ee082c20bb80e082f08c20b830eee08c308e0b823f0c3830ec30e0cb820b082ec32082f082e820b082e0c3b08c382ec320b0e82308e08f0c9eeee⟩

def LowPriceR16B96I52S14P106 : Quote := Quote.make 16 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR16B96I52S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 206 leaves
def LowPriceR16B96I53S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 27433 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f02ea80003bb0c03b820b00bc203ba0380ec20b082e082c20bbbc20cb0e082c0b832082f082ec20bba800e8082ec082e023b082c20b820b082ee03820bc20b082e0c3bb082c3820b0ec282320cb0ee8082e0382f08c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR16B96I53S10P106 : Quote := Quote.make 16 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR16B96I53S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 226 leaves
def LowPriceR16B96I53S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1603 400, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e0c082e0c0e00bbbb00ec20c3b80e0c20bb0820bc20ba082c20b820b082ec20b082e082c20bbbc0b20c832cba80f0c20f0c20b8308ee830c20b83082eec20b082e082c20bb082c20b820b0ee08c23820bc230e0bb082c820b2e830382e0382f08c3832c32820f09eeeee⟩

def LowPriceR16B96I53S11P106 : Quote := Quote.make 16 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR16B96I53S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 270 leaves
def LowPriceR16B96I53S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1073 400, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea8002ec0b083082ee0383082ec203b0380b082ee0c0b83082ec20b082e082c20bbbb0832c0b830e082c0bb0ca082c20b820b082ec320cbbc202cba80380ee023823f020b8082ec3082e0380ef082c20b820f082ee8082e03b082c20b820b082eec20b082e082c3b0c82e0c823c20bb0c82e820f0c382e082f0c82c282309eeeee⟩

def LowPriceR16B96I53S12P106 : Quote := Quote.make 16 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR16B96I53S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 333 leaves
def LowPriceR16B96I53S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9231 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00f02ec0f2a802e020b823f02c0b080ee80e020bb082c202f080ee80e020bb082c20b820b0380eeeec202c0bb080b02ee0830ec20c3b80f082e0c0b83082ef082c20b8208f082eec20cb082e0c3820b0ec20bbb0c832082cbc3a8082e0382f0c20b808ec20b0380ee082c20bb80e082f08c20b80eee08c08e0b823f0c3830ec30e0c3b820b082ec30e082f082e820b082e0c3b08c382ec320cb0e82308e08f0c836eeee⟩

def LowPriceR16B96I53S14P106 : Quote := Quote.make 16 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR16B96I53S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 178 leaves
def LowPriceR16B96I53S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 93573 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea8003c30830ee0383080eec203b082e0c0b80b082ec20cbbba80203b020b8082ec20f082e0c382f0c832e8082e023b082c23820b0eee8082f080ec30e082f082c38230ee80e080ef082c20cb80e08f0c3831eeeeeee⟩

def LowPriceR16B96I53S7P106 : Quote := Quote.make 16 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR16B96I53S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 207 leaves
def LowPriceR16B96I54S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 63151 5000, Fr.frac 1 256, Fr.frac 124663811 134217728,
    0xe00e0203bbba80030380ee8020b8082eee802f0c0f0c20b83080eee80e0802ef080ec30c3a02c0e03bb802e03c20c3bb080ec3082e082c20c3bb83082e082c0e0c0bbb03830ec302e082c20c3bb80b082e080ec30e0c0bbb03871ec302e09c27b9eeeeeeee⟩

def LowPriceR16B96I54S0P106 : Quote := Quote.make 16 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR16B96I54S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 216 leaves
def LowPriceR16B96I54S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 11141 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f032ea8000bb0c203b820b00bc203ba0380ec20b082e082c0e0c3bbbc202cb0e0832c0b830e082f082ec20bba800e8082ec082e023b082c30e0b820b082ee03820bc20b082e0c3bb082c3820b0ec282320cb0ee8082e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR16B96I54S10P106 : Quote := Quote.make 16 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR16B96I54S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 233 leaves
def LowPriceR16B96I54S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 2528 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc02f02ea8002e0c082e0c0e00bbbb00ec20c3b80e02c20bb0820bc20ba082c20b820b082ec20b082e082c20bbbc20b20c820f2cba80f0c20f020b8308ee830c20b83082eec20b082e082c20bb082c20b820b08ee08c23820bc230e0cbb082c820b2e830382e0382f08c23832c32820f09eeeee⟩

def LowPriceR16B96I54S11P106 : Quote := Quote.make 16 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR16B96I54S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 275 leaves
def LowPriceR16B96I54S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 26899 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea8002ec0b083082ee038082ec203b0380b082ee00b83082ec20b082e082c20bbbb0830ec20b80b0e082c20bb03ca082c20b820b082ec320cbbc32082cba80380ee023823f020b8082ec3082e0282f082c20b820b082ee808e03b082c20b820b082eec20b082e082c23b0c82e0c820bc20bb0c82e820f0c382e082f0c82c282309eeeee⟩

def LowPriceR16B96I54S12P106 : Quote := Quote.make 16 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR16B96I54S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 348 leaves
def LowPriceR16B96I54S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4571 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00f02ec02f2a802e03823f02c0b0802ee80e020bb082c202f080ee80e020bb082c20b820b0380eeeec202c20bb0820b02ee0830ec202c0bb820b082e0c283082ef082c20b820b082eec20c3b082e082c3820b0ec320cbbb0c80b2082cbc0ba8082e0382f020b80ec20b0380ee082c20bb80e08f08c20b80eee08c08e0b823f0c23830ec230a0c3b80e0b082ec230e082f082e820b082e0c3b082c3832ec2320cb0e82308e08f08c836eeee⟩

def LowPriceR16B96I54S14P106 : Quote := Quote.make 16 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR16B96I54S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 188 leaves
def LowPriceR16B96I54S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 96131 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea8003c3080b0ee038080eec203b082e0c0b820b082ec320cbbba80203b020b8082ec20b082e0c2832f0c832e8082e020bb082c20b820b0eee8082f080ec308e082f082c3820b0ee80e0280ef080ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR16B96I54S7P106 : Quote := Quote.make 16 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR16B96I54S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 221 leaves
def LowPriceR16B96I55S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 8172 625, Fr.frac 1 256, Fr.frac 1944089 2097152,
    0xe00e0203bbba80030380ee83020b8082eee802f0c0f0c20b80b0380eee80e02802ef080ec30c3a082c0e0c3bb8302e03c20c3bb0380ec3082e082c0e0c3bb83082e082c0e0c0bbb03830ec3082e082c0e0c3bb80b082e080ec30e0c20bbb03871ec3082e09c0e7b9eeeeeeee⟩

def LowPriceR16B96I55S0P106 : Quote := Quote.make 16 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR16B96I55S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 221 leaves
def LowPriceR16B96I55S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1131 200, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f032ea8000bb0c203b820b00bc203ba0380ec20b082e082c0e0c3bbbc202c3b02e0832c20b830e082f082ec20bba800e8082ec082e023b082c30e0b820b082ee03820bc20b082e0c23bb082c23820b0ec282320cb0ee8082e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR16B96I55S10P106 : Quote := Quote.make 16 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR16B96I55S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 235 leaves
def LowPriceR16B96I55S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 40811 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc02f02ea8002e0c082e0c0e03bbb00ec202c3b802e02c20bb0820bc20ba082c20b820b082ec20b082e082c20bbbc20b202c820f2cba80f0c20f020b808ee830c20b8082eec20b082e082c20bb082c20b820b08ee08c20b820bc230e0cbb0c82c820b2e830382e0382f08c23832c32820f09eeeee⟩

def LowPriceR16B96I55S11P106 : Quote := Quote.make 16 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR16B96I55S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 282 leaves
def LowPriceR16B96I55S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 26959 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea8002ec0b083082ee038082ec203b0380b082ee00b83082ec20b082e082c20bbbb0830ec20b80b02e082c20bb03c3a082c20b820b082ec0b208cbbc32082cba8080ee023823f020b8082ec3082e0282f082c20b820b082ee808e03b082c0a0b820b082eec20b082e082c23b0c832e0c3820bc20bb0c832e820f0c382e082f0c82c282309eeeee⟩

def LowPriceR16B96I55S12P106 : Quote := Quote.make 16 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR16B96I55S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 360 leaves
def LowPriceR16B96I55S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4523 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f2a802e03823f02c0b0802ee80e00bb082c202f080ee80e03b082c20b820b0380eeeec202c20bb0c820b082ee08302ec30e02c0bb820b082e0c283082ef082c20b820b082eec3202c3b0832e082c20b820b082ec320cbbb02c820b2082cbc0ba8082e082f0380ec20b0382e082c20bb8208f0c20b80eee08c08e0b823f0c23830ec20b0a0c3b80e0b0c82ec20b0e082f0c82e820b082e0c3b082c23832ec20b20cb0e82308e08f08c836eeee⟩

def LowPriceR16B96I55S14P106 : Quote := Quote.make 16 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR16B96I55S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 192 leaves
def LowPriceR16B96I55S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 98811 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea8003c3080b02ee038080eec20c3b082e0c20b820b082ec320cbbba80203b020b8082ec20b082e0c2830ef0c832e8082e020bb082c20b820b0eee8082f080ec3082e082f082c3820b0ee80e0282f080ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR16B96I55S7P106 : Quote := Quote.make 16 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR16B96I55S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 231 leaves
def LowPriceR16B96I56S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 136279 10000, Fr.frac 1 256, Fr.frac 124167671 134217728,
    0xe00e0203bbba80030380ee83020b8082eee802f0c02f0c20b80b03830eee80e02802ef080ec30c0ba082c0a0c0bbb8302e02c0e0c3bb03830ec3082e082c0e0c3bb83082e082c0e0c0bbb038302ec0b082e082c0e0c3bb80b080ee080ec30e0c20bbb03871ec0b082e09c1e7b9eeeeeeee⟩

def LowPriceR16B96I56S0P106 : Quote := Quote.make 16 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR16B96I56S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 232 leaves
def LowPriceR16B96I56S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 57407 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea8000bb0c200bb80b00bc20c3ba0380ec20b080ee082c30e0c3bbbc202c3b02e0832c20b830e0c832f082ec20bba800e8082ec02e023b082c30e0c3b820b082ee03820bc20b082e08c23bb0c82c20b820b0ec2820b20cb0ee8082e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR16B96I56S10P106 : Quote := Quote.make 16 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR16B96I56S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 241 leaves
def LowPriceR16B96I56S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 10291 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc02f032ea8002e0082e0c0e03bbb080ec202c0bb802e02c20bb0820bc20ba082c20b820b080eec20b082e0c832c20bbbc20b202c820f2cba80f00f020b80ee830c20b8082eec20b0382e082c20bb0c82c20b820b082ee08c20b820bc230e0cbb0c82c820b2e830382e0382f08c23830ec32820f09eeeee⟩

def LowPriceR16B96I56S11P106 : Quote := Quote.make 16 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR16B96I56S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 288 leaves
def LowPriceR16B96I56S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 27001 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea800ec0b0283082ee038082ec203b0c0b80b082ee0383082ec20b082e082c20bbbb080f0ec20cb80b02e082c20bb080bc3a082c20b820b082ec20b2082cbbc0b2082cba8082e0383f020b8082ec3082e0282f082c20b820b082ee80e03b082c0a0b820b082eec20b082e082c23b08c832e0c3820bc20bb08c832e820f0c382e082f0c82c282309eeeee⟩

def LowPriceR16B96I56S12P106 : Quote := Quote.make 16 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR16B96I56S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 374 leaves
def LowPriceR16B96I56S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4471 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f2a802e03823f02c0b0802ee80e00bb082c202f080ee80e03b082c20b820b0380eeeec0e082c20bb0c2820b082ee038302ec30e082c20bb820b082e0c283082ef082c20b820b082eec30e082c0bb0832e082c20b820b082ec30e0c3bbb02c820b2082c3bc20ba8082e082f0380ec20b0382e082c20bb8208f0c2382ee08c08e0b823f0c23830ec20b0a0c3b820b0c382ec20b08e082f0c82e820b082e0c3b082c23832ec20b20cb08e82308e08f08c2836eeee⟩

def LowPriceR16B96I56S14P106 : Quote := Quote.make 16 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR16B96I56S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 200 leaves
def LowPriceR16B96I56S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 10163 1000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c3080b02ee038080eec20c3b082e0c20b820b082ec320cbbba80203b020b8082ec20b082e0c2830ef0c832e8082e0c20bb0c382c20b820b08eee8082f080ec3082e0280ef082c3820b0ee80e0282f0380ec320cb80e03b0c38309eeeeeee⟩

def LowPriceR16B96I56S7P106 : Quote := Quote.make 16 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR16B96I56S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 255 leaves
def LowPriceR16B96I57S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 141439 10000, Fr.frac 1 256, Fr.frac 247801669 268435456,
    0xe00e0203bbba80030380ee83020b8082eee802f02c202f0c203b80b03830eee80e02802ef080ec0b0c20ba082c303a0c20bbb8302e02c0e0c0bbb038302ec0b080ee082c30e0c0bbb80b082e080ec0e0c20bbb038302ec0b082e080ec30e0c0bbb80b080ee080ec30e02c20bbb0c38709ec0b082e09c71e7b9eeeeeeee⟩

def LowPriceR16B96I57S0P106 : Quote := Quote.make 16 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR16B96I57S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 236 leaves
def LowPriceR16B96I57S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 14569 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea8000bb0c200bb80b00bc20c3ba080ec20b080ee082c30e0c3bbbc202c3b02e0830ec20b80b0e0c832f082ec20bba800e8082ec02e023b082c30e0c3b820b082ee03820bc20b082e08c23bb0c82c20b820b08ec2820b0e0cb08ee8082e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR16B96I57S10P106 : Quote := Quote.make 16 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR16B96I57S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 248 leaves
def LowPriceR16B96I57S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 20753 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc02f032ea8002e0082e0c0e03bbb080ec202c0bb802e0c20bb0820bc20cba082c20b820b0380eec20cb082e0c3830ec20bbbc20cb2082c82082f2c3ba83030380ee83020b8082eec20b0382e082c20bb0c82c20b820b082ee08c20b820bc20b0e0cbb0c832c820b2e830382e0382f082c23830ec32820f09eeeee⟩

def LowPriceR16B96I57S11P106 : Quote := Quote.make 16 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR16B96I57S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 290 leaves
def LowPriceR16B96I57S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 27029 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea800ec0b0283082ee038082ec20b0c0b80b082ee0383082ec20b082e082c20bbbb080f02ec20cb820b082e082c20bb0820bc3a082c20b820b082ec20b0e082c3bbc0b2082cba8082e0383f020b808ec3082e0282f082c20b820b082ee80e0b082c0a0b823082eec20b082e082c20bb082c832e08c3820bc20bb08c832e8230382e08f0c82c282309eeeee⟩

def LowPriceR16B96I57S12P106 : Quote := Quote.make 16 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR16B96I57S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 388 leaves
def LowPriceR16B96I57S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 8831 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f2a802e03823f02c0b0802ee80e03b082c202f080ee80e03b082c20b820b082eeec0e082c20bb02c2820b082ee038302ec302e082c20bb820b082e0c283082ef082c20b820b082eec0b0e082c20bb0c80b0ee082c20b820b082ec20b0e082c3bbb02c3820b0a082c3bc20ba808e082f0380ec20b082e082c20bb820f0c2382ee08c08e0b823f0c23830ec20b0a0c23b820b0c382ec20b082e082f0c3832e820b082e0c3b082c23832ec20b0e08cb082e82308e08f08c2836eeee⟩

def LowPriceR16B96I57S14P106 : Quote := Quote.make 16 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR16B96I57S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 203 leaves
def LowPriceR16B96I57S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 104607 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c3080b02ee038080eec20c3b082e0c20b820b082ec320cbbba80203b020b8082ec20b082e0c2830ef0c832e8082e0c20bb0c3830ec20b820b082eee8082f080ec3082e0280ef082c3820b0ee80e0282f0380ec320cb80e03b0c38309eeeeeee⟩

def LowPriceR16B96I57S7P106 : Quote := Quote.make 16 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR16B96I57S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
