module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 313 leaves
def LowPriceR13B96I48S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10293 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02cba8300e8020b8080eeec200bb03820b082ee082c20c0bb820b02c20ba082c30a0c20bbbc30e082c20bb0c3820b02ee082c20b820b082ec20b082e082c20bbbb020bc3820cb0e0c832c23bc0ba800e03b830382ee00e0b80a0bf082c3082e0c23b820b0c382ec20b0a082c20bb082c23a0c3832c320bb820b082e0c23b082c20b8230eec320b0e0c82f082e820f082e082f082c3831eeeee⟩

def LowPriceR13B96I48S12P105 : Quote := Quote.make 13 (Fr.nat 1) (Fr.frac 49 47) LowPriceR13B96I48S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 365 leaves
def LowPriceR13B96I48S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7837 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb032c0ba808080eee0082e020bb808e08ff0802ec2082f080b02ee80b080ee082c3082e0c20bbb0c0b820b082ec20b0a082c20bb820b03830ee082c30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeeec202c3b082e0830ec20b820b0ca082c20bbc0b2082c3bb0820bca82082f0c20b83082ee08c20b8308ef082c30e03b820b082ec30e0c3b0c382e082c20bb82308e082f08c2382ee082c30e0b823f082c20b820b0ec320b8320b082ec2328230e08f09eeee⟩

def LowPriceR13B96I48S14P105 : Quote := Quote.make 13 (Fr.nat 1) (Fr.frac 49 47) LowPriceR13B96I48S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 322 leaves
def LowPriceR13B96I49S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 20687 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02cba8300e8020b8080eeec200bb03820b082ee082c0e0c0bb820b02c20ba082c30a0c20bbbc302e082c20bb02c3820b082ee082c20b820b082ec20b082e082c20bbbb020bc0b8320cb02e0c832c20bbc20ba800e03b830382ee00e0b820bf082c3082e0c23b820b0382ec20b0a082c20bb082c20ba0c3830ec320bb820b082e0c23b082c20b8230eec320b0e0c82f082e820f082e082f082c3831eeeee⟩

def LowPriceR13B96I49S12P105 : Quote := Quote.make 13 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR13B96I49S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 385 leaves
def LowPriceR13B96I49S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3891 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc0bb00f0ec0ba808080eee0082e020bb808e0ff0802ec2080ef080b02ee80b080ee082c3082e0c20bbb0c20b820b082ec20b0c3a080ec20c3bb820b03830ee082c30e0c3bb0c3830ec30e0c3b83082e0c3b0c3830eeeec202c0bb0832e0830ec20b8320cb0ca0c832c20bbc20b0e082c3bb0820bca82082f0c20b8308ee08c20b808ef082c30e03b820b082ec30e0c3b0c3832e082c20bb82308e082f08c2382ee082c30e0b823f082c20b820b08ec320b8320b082ec20f28230e08f09eeee⟩

def LowPriceR13B96I49S14P105 : Quote := Quote.make 13 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR13B96I49S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 336 leaves
def LowPriceR13B96I50S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 20777 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02cba8300e800b8080eeec200bb0c3820b0832ee02c0e0c0bb820b02c20ba082c30a0c20bbbc302e082c20bb02c0b820b082ee082c20b820b0c3832ec20b082e082c20bbbb0820bc0b83202cb082e082c3820b0ec20bbc20cba800e03b80382ee00e0b823f082c3082e0c23b820b0382ec20b0a082c20bb082c20ba0c3830ec320bb823082e0c23b082c20b8230eec320cb08e08c82f082e820f082e082f082c3831eeeee⟩

def LowPriceR13B96I50S12P105 : Quote := Quote.make 13 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR13B96I50S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 398 leaves
def LowPriceR13B96I50S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3861 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc0bb00f02ec0ba808082ee0082e020bb808e0bf0802ec2080ef080b02ee80b080ee082c02e0c20bbb0c20b820b082ec20b0c3a0830ec20c3bb820b0380ee082c30e0c3bb0c38302ec30e082c3b83082e0c23b082c38230eeeec2082c0bb0832e0c80b0ec20cb8320c3b0c3a0c3832c20bbc20b0e082c3bb0820bca82082f0c20b8308ee0c20b808ef082c0e0b820b082ec30e0c3b0c3832e082c20bb8308e082f08c2382ee082c30e0b823f0c82c20b820b08ec2320cb8230e0b082ec20f28230e08f09eeee⟩

def LowPriceR13B96I50S14P105 : Quote := Quote.make 13 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR13B96I50S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 346 leaves
def LowPriceR13B96I51S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4171 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02cba8300e800b8082eec200bb0c0b8203b0830eee02c0e0c0bb820b0c20ba082c30a0c20bbbc302e082c20bb082c0b820b082ee082c20c3b820b0c3830eec20cb082e0c82c20bbbb0820bc0b832082c3b082e082c3820b0ec20bbc20cba800e03b8082ee00e0b823f082c3082e0c3b820b0382ec20b0a082c20bb082c20ba0c23830ec320bb823082e0c23b082c20b82308eec320cb08e08c832f082e820f082e082f082c3831eeeee⟩

def LowPriceR13B96I51S12P105 : Quote := Quote.make 13 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR13B96I51S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 416 leaves
def LowPriceR13B96I51S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1531 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc03bb002f02ec0ba808082ee0082e023b808e0bf0802ec2080ef080b082ee83080ee082c02e0c20bbb0c20b820b082ec20b0c3a0830ec30a0c3bb820b0380ee082c0e03bb0c383082ec0b02e082c20bb83082e0c23b082c20b820b08eeeec2082c20bb080b2e0c3820b02ec20c3b830a0c3b0c3a0c3830ec20bbc20b0e082c23bb0820bca8208f0c20b80ee0c20b808ef082c0e0b820b082ec30e0c3b0c3830ee082c20bb8308e082f08c2382ee082c30e0b823f0c82c20b820b082ec2320cb8230e0b082ec20f28230e08f09eeee⟩

def LowPriceR13B96I51S14P105 : Quote := Quote.make 13 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR13B96I51S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 320 leaves
def LowPriceR13B96I52S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 30481 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec02c0bba80c3083082ee08203bc20b0c0b80b082ee0380ec20b080ee082c0e03bbbb0820c0bbc202c3b820b082e080ec20bb082c2820b0ee0c3830ec320c3b830e0c3b0c3832ec20b0e082c3bbc0b20c820bcba80e03823f0380ec0a0b082c0e0ba082c30a0c23bb80e0b082c0e0b823082eec30e0b082e082c20bb082c38232e0c82c32820b08ef082c832e820f0c382e0382f0c382c20b820f09eeeee⟩

def LowPriceR13B96I52S11P105 : Quote := Quote.make 13 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR13B96I52S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 358 leaves
def LowPriceR13B96I52S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 523 250, Fr.frac 80153899 268435456, Fr.nat 0,
    0x302ec02cba8300e800b8082eec200bb0c0b8203b0830eee02c0e0c0bb820b0c20ba082c0a0c20bbbc302e082c20bb082c20b820b082ee082c20c3b820b0c3830eec320c3b082e0c3832c20bbbb0820cbc0b80b0e082c3b082e082c3820b0ec20bbc20cba800e03b8082ee00e0b823f082c3082e03b820b0382ec20b0a082c20bb082c20ba0c23830ec30a0cbb823082e0c23b082c20b82308eec230e0cb082e08c832f082e820f082e082f082c3831eeeee⟩

def LowPriceR13B96I52S12P105 : Quote := Quote.make 13 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR13B96I52S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 431 leaves
def LowPriceR13B96I52S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3791 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc03bb002f02ec0cba808082ee0082e023b808e3f0802ec2080ef080b082ee83080ee082c0e020bbb0c20b820b082ec20b0c3a0830ec30a0c0bbb820b080ee082c0e03bb0c383082ec20b082e082c20bb83082e0c23b082c20b820b082eeeec30e082c20bb080b0ee0c3820b082ec320c3b820b0a082c3b082c3a082c3830ec320bbc20b082e0c82c20bbb0820bca820f0c2380ee020b80ef082c0e0b820b082ec30e03b0c3830ee082c20bb8308e082f08c2382ee08c30e0b823f0c382c20b820b082ec20b20cb8230e0b082ec20f28230e08f09eeee⟩

def LowPriceR13B96I52S14P105 : Quote := Quote.make 13 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR13B96I52S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 299 leaves
def LowPriceR13B96I53S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 20739 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c0cbba8002e002e0203bbb020bc202c0bb802e0c20bb082c30e8203b0830eee02c203b820b0380eec30e0c3b0c3830ee0c20b830ec30e0c3bbbc202c3b0e0832c3820b0a082c3bc0bba803f030380ee8020b8082eec20b0380ee082c20bb0c3830ec320cb820b082ee0c20b820bc20b08e0c3bb082c8232c38320b2e830380ee0382f082c20b830ec20f0e80e08f0c836eeeee⟩

def LowPriceR13B96I53S10P105 : Quote := Quote.make 13 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR13B96I53S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 323 leaves
def LowPriceR13B96I53S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 30767 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec00ec0bba80c3083082ee080ec20b00b80b082ee0380ec20b080ee082c0e03bbbb0820c0bbc202c3b820b082e080ec20cbb082c2820b02ee0c3830ec30e0c3b830e0c3b0c3830eec20b082e082c23bbc0b20c820bcba80e03823f0380ec0e082f082c0e0b820f082ee80e0b082c0e0b823082eec30e0cb0c82e082c20bb082c38232e08c3820bc320bb082c832e820f0c382e0382f0c382c32820f09eeeee⟩

def LowPriceR13B96I53S11P105 : Quote := Quote.make 13 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR13B96I53S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 348 leaves
def LowPriceR13B96I53S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1311 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0x302ec02c3ba8300e8028082eec200bb0c0b8203b0830eee02c203b82082f0c20b83082eec3082e082c20bb082c20b820b082ee082c0e0c3b820b0c3830eec30e0c3b0832e0c3830ec20bbbb0820cbc0b820b0e082c3b082e082c3820b0ec20bbc20cba8020b8082ee00e0b823f082c08e03b820b0382ec2082f082e0c23830ef082c20b820f08ee823082e0c23b082c20b82308eec20b0e0cb082e083c3b082e820f082e082f082c2831eeeee⟩

def LowPriceR13B96I53S12P105 : Quote := Quote.make 13 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR13B96I53S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 441 leaves
def LowPriceR13B96I53S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3751 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc00bbb002f02ec0cba808082ee0082e03b80e3f0802ec20c0bb03820b082ee83080ee082c0e03bb0c20b820b082ec30e03830ef0c0b8202f082ee820b080ee082c0e03bb0c383082ec20b082e082c20bb83082e0c23b082c20b820b082eeeec30e082c20bb0c820b0ee02c3820b082ec30e082c3b82082f082e082c20b8230ef082c3820f0eec20cb082e0c832c20bbb0c820cbc3a820f0380ee020b80ef082c20b823082ec30e03b0c3830ee082c20bb830e082f08c2382ee08c0e0b823f0c3832c20b820b082ec208f08e8230e0b082ec20b28230e08f0c9eeee⟩

def LowPriceR13B96I53S14P105 : Quote := Quote.make 13 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR13B96I53S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 251 leaves
def LowPriceR13B96I53S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 17181 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3bba80003bc03b0820b02ee0c203b830c20ba0c0e03bbc30e082c20bb082e082c20b82082f082ec320cbbba80c02e020bb0c0e03b830380eec20b0e082c3b0ca0c3830ec20bb830382e0c20bb0c82c3820b0eee80e080ef0380ec3082e0380ef082c3820f0ee83082e0280ef0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR13B96I53S7P105 : Quote := Quote.make 13 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR13B96I53S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 290 leaves
def LowPriceR13B96I54S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 45923 5000, Fr.frac 1 256, Fr.frac 126385839 134217728,
    0xa80002e0c00ee0c0e00bbbba8030c0c20ba00e03bb80b0c0e03b830380eeee8080ef02c2082f0c0e03b820f03830eee80e028082ef0380ec0b080ee082c30e0c0bbb83082e080bc0e0c0bbb038302ec0b082e080ec0e0c0bbb80b080ee080ec30e02c20bbb0c38302ec0b082e080ec0e0c3bb820b080ee03830ec302e02c20bbb0c3871ec0b082e09c0e7b9eeeeeeee⟩

def LowPriceR13B96I54S0P105 : Quote := Quote.make 13 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR13B96I54S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 318 leaves
def LowPriceR13B96I54S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 42103 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec0cbba8002e002e0203bbb020bc202c20bb802e0c20bb082c30e820c3b0c830eee02c203b820b0380eec30e0c20bb0c3820b0ee0c20b83082ec20b0e0c3bbbc202c3b0e0c832c0b820b0a082c3bc20bba803f030380ee8020b8082eec20b0380ee082c20bb0c3830ec30e0cb830e0b082ee0c20b820bc20b082e0c3bb082c8232c38320b0ee830380ee0382f082c20b830ec20f0e80e0f0c836eeeee⟩

def LowPriceR13B96I54S10P105 : Quote := Quote.make 13 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR13B96I54S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 330 leaves
def LowPriceR13B96I54S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 15523 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec00ec0bba80c083082ee080ec20b00b83082ee0380ec20b080ee082c0e03bbbb0820c0bbc202c0bb820b082e080ec20c3bb082c2820b082ee0c3830ec30e0c3b830e0c3b0c3830eec20b082e082c20bbbc20b20c820bcba80e03823f0380ec0e082f082c0e0b820f082ee80e0b082c0e0b823082eec30e0c3b0c82e082c20bb082c38230ee08c23820bc320bb082c832e820f0c382e0382f08c382c32820f09eeeee⟩

def LowPriceR13B96I54S11P105 : Quote := Quote.make 13 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR13B96I54S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 356 leaves
def LowPriceR13B96I54S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1051 500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x302ec032c0bba8300e8028082eec200bb0c0b8203b08302eee02c203b82082f0c20b83082eec3082e082c20bb082c20b820b082ee082c0e0c3b820b0c3830eec30e0c3b0c832e0c3830ec320bbbb0820cbc20b820b0e082c20bb082e082c20b820b08ec20bbc20cba8020b8082ee020b823f082c0e03b820b0382ec2082f082e0c23830ef082c20b820f08ee83082e0c23b082c20b82308eec20b0e0cb082e083c3b082e820f082e082f082c2831eeeee⟩

def LowPriceR13B96I54S12P105 : Quote := Quote.make 13 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR13B96I54S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 454 leaves
def LowPriceR13B96I54S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3707 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc00bbb002f02ec02cba80802ee0082e03b80e3f0802ec20c0bb03820b080eee83082e02c0e03bb0c20b80b082ec30e0380ef0c0b8202f082ee820b082e082c0e0bb0c383082ec20b082e082c20bb83082e0c3b082c20b820b082eeeec302e0830ec20cbb0c820b02ee02c0b820b082ec0b0e082c20bb82082f082e082c20b820b08ef082c20b820f08eec320cb082e0c3832c20bbb0c8320cbc3a820f0380ee020b80ef082c20b823082ec30e0b0c3830ee082c20bb80e082f08c2382ee08c0e0b823f0c3832c320b820b082ec3208f08e8230e0b082ec320b0e8230e08f0c9eeee⟩

def LowPriceR13B96I54S14P105 : Quote := Quote.make 13 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR13B96I54S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 268 leaves
def LowPriceR13B96I54S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 3531 500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba80003bc03b0820b02ee0c203b830c20ba0c0e03bbc30e082c20bb0832e082c20b830e082f082ec320cbbba80c02e020bb0c30e0c3b820b0c380eec20b082e082c3b0ca08c3830ec20bb830380ee0c20bb0c832c23820b0eee80e080ef038082ec3082e0380ef082c3820f0ee83082e0280ef0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR13B96I54S7P105 : Quote := Quote.make 13 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR13B96I54S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 304 leaves
def LowPriceR13B96I55S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 95377 10000, Fr.frac 1 256, Fr.frac 252367287 268435456,
    0xa80002e0c00ee0c0e00bbbba8030c0c20ba00e03bb80b0c0e03b830380eeee8082f02c2082f0c0e03b820f0c3830eee80e028082ef0380ec0b0280ee080ec30e0c20bbb83082e082c0e0c0bbb038302ec20b080ee080ec30e0c0bbb80b080ee080ec30e02c20bbb0c383082ec0b080ee080ec30e0c0bbb820b0830ee03830ec302e02c203bbb0c38709ec0b080ee09c30e7b9eeeeeeee⟩

def LowPriceR13B96I55S0P105 : Quote := Quote.make 13 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR13B96I55S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 325 leaves
def LowPriceR13B96I55S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2672 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec0cbba800e002e020bbb020bc202c20bb80e0c20bb082c30e8203b0c3830eee02c203b820b0380eec30e0c20bb02c3820b0ee0c20b83082ec20b0e082c3bbbc2082c3b0e0c830ec20b820cb0a082c3bc20bba80f030380ee8020b8082eec20b0380ee082c20bb0c23830ec30e0cb830e0b082ee08c20b820bc20b082e08c3bb082c3820b2c38320b0ee80380ee0382f082c20b830ec20f0e80e0f0c836eeeee⟩

def LowPriceR13B96I55S10P105 : Quote := Quote.make 13 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR13B96I55S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 337 leaves
def LowPriceR13B96I55S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 31319 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec030ec0bba80c08082ee080ec20b00b83082ee0380ec20b080ee082c0e03bbbb080a02c0bbc2082c0bb820b082e080ec20c3bb082c2820b082ee0c3830ec30e0c3b830e0c3b0c3830eec320cb082e0c82c20bbbc20b20c820bcba80e082f080ec0e082f082c0e0b820f082ee820b082c0e0b823082eec30e0c3b0c3832e082c20bb082c23820b0ee08c23820bc320bb082c8232e820f0c2382e0382f08c382c3282309eeeee⟩

def LowPriceR13B96I55S11P105 : Quote := Quote.make 13 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR13B96I55S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 378 leaves
def LowPriceR13B96I55S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 21053 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300eec032c0bba800e8028082eec200bb0c0b8203b080b02eee02c203b82082f0c20b83082eec3082e082c20bb082c20b820c3b0832ee082c0e0c3b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbb08202c3bc20cb820b02e082c20bb0832e082c20b820b082ec320cbbc320cba8020b8082ee020b80ef082c0e03b820b0382ec2082f0382e0c20b830ef0c82c20b820f082ee83082e023b082c20b82308eec20b0e0c3b082e083c23b082e820f082e08f082c28309eeeee⟩

def LowPriceR13B96I55S12P105 : Quote := Quote.make 13 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR13B96I55S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 469 leaves
def LowPriceR13B96I55S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7317 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc00bbb002f02ec02cba80802ee00e03b80a3f0802ec20c0bb03820b080eee83082e02c0e03bb0c20b80b082ec30e0380ef02c0b82082f082ee820b082e082c20bb0c38302ec20b082e082c20bb8308e0c3b082c20b820b082eeeec0b02e0830ec20c3bb02c3820b082ee082c20b820b082ec20b02e082c20bb82082f082e082c20b820b082ef082c20b8208f082eec3202c3b082e082c3830ec20bbb03c8320cbc3a8230382e02382f082c20b83082ec0e0b0c23830ee082c20bb80e08f08c2382ee08c0e0b82f08c3830ec320b820b082ec32082f082e82308e0b0c82ec320b0e82308e08f0c9eeee⟩

def LowPriceR13B96I55S14P105 : Quote := Quote.make 13 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR13B96I55S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 284 leaves
def LowPriceR13B96I55S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 72617 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba80003bc03b0820b02ee0c203b830c20ba0c0e020bbbc30e082c20bb0832e082c20b830e082f082ec320cbbba80c02e020bb02c3082e0c20bb820b0c3830eec20b082e082c23b0ca082c38230ec20bb820b0380ee08c20bb0c3832c23820b0eee80e080ef00b8082ec3082e0380ef082c3820f0ee83082e0280ef0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR13B96I55S7P105 : Quote := Quote.make 13 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR13B96I55S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
