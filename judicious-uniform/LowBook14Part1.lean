module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 327 leaves
def LowPriceR13B96I56S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 12371 1250, Fr.frac 1 256, Fr.frac 251942851 268435456,
    0xa80002e0c00ee0c0e00bbbba8030c0c20ba00a03bb80b0c0e03b830380eeee8082f082c0e082f02c0e03b8203b0c38302eee802e028082ef03802ec20b03c20ba080ec302e0c20bbb83082e082c0e0c20bbb0c383082ec20b0380ee080ec30e0c20bbb820b080ee080ec302e02c20bbb0c383082ec20b080ee0830ec30e0c20bbb820b03830ee03830ec302e082c203bbb0c38709ec20b080ee09c71e7b9eeeeeeee⟩

def LowPriceR13B96I56S0P105 : Quote := Quote.make 13 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR13B96I56S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 341 leaves
def LowPriceR13B96I56S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 43407 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec02cbba800e00e020bbb020bc0e02c20bb80e0c20bb082c30e8203b0c2830eee0c203b820b0380eec302e0c20bb082c3820b082ee0c20b83082ec20b082e082c3bbbc32082c3b02e0c830ec20b8320cb0a0c832c3bc20bba80f00380ee8020b8082eec20b0380ee082c20bb0c20b830ec230e0c3b830e0b0c82ee08c20b820bc20b082e08c3bb082c3820b2c38320cb0ee80380ee0382f082c20b8308ec20f0e80e0f0c836eeeee⟩

def LowPriceR13B96I56S10P105 : Quote := Quote.make 13 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR13B96I56S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 346 leaves
def LowPriceR13B96I56S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 31583 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0302ec0bba80c08082ee080ec0b00b83082ee080ec20b080ee082c0e03bbbb080a02c20bbc32082c0bb820b082e080ec30e0c3bb082c2820cb082ee0c3830ec30e082c3b830e0c3b082c3830eec320cb082e0c832c20bbbc20cb20c820bcba80e082f082c0e082f082c0e0b820b082ee820b082c0a0b823082eec30e0c3b0c3832e082c20bb082c20b820b0ee08c23820bc320bb082c8232e8230c2382e0382f08c382c3282309eeeee⟩

def LowPriceR13B96I56S11P105 : Quote := Quote.make 13 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR13B96I56S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 382 leaves
def LowPriceR13B96I56S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2107 1000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300eec030ec0bba8028028082eec200bb0c0b8203b0380b02eee0c203b82082f0c0b83082eec3082e082c20bb082c20b820c3b0830eee082c0e03b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb083202c3bc20cb820b082e082c20bb0c832e0c832c20b820b082ec320cbbc32083cba8020b8082ee020b80ef082c0a03b823082ec20b0382e0c2830ef0c382c20b820b082ee83082e03b082c20b82308eec20b08e08c3b082e0c83c23b082e820f082e08f082c28309eeeee⟩

def LowPriceR13B96I56S12P105 : Quote := Quote.make 13 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR13B96I56S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 469 leaves
def LowPriceR13B96I56S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7217 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c00bbb002f02ec02cba80802ee00e03b80a3f0802ec20c0bb03820b080eee83082e0c0e03bb0c20b83082ec30e0280ef02c0b820b082ee820b082e082c20bb0c3830ec20b0a082c20bb830e0c3b082c20b823082eeeec0b02e0830ec20c3bb02c3820cb082ee082c20b820b082ec20b082e082c20bb820b082e082c2820b082ef082c20b820b082eec0b0e082c3b082e082c38230ec320bbb03c820b2082cbc0ba830382e02382f08c20b83082ec0e0b0c3830ee082c20bb80e08f08c2382ee08c0e0b82f08c23830ec30a0b820b082ec32082f082e82308e0b0c82ec320b0e82308e08f0c836eeee⟩

def LowPriceR13B96I56S14P105 : Quote := Quote.make 13 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR13B96I56S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 299 leaves
def LowPriceR13B96I56S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 7473 1000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba80003bc03b0820b02ee0c203b830c20ba0c0a020bbbc30e082c20bb0832e080ec20b830e0c3b0c832ec320cbbba80c02e0203bb02c3082e0c20bb820b0c20b830eec20b0ca082c20bb0ca082c23820b0ec20bb820b0c380ee082c0e0bb0c3832c20b8320b0eee80e080ef020b8082ec23082e0280ef082c3820b0ee83082e0280ef0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR13B96I56S7P105 : Quote := Quote.make 13 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR13B96I56S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 356 leaves
def LowPriceR13B96I57S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 102837 10000, Fr.frac 1 256, Fr.frac 251496843 268435456,
    0xa80002e0c00ee0c0e00bbbba800b0c0c20ba0c03a03bb80b0c0e03b830380eeee802f082c0e082f02c0e0c3b8203b0c383082eee802e0c203bb038302ec20b03c203ba080ec3082e02c20bbb83080ee082c0e0c20bbb0c383082ec20b03830ee03830ec302e02c20bbb820b03830ee03830ec302e02c20bbb0c0b80b082ec20b03830ee03830ec302e02c20bbb820b03830ee03830ec3082e082c203bbb0c0b8709ec20b03830ee079c71e7b9eeeeeeee⟩

def LowPriceR13B96I57S0P105 : Quote := Quote.make 13 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR13B96I57S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 352 leaves
def LowPriceR13B96I57S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1763 400, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec202cbba800e00e020bbb020bc0e02c20bb80e020bb082c30e80e03b0c280b0eee0c20b820b0380eec302e0c20bb082c20b820b082ee0c20b823082ec20b082e082c20bbbbc32082c3b02e0c80b0ec20b8320cb0a0c832c23bc20bba80f0080ee8020b8082eec20b0380ee082c20bb0c20b830ec20b0e0c3b830e0b0c82ee08c20b80a0bc20b082e08c3bb082c3820b0ec382320cb0ee80380ee0282f082c20b8308ec20f0e80e0b0c836eeeee⟩

def LowPriceR13B96I57S10P105 : Quote := Quote.make 13 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR13B96I57S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 365 leaves
def LowPriceR13B96I57S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 15923 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0302ec0cbba80c08082ee080ec0b00b83082ee080ec0b082e082c0e03bbbb080a02c20bbc32082c0bb820b082e080ec30e0c3bb082c28320cb082ee0c38302ec0b02e082c20bb83082e0c3b082c20b8230eec30e0c3b082e0c3832c20bbbc20cb202c8320cbcba80e082f082c0e082f082c0e0b820b082ee820b082c0a0b823082eec30e0c3b0c3830ee082c20bb0c82c20b820b0ee082c23820bc320bb082c8232e8230c2382e0282f08c382c3282309eeeee⟩

def LowPriceR13B96I57S11P105 : Quote := Quote.make 13 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR13B96I57S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 386 leaves
def LowPriceR13B96I57S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 21077 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300eec030ec0bba8028028082eec200bb0c20b8203b0380b082eee0c203b820f0383082eec3082e082c20bb082c20b820c3b0c3830eee082c0e03b820b0380eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0c832082c0bbc20cb820b082e0832c20bb0c832e0c832c20b8320b082ec320cbbc32083cba8020b8082ee020b82f082c0a03b83082ec20b082e0c280ef0c382c320b820b082ee83082e03b082c20b82308eec20b082e08c3b0c82e0c823c23b0c82e820b082e08f082c28309eeeee⟩

def LowPriceR13B96I57S12P105 : Quote := Quote.make 13 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR13B96I57S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 474 leaves
def LowPriceR13B96I57S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7109 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c00bbb002f032ec02cba80802ee00e03b823f0802ec20c0bb0c3820b0830eee83082e0c20bb020b83082ec30e080ef02c20b820b082ee80b082e082c20bb0380ec20b0a082c20bb80e03b082c20b83082eeeec0b02e08302ec202c0bbb02c0b820c3b082ee082c20b820b082ec20b082e082c20bb820b082e082c2820b082ef082c20b820b082eec20b0e082c20bb0c832e082c20b820b0ec320cbbb00bc3820b2082cbc0ba83082e0282f0c20b8308ec0e0b0c380ee082c20bb80e0b0c2382ee08c0a0b82f08c23830ec230a0cb820b082ec30e082f082e82308e0b0c82ec320b0e82308e08f0c836eeee⟩

def LowPriceR13B96I57S14P105 : Quote := Quote.make 13 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR13B96I57S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 307 leaves
def LowPriceR13B96I57S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 76971 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba80003bc03b0820b02ee0c203b80c20ba0c0a020bbbc30e082c20bb0832e080ec20b830e0c3b0c832ec320cbbba80c02e0203bb02c3082e0c20bb820b0c20b8308eec20b0ca082c20bb0ca082c20b820b0ec20bb820b0c3830ee082c0e03bb08c3830ec20b8320cb08eee82080ef020b8082ec20b082e0c280ef082c3820b0ee83082e0c20bb0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR13B96I57S7P105 : Quote := Quote.make 13 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR13B96I57S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 368 leaves
def LowPriceR13B96I58S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 4281 400, Fr.frac 1 256, Fr.frac 31378447 33554432,
    0xa80002e0c02e0c0e00bbbba800b0c0c203ba0c03a03bb80b0c0e03b830380eeee802f082c0e080ef082c30e0c3b8203b0c20b83082eee802e0c203bb038302ec20b082c0e0c3ba0380ec30c3a082c203bbb83080ee082c30e0c20bbb0c0b83082ec20b0c3830ee03830ec3082e082c20bbb820b03830ee03830ec302e02c203bbb0c20b820b082ec20b03830ee03830ec3082e082c20bbb820b03830ee0c38302ec3082e082c203bbb0c20b9c20b03830ee79eeeeeeee⟩

def LowPriceR13B96I58S0P105 : Quote := Quote.make 13 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR13B96I58S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 364 leaves
def LowPriceR13B96I58S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 11189 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0xef002f2ea800e00e020bbb00bc0e02c20bb80e020bb082c30e8203b0c280b02eee0c20b80b0380eec302e0c20bb082c20b820b082ee0c20b820b082ec20b082e082c20bbbbc32082c0bb02e0c3820b0ec20b8320cb0a0c832c20bbc20bba830080ee8020b8082eec20b0380ee082c20bb0c20b8308ec20b08e08c3b830e0c3b0c382ee08c20b80a0bc20b082e08c23bb0c82c3820b0ec2382320cb0ee80380ee0282f082c20b82308ec20f0e80e0b0c836eeeee⟩

def LowPriceR13B96I58S10P105 : Quote := Quote.make 13 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR13B96I58S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 377 leaves
def LowPriceR13B96I58S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 2006 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0302ef00f2ea8008082ee02c0b0383082ee080ec0b082e082c0e03bbbb080a02c20bbc30e082c20bb820b082e080ec30e0c3bb082c328320c3b082ee0c38302ec20b082e082c20bb83082e0c23b082c20b820b08eec30e082c3b082e0c3830ec20bbbc20cb2082c8320cbcba82082f082c0e082f082c0e0b820b082ee820b082c0a0b823082eec30e0c3b0c3830ee082c20bb0c82c20b820b08ee082c23820bc230e0bb082c8232e8230c2382e0282f08c382c3282309eeeee⟩

def LowPriceR13B96I58S11P105 : Quote := Quote.make 13 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR13B96I58S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 399 leaves
def LowPriceR13B96I58S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2107 1000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300eec00b0ef02ea802802802eec200bb0c20b8203b0380b082eee0c203b820f038302eec3082e02c20bb082c20b820c3b0c3830eee082c203b820b0380eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0c3830a082c20bbc202cb820b082e0c830ec20bb02c820b2e0c3830ec20b8320cb082ec20b208cbbc0b2083cba8020b8082ee020b82f0c20b83082ec20b082e0c280ef0c382c30e0b820b082ee83082e03b082c20b823082eec20b082e082c3b0c82e0c823c23b0c82e820b0382e08f082c28309eeeee⟩

def LowPriceR13B96I58S12P105 : Quote := Quote.make 13 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR13B96I58S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 485 leaves
def LowPriceR13B96I58S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1399 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2c00bbb002f030eec02f0ea80802ee00e0b823f080ec20c0bb0c0b820b0830eee8082e0c20bb00b83082ec0e080ef02c20b820b082ee83082e0c20bb0380ec20b0a082c20bb80e03b08c20b83082eeeec0b082e08302ec30e02c0bbb082c0b8202c3b082ee082c20b820b082ec20b082e082c20bb820b0382e082c2820b082ef082c20b820b082eec20b082e082c20bb0c830ee082c20b820b082ec30e0cbbb0820bc3820b2082cbc20ba83082e0282f0c20b808ec20b0c380ee082c20bb820b0c2382ee08c0a0b82f08c23830ec230a0c3b820b082ec230e082f082e82308e0b08c82ec2320cb0e82308e08f0c836eeee⟩

def LowPriceR13B96I58S14P105 : Quote := Quote.make 13 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR13B96I58S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 317 leaves
def LowPriceR13B96I58S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 1587 200, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea80003bc03b0c820b082ee0c203b80c20ba0c0a020bbbc30e082c20bb0832e080ec20b830e0c3b0c832ec320cbbba80c02e0203bb02c3082e0c20bb820b0c20b83082eec20b0ca082c20bb0ca082c20b820b08ec20bb820b0c23830ee082c30e03bb082c3830ec20b830e0cb08eee82080ef020b8082ec20b0382e0c2830ef082c3820b0ee83082e0c20bb03830ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR13B96I58S7P105 : Quote := Quote.make 13 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR13B96I58S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 406 leaves
def LowPriceR13B96I59S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 22313 2000, Fr.frac 1 256, Fr.frac 250533183 268435456,
    0xa80002e002e0c0e020bbbba800b0c0f0c203b830380eee80b0c0e03b80b03830eeee802f082c0e0c0bb082c302e0c20bb80e03b0c20b80b080eeee802e0c203bb0383082ec30e03830ef082c0e0c3b80e082f0c383082eee80b080ee082c30e0c20bbb0c20b80b082ec203b0c38302ee03830ec0b082e082c203bbb820b03830ee03830ec3082e082c203bbb0c20b820b080eec203b0c38302ee0c38302ec0b082e082c203bbb8203b0c38302ee0c38302ec0b082e082c20c3bbb02c20b9c203b0c3830ee79eeeeeeee⟩

def LowPriceR13B96I59S0P105 : Quote := Quote.make 13 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR13B96I59S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 369 leaves
def LowPriceR13B96I59S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 5681 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0xef002f0eea800e00e020bbb00ec0e02c20bb80e020bb038203bc302e080bc20bba0c20b80b0380eec302e0c20bb082c20b820b082ee0c20b820b082ec20b082e082c20bbbbc32082c0bb02e0c3820b0ec20b82082f0e08c832f082ec20bba830082e8028082eec20b0380ee082c0e0bb08c20b83082ec20b082e082c3b830e0c3b0c3832ee08c20b8308ec20b082e08c23bb0c832c23820b0ec282320cb0ee80380ee0282f082c30e82308ec20b0e80e0b0c836eeeee⟩

def LowPriceR13B96I59S10P105 : Quote := Quote.make 13 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR13B96I59S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 389 leaves
def LowPriceR13B96I59S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6467 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0302ef00f2ea8008082ee02c0b0383082ee082c3082e082c203bbbb0380f082ec30e082c20bb820b082e080ec30e0c0bbb0c3830e02c3bc320c3ba0c38302ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b0e082c3b082e082c38230ec20bbbc20cb2082c820f2c3ba82082f082c0e03b082c0e0b820b082ee820b082c308e823082eec30e0c3b08c23830ee0382c320bb0c832c20b820b08ee082c20b830ec230e0cbb0c82c820b2e82302382e0282f08c282c3282309eeeee⟩

def LowPriceR13B96I59S11P105 : Quote := Quote.make 13 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR13B96I59S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 389 leaves
def LowPriceR13B96I59S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 21049 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300eec00b02ef032ea8028080eec203b0c0e8203b0380b082eee0c20b80b0380eec302e02c20bb082c20b8203b0c3830eee082c203b820b0380eec30e0c3b0c38308ee0c3830ec30e0c3bbbb0c382082f082ec202c3b820b082e0c3830ec20bb0820bc3a0c3830ec20b830e0cb082ec20b2082cbbc0b2082cba8020b808ee02382f0c0e83082ec20b082e08c20bb0c382c30e0b820b082ee8082e03b082c30e823082eec20b082e082c23b0c82e0c82c20bb0c82e8230382e08f082c28309eeeee⟩

def LowPriceR13B96I59S12P105 : Quote := Quote.make 13 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR13B96I59S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 325 leaves
def LowPriceR13B96I59S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 81883 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea80003bc03b0820b082ee0c203b80f0c20b83080eeec302e082c20bb0832e080ec20cb830e0c3b0c832ec32082cbbba8002e0203bb02c3082e0c20bb820b0c20b83082eec30e082f0c832e082c20b820b082ef0c832e820b0c20b8308ee082c30e0c3bb082c23820b0ec20b830e0cb082eee82080ef00e8082ec20b0382e083c20bb0c82c3820b0ee83082e0c20bb0c3830ec20f0e80e03b0c3831eeeeeee⟩

def LowPriceR13B96I59S7P105 : Quote := Quote.make 13 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR13B96I59S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 447 leaves
def LowPriceR13B96I60S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 2913 250, Fr.frac 1 256, Fr.frac 31251449 33554432,
    0xa80002e002e0c0e020bbbba800b0c0f0c0e03b830380eee820b0c082e020bb80b0c20b83082eeee802f080ec0e0c0bb082c3082e0c20bb80e0c3b0c20b820b0380eeee802e0c203bb0383082ec302e038302ef080ec30e0c3b830e082f0c0b80b082eee80b080ee082c302e0c20bbb0c20b80b080eec203b0c0e83082ee0c38302ec20b082e082c0e0c3bbb820b03830ee03830ec3082e082c203bbb02c20b820b080eec0e03b0c383082ee0c383082ec20b082e082c203bbb8203b0c38302ee0c38302ec0b082e082c0e0c3bbb082c20b9c0e1c7b0c3871ee79eeeeeeee⟩

def LowPriceR13B96I60S0P105 : Quote := Quote.make 13 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR13B96I60S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 377 leaves
def LowPriceR13B96I60S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 23079 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xef002f0eea800e0200bbb00ec0e02c20bb80e020bb038203bc302e0820bc20bba0c20b83080eec302e0c20bb082c20b820b082ee0c20b80b082ec20b082e082c20bbbbc32082c0bb082e02c3820b0ec20b82082f082e082c3820b2f0c82ec20bba830082e8028082eec20b0380ee082c0e0bb08c20b83082ec20b082e082c23b8308e0c3b08c3832ee08c20b8308ec20b082e08c23bb0c832c20b820b0ec2820b20cb0ee80382e0282f082c30e82308ec20b0e80e0b0c86eeeee⟩

def LowPriceR13B96I60S10P105 : Quote := Quote.make 13 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR13B96I60S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 400 leaves
def LowPriceR13B96I60S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4071 1250, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0302ef002f2ea8008082ee02c3038082ee082c3082e02c20bbbb0380f082ec30e0832c20bb820b080ee080ec30e0c20bbb03c3830e082c3bc3203c3ba038302ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b02e082c20bb0c832e082c3820b0ec320bbbc202cb2082c8208f0ec3ba8208f082c203b082c20b823082ee820b082c308e83082eec30e0c3b082c23830ee0382c30e0bb0c3832c20b820b082ee082c20b830ec230e0cbb0c82c820b2e82302382e0282f08c282c3282309eeeee⟩

def LowPriceR13B96I60S11P105 : Quote := Quote.make 13 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR13B96I60S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
