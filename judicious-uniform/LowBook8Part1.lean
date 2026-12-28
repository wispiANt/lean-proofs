module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 566 leaves
def LowPriceR7B96I51S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2113 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0xc00bbb02030ec20c3bbc00bcba800ee020b80a0bf02c2080ef0c0b82082f0c38302eee802e020bb0c20b83082ec203b0c0b83082ee03830ec20b082e082c20bbb83082e082c20bb0c3830ec20b082e082c20bb830e0c3b082c20b8308eeeec20b0830ee0c3820b082ec0b02e082c20bbb082c0b830e082c3b0832ee0820bc30e0c3b820b082e082c20bbc30e0c3b0832e0c3820bc320cbb820b082e082c20bb082c20b820b082ee082c20b82308ec20b0e0c3bbc20b082e082c20bb0c832e083c238320bc320cbbb0c80b2c820b208cb0ee83082e0382f0c20b83082ec0e0b0c3830ee082c20bb830e08f08c23830eee08c308e0b808ef0c3832c320b820b082ec20b0e08c3b8230e0cb0c82ec3208f0e82308e08f0c836eeee⟩

def LowPriceR7B96I51S12P105 : Quote := Quote.make 7 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR7B96I51S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 623 leaves
def LowPriceR7B96I51S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3349 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x380e0bf0002eec00f02ec2030ec0cbbb0202c3bc0ba82082f00ec302e082c0e0c0bbb802e0380ef03830ec0b082e082c20bb830e082f082c20b820b082eeee082c0e0b082c0a0b820b082ee08c308e0bb8023a0bf080ec20c0bb83082e082c203bb082c20b820c3b0c3830eeec202f082e082c20b830e0c3b0830eef02c0b830e082f0832ee8203b0c3830ee0c3830ec30e0c3bb0c383082ec302e082c20bb820b082e082c20bb082c20b820b082eee0c3830ec30e0c3b80e0b0c382ec23082e0c3b08c23830ee0c382c30e0bbb0c3820b0ec30e0c3b820b0e082c3b0c3830eec20b082e082c20bb830e0c3b0c832e0c82c20bb082c20b820b0eeec30e082c3b082e083c38320bc20bb0c832e820b082e082f082c20b830ee08c2380ef082c23830ec320b82308ee08c2382f082c3832c32820f09eeee⟩

def LowPriceR7B96I51S14P105 : Quote := Quote.make 7 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR7B96I51S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 535 leaves
def LowPriceR7B96I52S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 15543 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc020c3bc0cbba800bf00e8080eec03b0c0b8203b0c380b082eee0c203b8082e0c20bbc302e0c20bb082c0e0c3b80e0c3b0c3830eee083c0e03b83082e0c20bbc30e0c3b0c3830ee0c3820bc30e0c3bbbb0830ec20cb80b02e082c20bb02c3820b0eec0b2082cb830e0c3b0c3830ee0c3830ec30e0c3bb0832c20b8320cb082ee082c38230ec30e0c3b830e0c3b0c3830eec320cb082e082c3bb0832c820b2ee83020b83082ee00e03b8308ef0c20b83082ec3082e0c23b082c20b820b082ee0c380ec2308e0c3bb8308e0c3b082c30e0b820b082eec30e082f0c82e08c3830ef082c3830ee0c82c20b820b0ef082c832e80e08f0c23830ee0c2382f08c3830ec20b820f086eeeee⟩

def LowPriceR7B96I52S10P105 : Quote := Quote.make 7 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR7B96I52S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 549 leaves
def LowPriceR7B96I52S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1191 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c3bbc020cbc0bba80e03820bf0300ee830c0e03b83020b83082eeec302e080ec0e0c0bbb080ec20c3b8302e082c20bb02c0b820b082eee0c380e03bc20b080ee0820bc30e0c3bb80e03b082c20b820b082ee0380ec20b082e082c20bbbc0e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20cb830e0c3b0c832ee0c3820bc30e0c3b820b082e082c20bbc30e0c3b0c832e0c3820bc20bbbb0832c0b830e082c3b082ec20b820b0e082c3b082e082c38230ec20bb082ee820f082c3082e0c20bb8230380eee0c0e0b8308ef0380ec3082e0c3b820b0c382ec20b082e0c3b08c3832e0c382c20bb820b082e0c23b082c20b8230eec30e082f08e0c832f082e830e0f0c82e082f082c382309eeeee⟩

def LowPriceR7B96I52S11P105 : Quote := Quote.make 7 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR7B96I52S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 581 leaves
def LowPriceR7B96I52S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4217 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbbb02030ec20c3bbc00bc3ba800ee020b80a0bf02c2080ef0c0b82082f038302eee80e020bb00b83082ec203b0c383082ee03830ec0b082e082c20bbb83082e0c20bb0c3830ec20b082e082c20bb830e0c3b082c20b8308eeeec20b0830ee0c0b820b082ec0b02e082c20bbb0832c20b80b0e082c0bb0c832ee03820bc30e0c3b820b082e082c20bbc30e0c3b0c830ee0c3820bc30e0c3bb820b082e082c20bb082c20b820b082ee082c20b820b08ec20b08e08c3bbc20b082e082c20bb0c3830ee083c20b8320cbc320cbbb0c820b2c3820b2082cb0ee83082e0382f0c20b8308ec0e0b0c3830ee082c20bb830e08f08c23830eee08c308e0b808ef0c3830ec30e0b820b082ec20b08e08c3b8230e0cb0c82ec3208f0e82308e08f0c836eeee⟩

def LowPriceR7B96I52S12P105 : Quote := Quote.make 7 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR7B96I52S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 655 leaves
def LowPriceR7B96I52S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 821 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3820bf0002eec00f02ec2030ec0c3bbb0202c0bbc0cba82082f00ec302e082c0e0c0bbb802e0380ef0380ec3082e082c20bb830e082f082c20b820b082eeee082c0e0b082c0a0b823082ee08c308e0bb8023a0bf080ec0e0c0bb8302e082c20bb082c20b820c3b0c3830eeec2082f082e082c20b830e0c3b0c3830eef082c0b830e0832f0c830eee8203b0c3830ee03830ec30e0c3bb0c383082ec0b082e082c20bb820b082e082c20bb082c20b820b082eee0c380ec30e0c3b820b0c382ec23082e0c3b082c20b830ee0c380ec30e0bbb082c0b820b082ec30e0c3b820b082e082c20bb0c3830eec320cb082e0c832c20bb8230e0c3b0c3832e0c382c20bb082c20b820b08eeec0b0e082c3b0832e0823c238320cbc320bb0c832e820b082e082f082c20b830ee08c20b80ef082c23830ec30e0b82308ee08c2382f082c3832c32820f09eeee⟩

def LowPriceR7B96I52S14P105 : Quote := Quote.make 7 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR7B96I52S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 550 leaves
def LowPriceR7B96I52S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 24263 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc03c0c0bbba80c0e0c203bb038300eec03b02c3a0c0b80b080eec0b2082cbb80b0383082ee0380ec30380ee02c0e03bbb080ec30e0c3b830e0c3b02c0b820b082eec320cb0e0c832c3b83082e0c20bb082c20b820b082ee0c20b83082ec20b082e082c20bbb0c830ec38320cb0eeee80e038082ef00e03b830380eec30e082f082c30e0c3b820f0c3830eee082c308e0c3b820b0c3830eef0c20b83082ec20b082e082c23b8308e0c3b08c3830eec320cb0e0c832c3b830e082f0c3830ee082c20b820b082ef0c82c3820f0eee820f0c0b83082ee0c0a03b830382ef082c30e0c3b820b0c3830eec3082e0c3b0c832e0c3830ec320cbb820b0c380ee0c0e830ef0c3830ec320cb830e0c3b0c3831eeeeeee⟩

def LowPriceR7B96I52S7P105 : Quote := Quote.make 7 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR7B96I52S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 557 leaves
def LowPriceR7B96I53S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 984 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc020c0bbc02cbba800bf028080eec03b0c0b8203b0c380b082eee0c203b8082e020bbc302e0c20bb082c0e0c3b80e0c3b0c3830eee083c0e03b83082e0c20bbc30e0c3b0c20b83082ee0c3820bc30e0c3bbbb0830ec20cb80b02e080ec20cbb02c3820b02eec0b2082cb830e0c3b0c3830ee0c3820b082ec30e0c3bb0832c20b8320cb082ee082c20b820b082ec30e0c3b8230e0c3b0c3830eec320cb082e0c82c23bb0c832c8320b2ee83020b8082ee00a03b808ef0c20b83082ec3082e0c23b082c20b820b082ee0c380ec23082e0c3bb83082e0c3b0382c30e0b820b082eec30e082f0c82e08c3830ef082c3830ee0c82c20b820b08ef082c8232e80e0b0c23830ee0c282f08c3830ec20b820b086eeeee⟩

def LowPriceR7B96I53S10P105 : Quote := Quote.make 7 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR7B96I53S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 561 leaves
def LowPriceR7B96I53S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 5989 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c3bbc020c3bc0bba8203820bf000ee8300e03b83020b8082eeec302e082c0e0c0bbb080ec20c3b8302e082c20bb02c0b820b082eee0c38203bc20b082e0820bc0e0c3bb80e03b082c20b820b082ee0380ec20b082e082c20bbbc0e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320c3b830e0c3b0c3830eee0c3820bc30e0c3b820b082e082c20bbc30e0c3b0c3832e0c3820bc20bbbb0832c0b80b0e082c3b082ec20b820b02e082c23b0c832e082c3820b0ec20bb0c82ee820f02c3082e0c20bb8230380eee0c0a0b808ef0380ec23082e0c23b820b0c380eec20b082e08c23b08c3830ee0c3832c320bb820b082e0c23b082c20b8230eec30e082f082e0c832f082e830e0b0c82e082f082c382309eeeee⟩

def LowPriceR7B96I53S11P105 : Quote := Quote.make 7 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR7B96I53S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 595 leaves
def LowPriceR7B96I53S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2103 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbbb020830ec20c3bbc020bc3ba800ee020b80a0bf02c2080ef0c0b82082f038302eee80e020bb00b83082ec20b0c383082ee0380ec0b082e082c20bbb83082e0c20bb0c3830ec20b082e082c20bb830e03b082c20b8308eeeec20b0830ee0c0b820b082ec0b02e082c20bbb0830ec20b80b0e082c20bb0c830eee0820bc30e0c3b820b082e082c20bbc30e0c3b0c3830ee0c3820bc30e0c3bb820b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e08c3bbc20cb082e0c832c20bb02c38230ee0823c20b830e0cbc30e0cbbb0c820b2c3820b0e082c3b0ee83082e0282f0c20b8308ec0e0b0c3830ee082c20bb80e0b08c23830eee08c30a0b80ef0c3830ec30e0cb820b082ec20b08e082c3b82308e0cb0c82ec32082f0e82308e08f0c836eeee⟩

def LowPriceR7B96I53S12P105 : Quote := Quote.make 7 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR7B96I53S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 573 leaves
def LowPriceR7B96I53S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 4983 2000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc03c0c0bbba80c0e0c203bb038300eec03b02c3a0c0b80b080eec0b2082cbb80b0383082ee0380ec3080ee02c0e03bbb080ec30e0c3b830e0c3b02c20b820b082eec320cb0e0c830ec3b83082e0c20bb082c20b820b082ee0c20b83082ec20b082e082c20bbb082c3820b0ec3820b0e08c3b0eeee80e038082ef00e03b830380eec30e082f082c30e0c3b820f0c3830eee082c3082e0c23b820b0c3830eef0c20b83082ec20b082e082c20bb83082e0c3b082c238230eec320cb0e0c832c3b830e082f0c3830ee082c20b820b082ef0c832c3820f0eee820b0c20b83082ee0c3082e830382ef082c30e0c3b80e0b0c3830eec20b082e0c23b0c832e0c3830ec320cbb820b0c380ee083c0e0bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR7B96I53S7P105 : Quote := Quote.make 7 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR7B96I53S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 725 leaves
def LowPriceR7B96I54S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 6521 2000, Fr.frac 1 128, Fr.frac 125722813 134217728,
    0x3bba800b0c03a0c203bb8203b02c3082e0c0e03bb80e03b02c30e0c0bb820b0c20b83082eeeee802f080ec302e03802ef03830ec0e03b0c20b83082ee0380ec3082e0c20bbb83082e0280ef03830ec3082e0c20bb830e0c3b0c20b820b082eeee8082e00e8080eef0c20b83080eec30e0c0bb082c20f0380ee820b0c3830eee0c20b83082ec0e03b0c0b83082ee03830ec3082e02c20bbbb820b038302ee03820bc3082e082c0e0c3bbb082c203b820b0c3830eec30e0c0bb082c20b820b0380eee0c20b820b082ec203b0c3830ee03830ec30e0c0bbbb80e0c3b0c0b80b082ee0c0b80b082ec20b03830ee03830ec30e0c0bbbb082c0e0c3b80e0c3b0c38302eec30e0c0bb02c20b820b082ee02c20b820b082ec20b03830ee03830ec30e0c3bbb830e0c0bb02c20b820b080eee02c20b820b080eec203b0c3830ee0c3830ec302e02c20bbbb082c0e0c3b80e70c39ec30e0c3b0c20b820b082ee02c20b9c20b080ee7b9eeeeeee⟩

def LowPriceR7B96I54S0P105 : Quote := Quote.make 7 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR7B96I54S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 573 leaves
def LowPriceR7B96I54S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 15949 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc020c0bbc02cbba803f028080eec03b0c0b8203b0c380b082eee0c0b802e020bbc302e0c20bb082c0e0c3b80e0c3b0c38302eee082c203b8303a0c20bbc30e0c3b0c20b83082ee0c3830ec308e0c3bbbb0830ec20cb80b082e080ec20c3bb02c3820b082eec0b2082cb830e0c3b0c3830ee0c0b820b082ec30e082c3bb0c832c20b830e0c3b082ee082c20b820b082ec20b0e08c3b820b08e0c3b0c3830eec30e0cb082e0c82c20bbb0c832c8320cb2ee8300b8082ee00a0b808ef0c20b83082ec3082e0c23b082c30e820b082ee0c380ec20b082e0c3bb83082e0c3b0382c30e0b820b082eec30e0c3b0c382e082c2830ef082c38230ee0c82c20b820b08ef082c8232e80e0b08c23830ee0c282f08c3830ec20b820b086eeeee⟩

def LowPriceR7B96I54S10P105 : Quote := Quote.make 7 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR7B96I54S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 572 leaves
def LowPriceR7B96I54S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 12043 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c3bbc0202c3bc0bba8203820bf000ee830203b8300b8082eeec302e082c0e0c0bbb080ec20c3b8302e082c20bb02c20b820c3b082eee038203bc0b082e082c0e0c3bb80e03b082c30e820b082ee0380ec20b082e082c20bbbc0e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b820b0c3a082c20bbc30e0c3b0c3830ee0c3830ec320bbbb0832c20b80b0e082c0bb0832ec20b820b082e082c20bb0c832e082c23820b0ec320bb0c832ee820f02c082e0c23b830380eee0c0a0b808ef0380ec23082e0c23b820b0c380eec20b082e08c23b082c2830ee0c3830ec320bb820b082e0c23b082c20b8230eec230e082f082e08c832f082e830e0b0c382e082f082c382309eeeee⟩

def LowPriceR7B96I54S11P105 : Quote := Quote.make 7 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR7B96I54S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 609 leaves
def LowPriceR7B96I54S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 524 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbbb020830ec20c3bbc020bc3ba802e020b80a0bf02c2080ef0c0b82082f038302eee80e020bb0383082ec20b0c283082ee0380ec3082e082c20bbb83082e0c20bb0380ec20b082e082c20bb80e03b08c20b83082eeeec20b0830ee0c0b820b082ec0b02e080ec20bbb0830ec20b80b02e082c20bb0c380b0eee0830ec30e0c3b820b0c3a082c20bbc30e0c3b0c3830ee0c3830ec30e0c3bb820b082e082c20bb082c30e820b082ee082c20b820b082ec20b082e082c23bbc320c3b082e0c3830ec20bb082c3820b0ee0c82c20b8230a0cbc230e0c3bbb02c820b0ec3820b0e082c3b0ee8082e0282f0c20b8308ec0e0b0c3830ee082c20bb80e0b08c23830eee08c30a0b80ef0c3830ec30e0cb820b082ec20b082e082c3b82308e0c3b0c82ec232082f0e82308e08f0c3836eeee⟩

def LowPriceR7B96I54S12P105 : Quote := Quote.make 7 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR7B96I54S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 591 leaves
def LowPriceR7B96I54S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 25607 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc03c0c0bbba80c0e0c203bb03802ec03b02c3a0c0b80b080eec0b2082cbb80b0383082ee0380ec3080ee02c0e03bbb080ec30e0c3b830e0c3b02c20b820b082eec320cb0e0c820b0ec3b83082e0c20bb082c20b820b082ee0c20b80b082ec20b082e082c20bbb082c3820b0ec3820b0e082c3b0eeee80e038082ef00e03b830380eec30e082f082c30e0c3b820b0c3830eee082c30c3a0c20bb820b0c20b830eef082c20b823082ec20b082e082c20bb83082e0c20bb082c20b820b0eec230e0cb0e0c832c3b830e0c3b0c3830ee082c30e820b082ef0c832c38320b0eee80b0c20b83082ee0c3082e830382ef0380ec30e0c3b80e0b0c3830eec20b082e08c20bb0c832e0c3830ec320cbb820b0c380ee083c0e0bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR7B96I54S7P105 : Quote := Quote.make 7 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR7B96I54S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
