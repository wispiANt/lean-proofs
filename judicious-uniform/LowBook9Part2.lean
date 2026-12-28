module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 913 leaves
def LowPriceR8B79I49S12P103Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10249 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb00a00ec202c0bbbc2080b02ec0bba82080ef00b0383082ee80b02c202f0383082ee820b082c0a03b820b0380eeeec0b080ee038302ec0b082e080ec0e0c3bbb0380b02ec30e02c0bb820b0830ee0c380b082ec30e082c20bbb0830ec20b830e082c0bb0c830eeee082c203b8203b0c3830eec30e0c0bb02c20b820b082ee02c20b820b082ec20b082e082c0e0c3bbb80e03b0c20b83082ee082c30e820b082ef082c20b820b082ec20b0c3830ee082c20bb820b082e0c23b082c20b820b082eeec20b082e082c20bb082c20b820b082ee03830ec30e0c3b830e0c3b0c3830eec30e0c3b0832e0c3830ec320cbbb082c20b820b082ec0b0e082c3b820b082e082c20bb082c3820b0eee0c3830ec30e0c3b830e0b082ec30e0cb082e082c20bb820b082e082c20bb082c20b8230eec20b082e082c23b0c3830ee08c3830ec320bbbb0832c32820b0e082c0bb082ec32820cb082e0c82c20bb082e082c3820b0ec20bb082ee820b0382c20b0380ee08c20bb820b0c2380eee0c308e80ef082c20b83082ec20b0c3a082c20bb830e0b08c23830eec30e0c3b0c382e08c2832f082c20b8230ee820b082e0c23b082c20b830eec320b08e08c3b082e820b082e03b082c2831eeeee⟩

def LowPriceR8B79I49S12P103 : Quote := Quote.make 8 (Fr.frac 49 30) (Fr.frac 50 29) LowPriceR8B79I49S12P103Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 337 leaves
def LowPriceR8B79I51S10P109Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 11907 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbc20302ec202cbba802c0802ee02c3080ee082c302e0c20bbbb02c30e820c0bb0c2820b082eec32082c3b0e80b082e082c20bb082c20b820cb082ee082c0e03b820b0c380eec30e0c3b082e0c832c20bbb082c820b2c2820b20cb0eee802e0280ef082c20b0c20b83082ee820b08c30e83082eec20b082e082c20bb082c20b820b08ee08c23830ec230e0cbb0c832c820b2e8230c2380ee0c23b08c2830ec230e820b086eeeee⟩

def LowPriceR8B79I51S10P109 : Quote := Quote.make 8 (Fr.frac 51 28) (Fr.frac 52 27) LowPriceR8B79I51S10P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 336 leaves
def LowPriceR8B79I51S8P109Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 19159 5000, Fr.frac 8280361 134217728, Fr.nat 0,
    0xc0c0bbba8000bb0802ec0e02c20bb0c820b2e8303802ee02c3082e0c203bbb082c30e8203b0832ec20cb280e0c3b0c3830ee0c3830ec30e0c3bb082c820b2eee802f00e8082ec0e03b082c0e03b820b0380eee0380ec20b0382e082c20bbb0c3830ec30e0c3b830e0c3b0c832ec20b2082cb830e0c3b082e082c20bb08c832ee80380ee0c0e0bb082c3082e820b082ec20b08e0c3b0c832e83082e0c3b082c32823086eeeeee⟩

def LowPriceR8B79I51S8P109 : Quote := Quote.make 8 (Fr.frac 51 28) (Fr.frac 52 27) LowPriceR8B79I51S8P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 2052 leaves
def LowPriceR8B79I52S1P101Tree : PriceTree :=
  ⟨Fr.frac 7629 500000000, Fr.frac 5909 1000, Fr.frac 262137 67108864, Fr.nat 0,
    0xbba80030383080eee80b02c203b0c0e03b8203b0c20b80b0832eee80e03b0280ec30e0c20bb0380ec30e0c3b830e0c0bb082c3820b0eee802e020bb0383082ec3082e0280ef082c20b830e0c3b082ee83082e0c20bb0c0b83082ec20b0a082c3b83082e0c20bb082c3820b02eeeeeee802c02e0c203bb020b83080eec3082e0c0e03bb0c203b830380eec3082e0c20bb082c20b820b082ee0c20b820b0380eec320cb082e0c832c20bbb820b0380ee082c0e03bb082c0e03b820b0380eec320cb082e0c832c20bb820b0380ee082c0e03bb0c3830ec20b830e0c3b082eeee0c0e03b820b0380eec20b0c3830ee082c30e0c3bb082c0e03b820b0380eec30e0c3b082e0c3832c20bb820b0380ee082c0e03bb0c832c20b8320cb082eee082c30e0c3b820b0c3830eec20b0380ee082c0e03bb0c832c20b8320cb08ee082c0e03b820b0380eec320cb0e0c832c3bbbb830380ee082c30e0c0bbb082c30e0c3b820b0c3830eec20b0c3830ee082c30e0c3bb082c0e0b820b082ec20b0e082c3b820b082e082c20bb082c3820b0eee082c30e0c3b820b0c3830eec20b082e082c20bb082c3820b0ee0c20b83082ec20b0e082c3bbb820b0c38302ee080ec3082e0c20bbb082c30e0c3b820b0c3830eec3082e0c20bb082c3820b0ee0c20b8308ec20b0e082cbb820b0c3830ee082c30e0c3bb0c3830ec2320cb830e0c3b0c832eeeee802e0203bb00e830280eec203b0c20b83082ee03830ec0b082e082c0e03bbb0380ec3082e0c20bb80e0c3b0c20b83082eec20b0c3830ee082c30e0c3bb0c3830ec320cb830e0c3b0c832ee082c30e0c3b820b0c3830eec30e0c3b0c832e0c3830ec320cbbb830e0c3b0c20b83082ee0c3830ec20b082e082c20bbb082c30e0c3b820b0c3830eec30e0c3b0c832e0c3830ec320cbb80e03b0c3830ee0380ec30e0c3bb0c3830ec320cb830e0c3b0c832eeee820b00b83082ee080ec3082e082c203bbb080ec20f0c3830ee80e03b082c20b820b082eec30e0c20bb082c20b820b0380eee02c20b830a0c3bc20b0c3830ee0380ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c832e0c3830ec320cbb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e0c3b0c832eee830e0c20bb082c0e03b820b03830eee0c20b83082ec20b0c3830ee082c30e0c3bbb0c383082ec20b0c3a082c20bb83082e0c20bb082c20b820b080eeec30e0c0bb0c3820b082ee02830ec20b082e830e0c3b0c2830eef0c3820b082ec320c3b820b082e082c20bb0c3820b0eee820b082e082c20bb082c0e03b820b0380eee082c20b8308ec20b082e08c20bbb0c3830ec30e0c3b830e0c3b0c3830eec30a0c3b082c3a0c3830ec320cbb830e0c3b0c3830ee0382c30e0bb0c3830ec320c3b830e03b0c38309eeeeeeeeee⟩

def LowPriceR8B79I52S1P101 : Quote := Quote.make 8 (Fr.frac 52 27) (Fr.frac 53 26) LowPriceR8B79I52S1P101Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 442 leaves
def LowPriceR8B96I46S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2641 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c0bbc03cbaa003b0c0c3a02c0a02c20bbb80e00bb038082ec20b03830ee080ec30e0c20bbb83082e0c20bb0380ec3082e0c20bb80e03b0c3830eeeec0b02e038302ec30e02c3bb02c3820c3b082ee0c28302ec20b082e820b082e082c20bb082c2820b0eec0b0e082c3b0832e820b082e082c20bb082c38230ee08c23830ec30e0cbb0c82c2820b0eef0832c8320cb2ea020b80e0bc0a03b0c20b8308ec20b0c382e082c20bba082c20b0c23a08c20bbb0c382c20b820b082ec20b0e0cb830e0cb0c82ec20b20cba08c30e0b80a0bc30a0b0ca08c27bbbb⟩

def LowPriceR8B96I46S12P105 : Quote := Quote.make 8 (Fr.frac 23 25) (Fr.frac 47 49) LowPriceR8B96I46S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 477 leaves
def LowPriceR8B96I46S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1113 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2eec0203bc02c0bbb00cbc3aa00fc02c0e02c203bba0c0b080ec302e02c20bba080ec20b082c20ba082c30a0c23bbbb02c20b80e02c20bb02c0b820b082eec20b0c3a02c3820b082ec3202c3bb820b082e080ec30e0c3bb0830ec20c3b830e0c3b0c3830eee0380ec30e0c3b820b0c382ec30e0c3b0c3830ee0c382c30e0bbb0832c20b830e0c3b082ec20b0e082c3b8320cb082e082c20bb082c38230eeec20cb0e082c2820b0ef082ea083c0e0b082c0e03b820b082ee08c308e0bb80282e03bc230a0c3b082c20ba082c20bb082c3830ec320ba082c20b830ec230a0bb08c832c3a08c23823c230a0dbbbb⟩

def LowPriceR8B96I46S14P105 : Quote := Quote.make 8 (Fr.frac 23 25) (Fr.frac 47 49) LowPriceR8B96I46S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 457 leaves
def LowPriceR8B96I47S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2647 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c0bbc00bcbaa003b0c03a02c0a02c20bbb80e00bb03802ec20b0380ee080ec30e0c20bbb83082e0c20bb0380ec3082e0c20bb80e03b0c3830eeeec0b02e038302ec30e02c0bbb02c38320c3b082ee0c283082ec20b082e820b082e082c20bb082c2820b082eec20b0e082c3b0c832e820b082e082c20bb082c23820b0ee082c23830ec30e0c3bb0c832c32820b08eef0832c8320cb2ea020b80e0bc0a03b0c20b8308ec20b0c382e082c20bba082c20b0c23a08c20bbb0c382c320b820b082ec20b0e08cb8230e0cb0c82ec20b20cba08c30e0b80a0bc30a0b0ca08c27bbbb⟩

def LowPriceR8B96I47S12P105 : Quote := Quote.make 8 (Fr.frac 47 49) (Fr.nat 1) LowPriceR8B96I47S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 485 leaves
def LowPriceR8B96I47S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4401 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x2eec0203bc02c0bbb00cbc0baa00fc0c0e02c203bba0c0b080ec302e0c20bba080ec20b082c20ba082c30a03bbbb02c203b80e02c20bb02c0b820b082eec20c3b0c3a02c0b820b082ec32082c3bb820b082e082c30e0c3bb0830ec30e0c3b830e0c3b0c3830eee0380ec30e0c3b820b0c382ec30e0c3b0c3830ee0c382c30e0bbb0830ec20b830e0c3b082ec20b0e082c3b830e0c3b082e082c20bb082c38230eeec20cb02e082c2820b0ef082ea083c20b082c0e0b823082ee08c308e0bb80282e0bc230a0c3b082c20ba082c20bb082c23830ec320ba082c20b830ec230a0bb082c3832c20ba08c23823c230a0dbbbb⟩

def LowPriceR8B96I47S14P105 : Quote := Quote.make 8 (Fr.frac 47 49) (Fr.nat 1) LowPriceR8B96I47S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 432 leaves
def LowPriceR8B96I48S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3653 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b00c0bbc030ec3ba80820bf000ee830203b830380eeec0e02c20c3bb02c20b830e02c20bb0c3820b082eee03820bc3082e083c20bb820b0c20b83082ee082c3082e0c23bbc20b080ee03830ec30e0c3bb082c20b830e0c3b082ee0c3820bc30e0c3b820b082e082c20bbc30e0cb082e0823c20bbbb02c38320c3b082ec32820b0e082c3b082e082c3830ec20bb082ee80f0c0e03b830382ee0c0e0b808ef082c30e0c3b820b082ec30e0c3b0c3832e0c82c20bb823082e0c3b082c23830eec3208f08e0c82f082e80e0f0c82e0382f082c38231eeeee⟩

def LowPriceR8B96I48S11P105 : Quote := Quote.make 8 (Fr.nat 1) (Fr.frac 49 47) LowPriceR8B96I48S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 455 leaves
def LowPriceR8B96I48S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2121 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c0bbc02cba802e00b80a0bf0c02f03802f0830eee80e03b03802ec20b0380ee082c30e0c20bbb83082e0c20bb0380ec3082e0c20bb80e03b0c23830eeeec0b02e0c38302ec30e02c0bbb02c0b83202c3b082ee080bc20b820b082e082c20bbc20b082e0c820bc20bb820b082e082c20bb082c20b820b08ee082c20b830ec230e0c3bbc20b0e082c20bb0c832e083c38320bc320cbbb0832c80b20cb0ee808e082f0c20b830ec20b0c382e082c20bb80e08f0c2380eee08c0e0b808ef0c382c320b820b082ec20b0e08c3b8230e0cb0c82ec3208f0e82308e08f0c836eeee⟩

def LowPriceR8B96I48S12P105 : Quote := Quote.make 8 (Fr.nat 1) (Fr.frac 49 47) LowPriceR8B96I48S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 496 leaves
def LowPriceR8B96I48S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2173 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f0002eec0302ec02c0bbb002cbc0ba80f0c0e02c203bb80e082f080ec302e0c20bb80e082f0c20b83082eeee08c20b082c0e0b823082ee08c308e0bb8023a0bf02c203b80e02c20bb02c0b820b082eec0f02e082c20b820b082ef02c382082f082ee820b080ee082c30e0c3bb03830ec30e0c3b830e0c3b0c3830eee082c30e0c3b820b0c382ec30e0c3b0c3830ee0c382c30e0bbb0c3830ec20cb830e0c3b0c832ec20b082e082c20bb830e0c3b0c82e0c82c20bb082c23820b0eeec320c3b02e083c38320bc20bb082e820f082e082f082c20b8230ee082c20b830ef082c23830ec320b82308ee08c2382f082c3832c32820f09eeee⟩

def LowPriceR8B96I48S14P105 : Quote := Quote.make 8 (Fr.nat 1) (Fr.frac 49 47) LowPriceR8B96I48S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 451 leaves
def LowPriceR8B96I49S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 14727 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b00c03bbc00f0ec0bba80820bf002e830203b830380eeec0e02c20c3bb02c20b830e02c20bb0c3820b082eee03820bc3082e083c20bb820b0c20b83082ee082c3082e0c23bbc20b080ee03830ec30e0c3bb0830ec20b830e0c3b0c832ee0c3820bc30e0c3b820b082e082c20bbc30e0c3b0c82e0c820bc20bbbb082c383202c3b082ec32820b0e082c3b082e082c38230ec20bb082ee80f0c0e03b830382ee0c0e0b808ef082c30e0c3b820b082ec2308e0c3b0c3832e0c382c20bb823082e0c3b082c20b830eec32082f08e0c832f082e80e0f0c82e0382f082c38231eeeee⟩

def LowPriceR8B96I49S11P105 : Quote := Quote.make 8 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR8B96I49S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 474 leaves
def LowPriceR8B96I49S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10617 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c0bbc02cba802e00b80a0bf0c02f0380f0830eee80e03b03802ec20b0380ee082c30e0c20bbb83082e0c20bb0380ec3082e0c20bb80e0b0c23830eeeec0b02e0c380b02ec30e082c20bbb082c0b830e02c3b0832ee080bc20b820b082e082c20bbc20b082e0c3820bc20cbb820b082e082c20bb082c20b820b082ee082c20b8308ec20b0e0c3bbc20b082e082c20bb0c832e083c238320bc320cbbb0c80b2c820b208cb0ee80e082f0c20b830ec20b0c382e082c20bb80e08f0c2380eee08c0e0b808ef0c3830ec30e0b820b082ec20b08e08c3b8230e0cb0c82ec3208f0e82308e08f0c836eeee⟩

def LowPriceR8B96I49S12P105 : Quote := Quote.make 8 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR8B96I49S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 506 leaves
def LowPriceR8B96I49S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 268 625, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f0002eec0302ec202c0bbb0202c3bc0ba80f0c0e02c203bb80e082f082c30e0c20bb80e082f0c20b83082eeee0c20b082c0e0b823082ee0c308e0bb8023a0bf082c203b80e0c20bb02c20b820b082eec0f02e082c20b820b082ef02c382082f082ee820b082e082c0e0c3bb03830ec30e0c3b830e0c3b0c3830eee082c30e0c3b820b0382ec30e0c3b0c3830ee0c382c30e0bbb0c3830ec320c3b830e0c3b0c3830eec20b082e082c20bb830e0c3b0c3832e0c382c20bb082c20b820b0eeec3202c3b082e083c38320bc20bb0832e820f082e082f082c20b8230ee082c20b830ef082c23830ec30e0b820f08ee08c2382f082c3832c32820f09eeee⟩

def LowPriceR8B96I49S14P105 : Quote := Quote.make 8 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR8B96I49S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 454 leaves
def LowPriceR8B96I50S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 7419 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb00c03bbc00f0ec0bba80820bf002e8020b80380eeec0e02c203bb02c20b830e02c20bb0c3820b082eee03820bc3082e083c20bb820b0c20b83082ee082c3082e0c23bbc20b0830ee03830ec30e0c3bb0830ec20b830e0c3b0c832ee0c3820bc30e0c3b820b082e082c20bbc30e0c3b0c82e0c3820bc20bbbb082c0b83202c3b082ec32820b0e082c3b082e082c3820b0ec20bb082ee80f0c0e03b830382ee0c0e0b808ef082c30e0c3b820b0382ec2308e0c3b0c3832e0c382c20bb823082e0c3b082c20b8230eec30e082f08e0c832f082e80e0f0c82e0382f082c382309eeeee⟩

def LowPriceR8B96I50S11P105 : Quote := Quote.make 8 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR8B96I50S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 488 leaves
def LowPriceR8B96I50S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 5311 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c20cbbc032cba80e00b80a0bf0c02f0380f0830eee8203b0380ec20b0380ee082c30e0c20bbb8082e0c20bb080ec3082e0c20bb80e0b0c23830eeeec0b082e0c380b02ec30e082c20bbb082c0b830e082c0bb0832ee080bc20b820b082e082c20bbc20c3b082e0c3820bc320c3bb820b082e082c20bb082c20b820b082ee082c20b82308ec20b08e08c3bbc20b082e082c20bb0c3830ee083c20b8320cbc320cbbb0c80b2c820b2082cb0ee80e082f0c20b80ec20b0c382e082c20bb80e08f0c2380eee08c08e0b808ef0c3830ec30e0b820b082ec20b08e08c3b82308e0cb0c82ec3208f0e82308e08f0c836eeee⟩

def LowPriceR8B96I50S12P105 : Quote := Quote.make 8 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR8B96I50S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 537 leaves
def LowPriceR8B96I50S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 169 400, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3f0002eec0302ec202c0bbb0202c3bc0ba80f0c0e0c203bb80e082f082c0e0c20bb82082f0c20b83082eeee0c20b082c20b83082ee0c08e0bb8023a0bf082c203b80e0c20bb02c20b820b080eeec0f02e082c20b820c3b0832ef02c0b832082f0832ee820b082e082c0e0c3bb03830ec30e0c3b830e0c3b0c20b820b082eee082c30e0c3b820b0382ec30e0c3b08c23830ee0c380ec30e0c3bbb0c3830ec30e0c3b820b0e082c3b0c3830eec20cb082e0c832c20bb8230e0c3b0c3830ee0c382c20bb082c20b820b08eeec32082c3b082e0823c38320cbc320bb0832e820f082e082f082c20b82308ee082c20b830ef082c20b830ec230e0cb820f08ee08c2382f082c3832c32820f09eeee⟩

def LowPriceR8B96I50S14P105 : Quote := Quote.make 8 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR8B96I50S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
