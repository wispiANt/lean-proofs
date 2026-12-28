module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 778 leaves
def LowPriceR7B96I55S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 16919 5000, Fr.frac 1 128, Fr.frac 250985521 268435456,
    0x3bba800b0c03a0c203bb8203b02c3082e0c0e03bb80e03b02c0e0c20bb820b0c20b83082eeeee802f080ec302e03802ef038302ec0e03b0c20b83080eee0380ec30380ee0c0e03bbb83082e0280ef0c3830ec30380ee082c0e03bb830e0c3b082c0e03b820b0380eeeee8082e00e8080eef0c20b83080eec30e0c20bb082c20b0380ee8203b0c30e83082eee0c20b83082ec0e03b0c20b83082ee0c3830ec0b082e082c20bbbb820b038302ee0380ec3082e082c0e0c3bbb082c0e03b820b0c3830eec30e0c20bb082c203b820b03830eee02c20b820b082ec203b0c3830ee0c3830ec302e0c20bbbb80e0c3b0c20b80b082ee0c0b80b082ec20b03830ee03830ec30e0c0bbbb082c0e0c3b80e0c3b0c38302eec30e0c20bb082c20b820b080eee02c20b820b080eec203b0c3830ee0c3830ec30e0c0bbbb830e0c0bb02c20b820b080eee02c20b820b080eec203b0c3830ee0c3830ec302e02c20bbbb080ec30e0c3b830e70c39ec30e0c0bb02c20b820b082ee082c20b9c20b03871ee7b9eeeeeee⟩

def LowPriceR7B96I55S0P105 : Quote := Quote.make 7 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR7B96I55S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 592 leaves
def LowPriceR7B96I55S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8079 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc020c0bbc02cbba803f028080eec03b0c0b8203b0383082eee0c0b802e020bbc30e0c20bb082c0e0c3b80e0c3b0c38302eee02c203b8303a0c20bbc30e0c3b0c20b83082ee0c3830ec3082e0c3bbbb0830ec20c3b80b082e080ec20c3bb082c3820b082eec20b20832cb830e0c3b0c3830ee02c20b820b082ec20b0e082c0bbb0c830ec20b830e0c3b082ee082c20b820b082ec20b08e082c3b820b082e08c3b08c3830eec30e0c3b082e0c832c20bbb0c832c8320cb2ee8300b8082ee00a0b808ef020b83082ec3082e0c23b082c30e820b082ee0c380ec20b082e0c23bb83082e03b0382c30e0c3b820b082eec30e0c3b0c3832e082c28230ef082c38230ee0c382c20b820b082ef082c8232e80e0b08c23830ee0c282f08c3830ec20b820b086eeeee⟩

def LowPriceR7B96I55S10P105 : Quote := Quote.make 7 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR7B96I55S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 588 leaves
def LowPriceR7B96I55S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 2421 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c3bbc08202c3bc0bba820820bf000ee830203b83038082eeec302e02c0e0c0bbb080ec20c3b8302e082c20bb082c20b820c3b0832eee03820bc0b082e082c0e0c3bb80e03b082c30e820b082ee0380ec20b082e082c20bbbc20c3b0c3830ee0c3830ec30e0c0bbb0c3830ec30e0c3b830e02c3b0c3830eee0c3830ec3082e0c3b820b0c3a082c20bbc230e0c3b0c3830ee0c3830ec30e0cbbbb0832c20b80b0e082c20bb0832ec20cb820cb082e0c832c20bb0c832e0c82c20b820b0ec320cbb0c832ee820f0c082e023b830380eee0c0a0b808ef0380ec23082e0c23b820b0c380eec20b082e082c20bb082c28230ee0c3830ec320bb820b082e0c23b082c20b82308eec230e082f082e08c832f0c82e830e0b0c382e082f082c382309eeeee⟩

def LowPriceR7B96I55S11P105 : Quote := Quote.make 7 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR7B96I55S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 623 leaves
def LowPriceR7B96I55S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 167 200, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbbb020830ec202c3bbc020cbc3ba802e020b80a0bf02c2082f0c0b8202f038302eee80e00bb038082ec20b028302ee080ec3082e02c20bbb83082e0c20bb0380ec20b082e082c20bb80e03b08c20b83082eeeec20b0830ee0c0b820b082ec0b082e080ec20c3bbb0830ec20cb820b02e082c20bb0c3820b0eee0830ec30e0c3b820b0c3a082c20bbc30e0c3b0c3830ee0c3830ec30e0c3bb820b082e082c20bb082c30e820b082ee082c20b820b082ec20b082e082c20bbbc30e0c3b0832e0c3830ec320bb082c3820b0ee0c3832c20b820b0a0c3bc20b0e0c3bbb02c820b0ec38320b0e082c3b0ee8082e082f0c20b8308ec0e0b0c3830ee082c20bb80e0b08c2380eee08c0a0b80ef08c23830ec230e0c3b820b082ec320b082e082c3b82308e0c3b0c382ec230e082f0e82308e08f0c3836eeee⟩

def LowPriceR7B96I55S12P105 : Quote := Quote.make 7 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR7B96I55S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 602 leaves
def LowPriceR7B96I55S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 26339 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc03c0c0bbba80c0e0203bb0802ec03b02c3a0c0b80b080eec20b2082c3bb80b038302ee080ec3080ee02c0e03bbb080ec30e0c3b80e0c3b02c20b820b082eec320cb0e0c3820b0ec3b83082e0c20bb082c20b820b082ee0c20b820b082ec20b082e082c20bbb082c3820b0ec3820b0e082c3b0eeee80e03802ef0203b830380eec30e082f082c30e0c3b820b0c3830eee082c30c3a0c20bb80e03b0c20b83082eef082c20b820b082ec20b082e082c20bb820b082e0c20bb082c20b820b08eec20b0e0c3b0e0c832c3b8308e0c3b08c3830ee082c30e820b082ef0c832c38320b0eee80b020b83082ee0c3082e830282ef0380ec30e0c3b80e0b0c3830eec20b082e082c20bb0c832e08c23830ec320cbb820b0c3830ee08c0e0bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR7B96I55S7P105 : Quote := Quote.make 7 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR7B96I55S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 803 leaves
def LowPriceR7B96I56S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 2201 625, Fr.frac 1 128, Fr.frac 125251353 134217728,
    0x3bba800b0c0f038300eee8203b02c3082e0c0e03bb8203b02c0e0c0bb820b0c20b83082eeeee802f080ec02e02802ef038302ec0e03b0c20b830380eee0380ec30380ee0c0e03bbb83082e0c203bb0c3830ec20b0380ee082c0e03bb830e0c3b082c0e03b820b0380eeeee8082e00e8080eef0c20b83080eec302e0c20bb0c380a03bc20b0c3830ee080ec30e0c3bba0c20b80b082ec0e03b0c30e80b082ee0c3830ec20b082e082c20bbbb820b038302ee0380ec3082e082c0e03bbb082c0e03b820b0c3830eec302e0c20bb082c0e03b820b0c3830eee02c20b820b080eec0e03b0c3830ee0c3830ec3082e02c20bbbb80e0c3b0c20b80b082ee0c0b80b082ec20b03830ee03830ec30e0c20bbbb082c30e0c3b80e0c3b0c383082eec302e0c20bb082c20b820b0380eee082c20b820b080eec203b0c3830ee0c3830ec30e0c20bbbb830e0c20bb082c20b820b080eee082c20b820b080eec203b0c3830ee0c3830ec302e082c20bbbb080ec30e0c3b871e71c79ec30e0c20bb082c20b820b080eee09c279c270c39e7b9eeeeeee⟩

def LowPriceR7B96I56S0P105 : Quote := Quote.make 7 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR7B96I56S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 601 leaves
def LowPriceR7B96I56S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 16371 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc00f02ec202cbba802f028080eec03b0c0b8203b0383082eee00b803a020bbc30e0c20bb082c0e0c3b80e03b0c38302eee02c20b820f0380eec30e0c3b0c20b83082ee0c3830ec3082e0c23bbbb0830ec20c3b80b082e080ec20c3bb082c0b820b082eec320832f0e830e0c3b0c3830ee02c20b820b082ec20b02e082c20bbb0c830ec20b830e0c3b082ee082c20b820b082ec20b082e082c20bb820b082e08c23b082c3830eec30e0c3b082e0c3832c20bbb0c832c8320cb2ee8038082ee00a0b808ef020b83082ec3082e0c20bb0c3820bc30e0c3ba0c380ec20b082e08c20bbb83082e03b0382c30e0c3b820b082eec30e0c3b0c3832e0c823c20bb082c238230ee0c3832c30e820b082ef082c820b2e80e0b08c20b830ee0c282f08c3830ec20b820b086eeeee⟩

def LowPriceR7B96I56S10P105 : Quote := Quote.make 7 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR7B96I56S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 610 leaves
def LowPriceR7B96I56S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 12163 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c0bbbc0802f02ec0cbba82080ef000ee830203b83038082eeec02e02c20c3bb080ec20c3b8302e082c20bb082c20b820c3b0832eee03830ec0b082e082c0e03bb80e03b0820bc30e0c3ba0380ec20b082e082c20bbbc20c3b0c3830ee0c3830ec30e02c20bbb0c3830ec30e0c3b80b02e082c20bb0c3830eee0c3830ec20b082e082c20bb830e082f0c3830eec20b082e08c3b0c3830ee0c3830ec30e0cbbbb0830ec20b820b0e082c20bb0c832ec0f28320cb082e0c832c20bb0c832e0c832c20b820b08ec320cbb0c832ee820f0c082e023b830380eee0c0a0b808ef0380ec23082e0c23b820b0c380eec20b082e082c20bb0c3820bc20ba0c3830ec30e0cbb820b082e0c23b082c20b82308eec20b0e0c3b082e08c2832f0c82e830e0b0c382e082f082c382309eeeee⟩

def LowPriceR7B96I56S11P105 : Quote := Quote.make 7 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR7B96I56S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 626 leaves
def LowPriceR7B96I56S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 8311 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbbb02080ec202c0bbbc00f0ec3ba802e020b808ef02c082f0c0b820b03830eee80e03b03802ec20b03c20ba080ec3082e0c20bbb83082e0c20bb0380ec3082e0c20bb80e03b0c20b83082eeeec20b0830ee0c0b820b082ec0b082e080ec20c3bbb0830ec20cb820b082e0830ec20bb02c3820b0eee080ec30e0c3b830e082f0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb820b082e082c20bb0c3820bc30e0c3ba082c20b820b082ec20b082e082c20bbbc30e0c3b0c832e0c3830ec320cbb082c20b820b08ee0c3830ec320b83208f082ec20b0e08c3bbb082c3820cb0ec28320cb0e0c82c3b082ee8082e082f0c20b8308ec20b0c3830ee082c20bb80e0b0c2380eee08c0a0b80ef08c23830ec230e0c3b820b082ec320b0ca082c23b82308e0c3b0c382ec230e082f0e82308e08f0c3836eeee⟩

def LowPriceR7B96I56S12P105 : Quote := Quote.make 7 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR7B96I56S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 617 leaves
def LowPriceR7B96I56S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 6779 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0c0c0bbba800e0203bb0802ec302e0c0b80b080eef02c3832082f02ee80b038302ee080ec3080ee02c0e03bbb080ec30e0c3b80e0c0bb02c20b820b082eec320cb0e02c3820b0ec3b83082e0c20bb082c20b820b082ee02c20b820b082ec20b082e082c20bbb082c3820b0ec3820b0e082c3b0eeee80e03802ef0203b830380eec0e0c3b082c30e0c3b820b0c3830eee082c20f0c3830ee80e03b0c20b83082eef082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b0e082c3b0e0c832c3b83082e0c23b082c238230ee0c3820bc30e0c3bb0c832c38320cb0eee80b020b83082ee0c3082e830282ef0380ec3082e0c3b80e0b0c3830eec20b082e082c20bb083c3a082c20b830ec320cbb820b0c3830ee08c0e0bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR7B96I56S7P105 : Quote := Quote.make 7 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR7B96I56S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 853 leaves
def LowPriceR7B96I57S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 36661 10000, Fr.frac 1 128, Fr.frac 249995457 268435456,
    0x3bba800b0c3038300eee8203b02c082e0c0e03bb8203b02c0e0c20bb820b0c20b83082eeeee802f080ec02e02802ef038302ec0e03b0c0e03b830380eee0380ec0b0380ee082c0e03bbb83082e0c203bb0c3830ec20b0380ee082c0e03bb830e0c3b082c0e0c3b820b0c3830eeeee802e0c0e00bbb0c20b83080eec303a0c20bb0c0b83082ec20b0c3830ee0380ec30e0c3bba0c20b80b082ec0e0c3b0c3820bc30e0c3ba0c38302ec20b082e082c0e03bbbb820b038302ee080ec3082e082c0e03bbb082c0e03b820b0c38302eec3082e0c20bb082c0e0c3b8203b0c3830eee082c20b820b0380eec0e0c3b0c383082ee0c3830ec0b082e082c20bbbb80e0c3b0c20b820b082ee0c0b80b082ec20b03830ee03830ec30e0c20bbbb080ec30e0c3b80e0c3b0c0b83082eec3082e02c20bb082c203b820b03830eee082c20b820b03830eec0e0c3b0c3830ee0c3830ec3082e082c20bbbb830e0c20bb082c20b820b080eee082c20b820b080eec203b0c3830ee0c3830ec3082e082c20bbbb03830ec30e0c3b871e71c279ec3082e082c20bb082c20b820b03830eee09c279c1e71c79e7b9eeeeeee⟩

def LowPriceR7B96I57S0P105 : Quote := Quote.make 7 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR7B96I57S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 600 leaves
def LowPriceR7B96I57S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 16587 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc00f02ec202cbba80f08080eec0b00b80b0383082eee00b803a020bbc0e0c20bb082c20c3b8203b0c38302eee0c20b820b082ec30e0c3b0c20b80b082ee0c3830ec23082e0c23bbbb0830ec20c3b80b082e080ec20c3bb082c0b820cb082eec320c832f0e830e0c3b0c380b02ee02c20b820b082ec20b082e082c20bbb0c3830ec20b830e0c3b082ee082c20b820b082ec20b082e082c20bb820b082e082c20bb082c238230eec30e0c3b082e0c3832c20bbb0c832c8320cb2ee8038082ee008e808ef020b8082ec30a0c20bb0c3830ec30e0c3ba0c380ec20b0c3a08c20bbb8082e03b0382c30e0c3b820b082eec30e0c3b0c3830ee0c382c20bb0c82c23820b0ee0c2832c30e820b082ef0c82c820b2e80e0b08c20b830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR7B96I57S10P105 : Quote := Quote.make 7 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR7B96I57S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 622 leaves
def LowPriceR7B96I57S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 12217 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c0bbbc20802f02ec0cbba8080ef002e830203b830380eeec02e02c20c3bb082c20c3b8302e082c20bb082c20b820c3b0830eeee0380ec3082e082c203bb8203b082c30e0c3ba0380ec20b0c3a082c20bbbc203b0c3830ee0c3830ec302e02c20bbb0c3830ec30e0c3b820b082e082c20bb02c3820b0eee0c3830ec20b082e082c20bb830e0c3b0c23830eec20b082e082c20bb082c3830ee08c3830ec30e0c3bbbb0830ec20b820b02e082c20bb0c832ec0f28320c3b082e0c3830ec20bb0c832e0c3832c20b8320b082ec320cbb0c832ee80b0c082e03b830380eee0c308e808ef0380ec3082e0c20bb820b0c380eec20b0c3a082c20bb0c382c20ba08c23830ec30a0cbb820b082e0c23b082c20b82308eec20b0e0c3b082e082c2832f0c832e80e0b0c382e0c3b082c20b82309eeeee⟩

def LowPriceR7B96I57S11P105 : Quote := Quote.make 7 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR7B96I57S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 639 leaves
def LowPriceR7B96I57S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 8267 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbbb00a080ec202c0bbbc2080f0ec0bba802e020b808ef0c02f0c0b80b0830eee80e03b0380ec20b0c20ba082c30a0c20bbb8082e0c20bb0380ec3082e0c20bb80e03b0c20b8308eeeec20b0830ee0c380b082ec0b082e080ec20c3bbb0830ec20c3b820b082e0830ec20cbb02c3820b082eee080ec0e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c383082ec0b0e082c3bb820b0c3a082c20bb0c3830ec30e0c3ba082c20b820b082ec20b0c3a082c20bbbc30e0c3b0c3830ee0c3830ec30e0c3bb082c20b820b082ee0c3830ec320cb8320b082ec20b08e08c3bbb082c38320cb0ec28320cb0e0c82c3b082ee80e03b0c20b80ec20b0c380ee082c20bb80e0b0c2380eee08c308e80ef08c20b830ec20b08e0c3b80e0b082ec30a0cb0c3a082c23b820b08e0c3b08c382ec20b0e082f082e82308e03b08c3836eeee⟩

def LowPriceR7B96I57S12P105 : Quote := Quote.make 7 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR7B96I57S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 625 leaves
def LowPriceR7B96I57S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 27943 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0c0c0bbba800e0203bb0802ec302e0c0b80b080eef02c3832082f02ee83038302ee080ec3080ee02c0e03bbb080ec30e0c0bb80e0c0bb02c20b820b082eec320cb0e082c3820b0ec3b83082e0c20bb082c20b820b082ee02c20b820b082ec20b082e0382c20bbb082c3820b0ec3820b0e082c3b0eeee820802ef0203b830380eec0e0c3b082c30e0c3b820b0c3830eee080ec20b0c3830ee80e03b0c30e83082eef082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b0e082c3b0e08c3832c3b823082e0c20bb082c20b820b0ee0c3830ec30e0c3bb0c832c38320cb0eee80b020b83082ee083c3082e0c23bb0380ec3082e0c23b80e0b0c3830eec20b0c3a082c20bb082c3a082c20b830ec320cbb820b0c3830ee08c0e0bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR7B96I57S7P105 : Quote := Quote.make 7 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR7B96I57S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
