module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 397 leaves
def LowPriceR12B96I57S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 19091 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300f00eec00b0ec0bba8300e8028082eec200bb02c20b820c0bb0c3820b082eee02c0e0c0bb82082f0c20b83082eec0b082e082c203bb082c20b830e0c3b0c830eee082c30e0c3b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbb0c832082c3bc20cb820b082e082c20bb0c832e082c20b820b082ec320cbbc32083cba8020b8082ee020b80ef082c0a03b820b082ec20b082e0c280ef082c20b820b08ee83082e03b082c20b82308eec20b0e0cb082e083c23b082e820b082e08f082c28309eeeee⟩

def LowPriceR12B96I57S12P105 : Quote := Quote.make 12 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR12B96I57S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 484 leaves
def LowPriceR12B96I57S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 6503 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x30c02c0c0bbb002f030eec02cba8038082ee008e03b80a3f0802ec20c0bb0c0b8203b0830eee83080ee082c0e03bb0c20b820b082ec302e02830ef082c20b820b082ee820b082e082c20bb0c20b83082ec20b0a082c20bb830e0c3b082c20b823082eeeec0b082e0380b02ec3202c0bbb02c0b820cb082ee082c20b820b082ec20b082e082c20bb820b082e082c2820b08ef082c20b820b082eec0b0e082c3b082e082c38230ec20bbb03c820b208cbc0ba8230382e0282f082c20b8308ec0e0b0c382e082c20bb80e0b0c2382ee08c20b82f0c382c320b820b082ec3208f082e8230e0b082ec320b0e8230e08f0c86eeee⟩

def LowPriceR12B96I57S14P105 : Quote := Quote.make 12 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR12B96I57S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 332 leaves
def LowPriceR12B96I57S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 17117 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800203bc00bb0c820b02ee0c0e0c0bb830c20ba02c3082e0c20bbbc30e082c20bb0832e0830ec20b830e082f0c832ec320cbbba802c082e0c0e03bb082c3082e0c20bb820b0c20b83082eec20b082e082c20bb0ca082c23820b0ec20bb820b0c3830ee082c30e03bb08c3830ec20b8320cb0eee80e0280ef020b8082ec20b082e0c2830ef082c3820b0ee83082e0c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR12B96I57S7P105 : Quote := Quote.make 12 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR12B96I57S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 413 leaves
def LowPriceR12B96I58S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 94791 10000, Fr.frac 1 256, Fr.frac 15768927 16777216,
    0x3a80000ee0c00ee0c0e0c20bbbba800b0c0c0e03ba0c0e03bb820b0c0e03b80b03830eeee8080ef080ec0e080ef082c30e0c0bb80e0c3b0c20b80b082eee802e0c203bb0383082ec20b083c0e0c3ba03830ec0b082e082c0e03bbb80b080ee080ec302e0c20bbb0c20b80b082ec203b0c38302ee03830ec0b082e082c203bbb820b03830ee03830ec3082e082c203bbb0c20b820b080eec203b0c3830ee0c38302ec3082e082c203bbb8203b0c38302ee0c38302ec0b082e082c0e0c3bbb02c20b9c203b0c3830ee79eeeeeeee⟩

def LowPriceR12B96I58S0P105 : Quote := Quote.make 12 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR12B96I58S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 375 leaves
def LowPriceR12B96I58S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 5021 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec202cbba8002e002e0203bbb0820bc0e082c20c3bb802e0c20bb082c0f02e80e0c0bb0c380b0eee082c0e03b820b03830eec3082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c3bbbc32082c3b02e0c80f0ec20b8320cb0a0c82c3bc20bba80f030380ee8020b8082eec20b0c380ee082c0e0bb08c20b830ec230e0c3b830e0b0c82ee082c20b80a0bc20b082e08c3bb082c3820b2c38320cb0ee8302380ee0282f082c20b830ec20f0e80e0b0836eeeee⟩

def LowPriceR12B96I58S10P105 : Quote := Quote.make 12 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR12B96I58S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 380 leaves
def LowPriceR12B96I58S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1808 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0302ec0cbba80c30383080eee080ec20b0c20b80b082ee0380ec20b0380ee082c0e0c3bbbb0380a02c20bbc30e082c20bb820b082e03830ec30e0c3bb082c28320cb082ee0c0b83082ec20b02e082c20bb83082e0c23b082c3830eec320cb082e0c832c20bbbc20cb202c8320bcba80e082f0380ec0e082f082c0e03b820b082ee80e0b082c0a0b823082eec30e0c3b0c3832e082c20bb082c23820b0ee08c23820bc320bb082c8232e8230c2382e0282f08c382c3282309eeeee⟩

def LowPriceR12B96I58S11P105 : Quote := Quote.make 12 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR12B96I58S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 410 leaves
def LowPriceR12B96I58S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 763 400, Fr.frac 80153899 268435456, Fr.nat 0,
    0x300f00eec200b0ec0bba8300e8028082eec200bb02c20b820c0bb0c3820b082eee02c0e03b82082f0c20b83082eec0b082e082c203bb082c20b830e0c3b0c3830eee082c30e0c3b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0c3830a082c0bbc20cb820b082e0832c20bb0c832e0c832c20b820b082ec320cbbc0b2083cba8020b8082ee020b82f082c0a03b820b082ec20b082e0c280ef0c382c20b820b08ee83082e03b082c20b82308eec20b08e08c3b082e083c23b0c82e820b082e08f082c28309eeeee⟩

def LowPriceR12B96I58S12P105 : Quote := Quote.make 12 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR12B96I58S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 497 leaves
def LowPriceR12B96I58S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 799 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0x30c02c0c0bbb0082f030eec02cba8038082ee00e03b80a3f0802ec20c0bb0c0b8203b08302eee83082e0c0e03bb0c20b80b082ec302e02830ef082c20b820b082ee820b082e082c20bb0c3830ec20b0a082c20bb830e03b082c20b83082eeeec0b082e0c380b02ec30e082c0bbb082c0b83202c3b082ee082c20b820b082ec20b082e082c20bb820b082e082c2820b082ef082c20b820b082eec20b02e082c20bb0c832e082c23820b0ec320bbb080bc3820b2082cbc20ba83082e0282f08c20b8308ec20b0c382e082c20bb820b0c2382ee08c20b82f0c382c30a0b820b082ec32082f082e82308e0b0c82ec320b0e82308e08f0c86eeee⟩

def LowPriceR12B96I58S14P105 : Quote := Quote.make 12 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR12B96I58S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 339 leaves
def LowPriceR12B96I58S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 35301 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800203bc00bb0c820b02ee0c0e0c0bb830c20ba02c3082e0c20bbbc302e082c20bb0832e0830ec20b830e082f0c832ec320cbbba802c082e0c0e03bb082c3082e0c20bb820b0c20b83082eec20b082e082c20bb0ca082c20b820b0ec20bb820b0c20b830ee082c30e0c3bb082c3830ec20b8320cb0eee80e0280ef020b8082ec20b0382e0c2830ef082c3820b0ee83082e0c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR12B96I58S7P105 : Quote := Quote.make 12 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR12B96I58S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 457 leaves
def LowPriceR12B96I59S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 6178 625, Fr.frac 1 256, Fr.frac 251841367 268435456,
    0x3a80002e0c00ee0c0e0c20bbbba800b0c0c0e03ba0c03a020bbb8203b0c082e020bb820b0c20b83082eeee8080ef080ec0e080ef080ec3082e0c20bb80e0c3b0c20b820b0380eeee802e0c0e03bb00b83082ec203b080ec30e0c3ba038302ec20b0c0ba082c0a0c3bbb80b080ee080ec302e0c20bbb0c20b820b080eec203b0c383082ee0c38302ec20b082e082c0e0c3bbb820b038302ee03830ec3082e082c203bbb02c20b820b080eec203b0c38302ee0c38302ec0b082e082c203bbb8203b0c38302ee0c383082ec20b082e082c0e0c3bbb02c20b9c203b0c38302ee79eeeeeeee⟩

def LowPriceR12B96I59S0P105 : Quote := Quote.make 12 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR12B96I59S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 385 leaves
def LowPriceR12B96I59S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 10197 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec202cbba8002e002e0203bbb0820bc0e02c20c3bb802e0c20bb082c0b02e80e0c0bb0c2820b02eee02c0e03b820b0380eec3082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbbc32082c0bb02e0c3820b0ec20b8320cb0a0c832c23bc20bba80f030380ee8020b8082eec20b0380ee082c0e0bb082c20b8308ec20b0e0c3b830e0c3b0c82ee082c20b80a0bc20b082e08c3bb082c3820b2c382320cb0ee802380ee0282f082c20b8308ec20f0e80e0b086eeeee⟩

def LowPriceR12B96I59S10P105 : Quote := Quote.make 12 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR12B96I59S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 396 leaves
def LowPriceR12B96I59S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 14571 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec20302ec20cbba80c0383080eee080ec20b00b83082ee0380ec20b0380ee082c0e03bbbb0380a02c20bbc30e0832c20bb820b0830ee03830ec30e02c0bbb082c328320c3b082ee0c0b83082ec20b082e082c20bb83082e0c20bb082c20b820b0eec30e0c3b082e0c3832c20bbbc20cb2082c8320cbcba80e082f080ec0e082f082c0e03b820b082ee820b082c0a0b823082eec30e0c3b0c3830ee082c20bb0c82c20b820b0ee08c23820bc320bb082c8232e8230c2382e0282f08c382c3282309eeeee⟩

def LowPriceR12B96I59S11P105 : Quote := Quote.make 12 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR12B96I59S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 426 leaves
def LowPriceR12B96I59S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2381 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0x303002eec2080b02ec0bba8300e8028082eec200bb02c20b8200bb0c0b820b082eee02c203b82082f0c20b83082eec0b082e082c203bb082c20c3b830e0c3b0c3830eee082c0e0c3b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0c380b0a082c20bbc202c3b820b082e0c830ec20bb0c820b2e0c3832c20b8320b082ec2320cbbc0b2083cba8020b8082ee020b82f082c0a03b823082ec20b082e0c280ef0c382c320b820b082ee83082e03b082c20b82308eec20b08e08c3b0c82e0c823c23b0c82e823082e08f082c28309eeeee⟩

def LowPriceR12B96I59S12P105 : Quote := Quote.make 12 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR12B96I59S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 344 leaves
def LowPriceR12B96I59S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 36437 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800203bc03b0c820b082ee0c0e00bb830c20ba02c303a0c20bbbc302e082c20bb0832e0830ec20cb830e0c3b0c832ec320cbbba802c082e0c0e03bb082c3082e0c20bb820b0c20b83082eec20b0ca082c20bb0ca082c20b820b08ec20bb820b0c20b8308ee082c30e0c3bb082c38230ec20b830e0cb08eee80e0280ef020b8082ec20b0c380ee0c2830ef0c82c3820b0ee83082e0c20bb0c3830ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR12B96I59S7P105 : Quote := Quote.make 12 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR12B96I59S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 494 leaves
def LowPriceR12B96I60S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 51643 5000, Fr.frac 1 256, Fr.frac 62838611 67108864,
    0x3a80002e0c00ee0c0e0c20bbbba800b0c0c0e03ba0c03a020bbb8203b0c082e0c20bb820b0c20b83082eeee8082f080ec0e0c20bb080ec3082e0c20bb80e0c3b02c203b820b03830eeee8082e0c0e03bb00b83082ec3082e038302ef080ec30e0c3b830e082f0c20b820f080eeee80b0380ee080ec302e02c20bbb0c20b820b080eec0e0c3b0c20b80b082ee0c383082ec20b082e082c0e0c3bbb820b0c38302ee038302ec0b082e082c203bbb082c20b820b03830eec0e0c3b0c0b80b082ee0c383082ec20b082e082c0e0c3bbb80e03b0c383082ee0c383082ec20b082e082c0e0c3bbb082c20b9c0e1c7b0c38709ee79eeeeeeee⟩

def LowPriceR12B96I60S0P105 : Quote := Quote.make 12 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR12B96I60S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 396 leaves
def LowPriceR12B96I60S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2589 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ec202cbba8002e00e020bbb020bc0e02c20c3bb802e0c20bb082c0b02e80e0c0bb0c2820b082eee02c203b820b0380eec3082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbbc320832c0bb02e0c3820b0ec20b8320cb0a0c832c20bbc20bba80f030380ee800e8082eec20b0380ee082c0e0bb082c20b823082ec20b08e08c3b830e0c3b0c3832ee082c20b8308ec20b082e08c23bb0c82c3820b0ec2382320cb0ee802380ee0282f082c30e82308ec20b0e80e0b0c86eeeee⟩

def LowPriceR12B96I60S10P105 : Quote := Quote.make 12 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR12B96I60S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 406 leaves
def LowPriceR12B96I60S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 29343 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec20302ec202cbba80c038082ee080ec0b00b83082ee080ec20b080ee082c0e03bbbb0380a02c20bbc30e0830ec20bb820b0830ee03830ec30e02c20bbb0832c32830e02c3b082ee0c0b83082ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b0e082c3b082e08c3830ec20bbbc20cb2082c8320cbc3ba80e082f082c0e03b082c0e03b820b082ee820b082c308e823082eec30e0c3b0c3830ee082c20bb0c82c20b820b08ee082c23830ec320bb082c8232e8230c2382e0282f08c282c3282309eeeee⟩

def LowPriceR12B96I60S11P105 : Quote := Quote.make 12 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR12B96I60S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 347 leaves
def LowPriceR12B96I60S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 75321 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800203bc03b0c3820b082ee0c200bb830c20ba02c303a0c20bbbc302e082c20bb0832e0830ec20cb830e0c3b0c832ec320cbbba802c082e0c0e03bb082c3082e0c20bb820b0c20b83082eec20b0ca082c20bb0ca082c20b820b082ec20bb80e03b0c20b83082ee082c30e0c3bb082c3820b0ec20b830e0cb082eee80e0280ef00e8082ec20b0c380ee083c20bb0c82c3820b0ee83082e0c23b0c3830ec20f0e80e0b0c3831eeeeeee⟩

def LowPriceR12B96I60S7P105 : Quote := Quote.make 12 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR12B96I60S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 542 leaves
def LowPriceR12B96I61S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 108131 10000, Fr.frac 1 256, Fr.frac 250839897 268435456,
    0x3a80002e0c02e0c0e020bbbba800b0c0c0e03ba0c03a020bbb8203b02c3082e0c20bb820b0c20b83082eeee8082f080ec0e0c20bb0380ec3082e02c203bb80e0c3b082c0e03b820b0c3830eeee8082e0c0e03bb020b83082ec3082e0c0e83082ef03830ec30e0c0bb830e0c0bb02c20b820b0830eeee820b0380ee080ec3082e02c20bbb02c20b820b0380eec0e0c3b03820bc30e0c3ba0c0b83082ec20b080ee080ec30e0c3bbb8203b0c383082ee038302ec0b082e082c0e0c3bbb082c20b820b03830eec30e0c3b0c20b820b082ee0c0b80b082ec20b080ee080ec30e0c3bbb80e0c3b0c0b80b082ee0c0b83082ec20b080ee082c0e0c3bbb082c207b9c30e1c7b0c20b82709ee79eeeeeeee⟩

def LowPriceR12B96I61S0P105 : Quote := Quote.make 12 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR12B96I61S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 405 leaves
def LowPriceR12B96I61S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 42071 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ec202cbba800e00e020bbb020bc0e02c20c3bb802e020bb082c0b02e80e0c0bb02c2820b082eee0c203b820b0380eec3082e02c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbbc30e0832c0bb082e02c3820b0ec20b820b2082cb0a08c832c20bbc20bba80f00380ee800e8082eec20b0380ee082c0e03bb082c20b823082ec20b082e082c3b830e0c3b0c3832ee082c20b8308ec20b082e08c23bb0c832c23820b0ec2382320cb0ee802380ee0282f082c30e82308ec20b0e80e0b0c86eeeee⟩

def LowPriceR12B96I61S10P105 : Quote := Quote.make 12 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR12B96I61S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 362 leaves
def LowPriceR12B96I61S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 77943 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba80003bc03b0c3820b082ee0c203b830c20ba02c303a0c20bbbc302e082c20bb0832e0830ec20cb830e0c3b0c832ec32082cbbba802c082e0c0e03bb082c3082e02c20bb8203b082c20b820b082eec20b0ca082c20bb0ca082c20b820b082ec20bb80e03b08c20b83082ee0382c308e0c3bb082c20b820b0ec20b8230e0c3b082eee80e0280ef00e8082ec20b0c3830ee083c20bb0c832c3820b0ee83082e0c23b0c3830ec20f0e80e0b0c3831eeeeeee⟩

def LowPriceR12B96I61S7P105 : Quote := Quote.make 12 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR12B96I61S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
