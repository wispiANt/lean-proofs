module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 438 leaves
def LowPriceR5B301I185S10P112Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 523 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b000bbc20820c3bc203cbba820380ef00e83038082eec203b0c0b8203b03830eee0c203b830c3a0c20bbc30e0c20bb02c20b820b082ee02c20b820f082ec20b082e082c20bbbb082c20b830e02c0bb0c830eec0b2082cb820b082e082c20bb02c3820b0ee082c20b820b082ec20b0e08c3bb082c820b2ee820b0c203b80b0380eee082c3082e8308ef0c20b83082ec30e0c3b083c20ba0c3830ec30e0c3bb83082e0c23b0382c30e0b820b082eec20b082e083c3b0c3832e082c32820b0ef082c8232e830e0b08c23830ee08c23b0c3832c20b820b086eeeee⟩

def LowPriceR5B301I185S10P112 : Quote := Quote.make 5 (Fr.frac 185 116) (Fr.frac 186 115) LowPriceR5B301I185S10P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 451 leaves
def LowPriceR5B301I185S11P112Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6031 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3000bb0202c20c3bbc20820c3bc0cbba802e020b8082ef0c3080ee8203b0c0a00bb820b0c20b83082eeec302e082c20c3bb082c20b830e0c3b0c3830eee03830ec302e082c20bb80e03b083c20ba0380ec30e0c3bbc20b082e082c20bb082c20b820b082ee082c20b820f082ec20b082e082c23bbb082c0b8320c3b082ec20cb830e0c3b082e0c3830ec20bb0c832ee80e03b082c3082e0c20bb820b0c380eee082c23082e8308ef0382c30e0c3b820b082ec30e0c3b08c3a082c20bb820b082e0c3b082c23830eec320b082e0c832f0c82e80e0b0c82e0c3b082c0b82309eeeee⟩

def LowPriceR5B301I185S11P112 : Quote := Quote.make 5 (Fr.frac 185 116) (Fr.frac 186 115) LowPriceR5B301I185S11P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 441 leaves
def LowPriceR5B301I187S10P112Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8409 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b000bbc20820c3bc203cbba82080ef00e83038082eec203b0c0b8203b03830eee0c203b8303a0c20bbc30e0c20bb02c20b820b082ee02c20b820b082ec20b082e082c20bbbb082c20b830e02c0bb0c830eec0b2082cb820b082e082c20bb082c3820b0ee082c20b820b082ec20b0e082c3bb082c820b2ee820b0c203b830380eee083c3082e0c3bb0c20b83082ec30a0c3b082c20ba0c3830ec30a0c3bb83082e0c23b0382c30e0b820b082eec20b082e082c23b0c3830ee082c32820b08ef082c8232e830e0b08c23830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR5B301I187S10P112 : Quote := Quote.make 5 (Fr.frac 187 114) (Fr.frac 188 113) LowPriceR5B301I187S10P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 455 leaves
def LowPriceR5B301I187S11P112Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6019 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbb0202c20c3bbc20820c3bc0cbba802e00e8082ef0c3080ee820b0c0a00bb820b0c20b83082eeec302e082c20c3bb082c20b830e0c0bb0c380b0eee03830ec302e082c20bb80a03b082c20ba0380ec30a0c3bbc20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbb082c0b8320c3b082ec20cb830e0c3b082e0c3830ec20bb0c832ee80e03b082c3082e0c20bb820b0c380eee0383c23082e03bb0382c30e0c3b820b082ec30a0c3b08c3a082c20bb820b082e0c23b082c20b830eec320cb082e0c832f0c832e80e0b0c82e0c3b082c20b82309eeeee⟩

def LowPriceR5B301I187S11P112 : Quote := Quote.make 5 (Fr.frac 187 114) (Fr.frac 188 113) LowPriceR5B301I187S11P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 544 leaves
def LowPriceR5B301I189S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4149 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b0003bbc20820c0bbc203cbba82080ef00e83038082eec203b0c20b8203b0c38302eee0c203b830f0c38302eec302e02c20bb082c20b8203b0c3830eee082c20b820b0380eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec20cb830e082c20bb0c3820b0eec0b2082cb820b082e0c3830ec320cbb082c3820b082ee0c3830ec320cb830e0c3b0c82ec20b0e082c3bb0c832c820b2ee820b0c0e03b820b0380eee083c3082e0c3bb082c0e03b820b0380eec303a0c20bb0c3830ec30e0c3ba0c23830ec20b0a0c3bb820b082e0c20bb0c380ec30e0c3b820b082eec320b082e082c20bb082c3830ee0c82c20bc320cbb082c820b2e830e03b08c20b830ee08c23b08c3830ec30e820b086eeeee⟩

def LowPriceR5B301I189S10P110 : Quote := Quote.make 5 (Fr.frac 27 16) (Fr.frac 190 111) LowPriceR5B301I189S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 716 leaves
def LowPriceR5B301I199S5P111Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 10299 5000, Fr.frac 5075105 268435456, Fr.nat 0,
    0xc0c0bbba80200bb00ec30c3a02c0e0c0bbb802e0c0e03bb038302ec20b082e080ec20cbb83082e082c0e0c3bb0c3830ec320cb8302e0c20bb0c80b2eeee8200bb00e8080eec203b0c0b83082ee03830ec0b0380ee082c0e0c3bbb080ec30e0c3b830e0c3b0c0b83082eec20b082e082c20bb082c820b2e082c20b820b082ec20b2082cbb830e0c3b02c20b820b082ee0c20b83082ec20b082e082c20bbb082c20b820b082ec20b2082cb8203b082e0380ec20bb082c820b2eee80b00b83082ee082c3082e0c20bbb0280ec203b0c3830ee80e03b082c30e820b080eeec0b082e082c20bb082c20b820b082ee082c20b820f082ec20b082e082c20bbb0380ec20b80e03b082ec20b2082cb820b082e082c20bb082c820b2ee830e0c3b082c0e0b820b082ee0c380ec20b082e0c23bb0c3830ec20f082e830e0c3b0c3830eec20b082e083c20bb082c3830ee80e0b0c3830ee08c20bb0c3830ec0f0e80e0b0c3836eeeeeee⟩

def LowPriceR5B301I199S5P111 : Quote := Quote.make 5 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR5B301I199S5P111Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 655 leaves
def LowPriceR5B385I240S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8077 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b00c03bbc208202c0bbc203cbba82028082ef002e8300b83080eeec20c0bb02c203b80e0c3b0c380b082eee02c0e0c3b830c20ba082c0a03bbc0b082e082c203bb080ec0e0c3b830e0c3b0c3830eee080ec30e0c3b80e03b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec20cb80b02e082c20bb02c3820b0eec20b2082cb830e0c3b0c830ee0c3830ec30e0c3bb082c20b8320cb082ee0c3830ec30e0c3b830e0c3b0c3830eec320b082e082c3bb0c832c8320cb2ee820b02c0e03b820b0380eee0383c230382e0c3bb082c0e03b820b0380eec20b0c3a082c20bb0c3830ec30e0c3ba082c20b823082ec20b0c3a082c20bbb820b0382e08c20bb0c3830ec230e0c3b80e0b0c82eec30e0c3b0c82e0c82c20bb082c38230ee0c2832c30e820b082ef082c820b2e8308e03b082c20b830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR5B385I240S10P108 : Quote := Quote.make 5 (Fr.frac 48 29) (Fr.frac 241 144) LowPriceR5B385I240S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1707 leaves
def LowPriceR5B385I256S2P106Tree : PriceTree :=
  ⟨Fr.frac 33569 1000000000, Fr.frac 1416 625, Fr.frac 1555281 268435456, Fr.nat 0,
    0xc03bba8003b02c03a02c0a0c0bbb80e0c20bb080ec3080ee082c0e0c3bb8302e0c20bb0380ec3082e02c20bb830e0c20bb082c20b820b0c832eeeee8200bb028082ec0b03830ee080ec3082e0c203bbb02c0e03b820b0c38302eec3082e082c203bb0380ec30e0c3b830e0c3b0c3830eee082c0e03b820b0c3830eec30e0c3b0c380b0ee0c3830ec20b0e082c3bbb80e03b0c20b83082ee0c3830ec20b082e082c0e03bbb0380ec30e0c3b80e0c3b0c3830eec3082e0c20bb082c3820b0ee082c20b820b082ec20b0e082c3bb830e0c3b0c20b83082ee0c3830ec0b082e082c20bbb082c20b820b082ec20b0e082c3b820b082e082c20bb082c3820b082eeeee830380ee082c3082e0c20bbb082c20b03830ee8203b0c30e820b080eeec3082e0c20bb082c30e0c3b80e03b0c3830eee082c20b820b0380eec30e0c3b0c3830ee0c3830ec302e0c20bbbb0c38302ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b082e082c20bb082c20b820b082ee082c203b80e0c3b0c3830eec320cb082e0c832c20bbb820b082e082c20bb082c0e03b820b0c3830eee082c20b820b082ec0e03b0c3830ee0c3830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec320cb082e0c832c20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c832c20b8320c3b082eeee80e0c0bb082c0e03b820b0c3830eee0c20b83082ec203b0c0b83082ee082c3082e0c23bbb0c30e80b082ec30e0c3b02c20b820b082ee820b082e082c20bb0280ec20b082e80e0c3b0c283082eeec20b0380ee082c30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee03830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082eee820b082e082c0e03bb0c3830ec3082e0c20bb830e0c3b0c20b820b082eee082c20b823082ec30e0c3b0c20b8308ee0382c30e0bbb082c30e820b082ec30e0c3b0c3830ee820b082e082c20bb082c30e820b082eec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee820b082e082c20bb082c20b820b082ee08c20b830ec20b082e0c3bb082c30e820b082ec30e0c3b0832e820b082e0c3b082c32823086eeeeeeeee⟩

def LowPriceR5B385I256S2P106 : Quote := Quote.make 5 (Fr.frac 256 129) (Fr.frac 257 128) LowPriceR5B385I256S2P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 376 leaves
def LowPriceR5B46I30S6P118Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 4641 2000, Fr.frac 7527597 268435456, Fr.nat 0,
    0xc03bba80200bb02c0c3a02c20cbb80e0c203bb0380ec30e082c3b8302e0c20bb082c0b820b082eeee8200bb00e8080eec20b0c3830ee0380ec3082e0c20bbb02c203b820b0380eec320cb082e0c832c20bb820b0c3830ee0380ec30e0c3bb0c3830ec20b830e0c3b082eee830380ee02c0e03bb082c20f082e820b0c3830eec0e0c3b0c3830ee0c3820bc30e0c3bb0c832c20b8320cb082ee820b0c3830ee082c30e0bb0c20b83082ec32082f082e830e03b08c0b8309eeeeeee⟩

def LowPriceR5B46I30S6P118 : Quote := Quote.make 5 (Fr.frac 15 8) (Fr.frac 31 15) LowPriceR5B46I30S6P118Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 320 leaves
def LowPriceR5B46I30S8P118Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 2203 1250, Fr.frac 8280361 134217728, Fr.nat 0,
    0x3c03c202c0bbba802c0e0c0e03bb0383082ec0b0a0830ec20bb80b038302ee0380ec3082e02c20bbb0c3820b082ec20cb820b082e082c20bb0c832eee802e0203bb0c3082e820b00e83082eec30e0c3b082c20b820b082ee0c3830ec20b082e08c20bbb082c20b820b082ec320cb820b08e082c3b0c82ee820b0c3830ee08c30e0bb082c308e820b082ec30e0c3b082e823082e0c3b082c32823086eeeeee⟩

def LowPriceR5B46I30S8P118 : Quote := Quote.make 5 (Fr.frac 15 8) (Fr.frac 31 15) LowPriceR5B46I30S8P118Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 25 leaves
def LowPriceR5B46I31S9P300Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 37729 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0x3a0c082e03c0e0c21bbbba⟩

def LowPriceR5B46I31S9P300 : Quote := Quote.make 5 (Fr.frac 31 15) (Fr.frac 16 7) LowPriceR5B46I31S9P300Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 429 leaves
def LowPriceR5B64I28S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6057 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c0c03bb000ec0cbb080b2eea03c03a0203bb00ec302e02c0e0c0bbb8302e0c20bb03830ec3082e082c0e03bb830e0c3b082c0e03b820b0380eeeec0f02e02c20b820b082ef02c0b830e082f0832ee0830ec20c3b830e0c3b0c3830eec20b082e082c20bb830e0c3b0c3830ee0c3830ec320bb082c20b820b0eef0c80b2c3820f0e0c832f0eea002e020bb80280ee020bbc0e03b0c3820bc23082e0c23ba0380ec20b082e0c20bbb082c20b820b08ec20b0e0c3b830e082f0c832ec20b2082cba0382c30e0c3b830a0bc230e0c3b0c3a082c21bbbbb⟩

def LowPriceR5B64I28S11P108 : Quote := Quote.make 5 (Fr.frac 7 9) (Fr.frac 29 35) LowPriceR5B64I28S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 406 leaves
def LowPriceR5B64I28S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2313 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec03c03c0bbb08202c0bb032eea0202fc0c0ba0c03a0c203bbb0383080eec203b0830ee0c380b082ec0b02e082c20bbb820b0c383082ee03820bc3082e0c20bbb082c20b820b080eec20b082e0832c20bb820b0382e082c20bb082c20b820b082eeec0f0e0c3820b0ef0c830ee082c3820b0ec320cb820b0e08c3b082ef02c820f2ea083c30380ee0c20bb830282e023bc20b0282e0c20bb082c20b80a0bc20b08e0c3ba0c23830ec20b082e0c23bb0c3832c20b820f0ec320cba082c30e0b80a0bc20b0ca08c27bbbb⟩

def LowPriceR5B64I28S12P108 : Quote := Quote.make 5 (Fr.frac 7 9) (Fr.frac 29 35) LowPriceR5B64I28S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 448 leaves
def LowPriceR5B64I29S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6099 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c0c03bb0200ec0c3bb080b2eea0c03a0203bb00ec302e02c0e0c0bbb8302e0c20bb0380ec3082e082c0e03bb830e0c3b082c0e0c3b820b0380eeeec0f02e02c20b820b082ef02c0b830e082f0832ee03830ec30e0c3b830e0c3b0c3830eec20cb082e0c832c20bb830e0c3b0c3830ee0c3830ec30e0cbb0c82c20b820b082eef0c80b0ec3820f0e0c832f0eea002e020bb8023a020bbc0e03b0c3820bc20b082e0c20bba0380ec20b082e08c20bbb082c20b820b082ec20b0e08c3b8230e082f0c3832ec20b2082cba0382c30e0c3b82308ec230e0c3b08c3a082c21bbbbb⟩

def LowPriceR5B64I29S11P108 : Quote := Quote.make 5 (Fr.frac 29 35) (Fr.frac 15 17) LowPriceR5B64I29S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 435 leaves
def LowPriceR5B64I29S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2307 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec03c03c03bbb082032c0bb032eea002fc00ba0c03a0c203bbb0383080eec203b0830ee0c0b80b082ec0b082e082c20bbb820b0c383082ee03820bc3082e0c20bbb082c20b820b03830eec203b082e0c3830ec320cbb820b0c3830ee082c20bb0c3832c20b820b082eeec0f02e02c3820b0ef0c80f0ee082c20b820b082ec320cb820b0e082c3b0c82ef02c820f2ea02c30380ee0c20bb830c23a023bc20b0282e0c20bb082c20b830a0bc20b082e08c3ba0c23830ec20b082e08c23bb0c3832c20b820f08ec320cba082c30e0b8308ec20b0ca08c27bbbb⟩

def LowPriceR5B64I29S12P108 : Quote := Quote.make 5 (Fr.frac 29 35) (Fr.frac 15 17) LowPriceR5B64I29S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 458 leaves
def LowPriceR5B64I30S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3069 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c0c03bb0200ec0c3bb080b2eea0c0a0203bb00ec302e02c0e0c0bbb8302e0c20bb0380ec3082e082c0e03bb830e0c3b082c30e0c3b820b0c380eeeec0f02e02c20b820b082ef082c0b830e082f0c830eee03830ec30e0c3b830e0c3b0c3830eec320cb082e0c832c20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c832c20b820b082eef0c820b0ec3820f0e0c832f0eea00e020bb8023a023bc0a03b0c3830ec20b082e0c20bba0380ec20b0c3a08c20bbb0c382c20b820b082ec20b0e08c3b8230e0c3b0c3832ec320b2082cba0382c308e0c3b82308ec230a0c3b08c3a082c21bbbbb⟩

def LowPriceR5B64I30S11P108 : Quote := Quote.make 5 (Fr.frac 15 17) (Fr.frac 31 33) LowPriceR5B64I30S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 459 leaves
def LowPriceR5B64I30S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4597 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec03c03c03bbb082030ec0bb032eea00bc00ba0c03a0c203bbb0383080eec203b0830ee0c0b80b082ec20b082e082c20bbb820b0c383082ee0380ec3082e0c20bbb082c20b820b03830eec20c3b0832e0c3830ec30e0c3bb820b0c3830ee082c30e0bb0c3830ec320cb830e0b082eeec0f02e082c3820b082ef0c3820f0ee082c20b820b082ec320cb820b082e082c3b0c832ef082c820f2ea02c30380ee0c20bb830c23a023bc20b0c23a0c20bb082c20b82308ec20b082e08c3ba0c20b830ec20b0c3a08c23bb08c3830ec20b8320b08ec320cba082c30e0b8308ec20b0ca08c27bbbb⟩

def LowPriceR5B64I30S12P108 : Quote := Quote.make 5 (Fr.frac 15 17) (Fr.frac 31 33) LowPriceR5B64I30S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 486 leaves
def LowPriceR5B64I31S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 3883 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbb00c03bb0820c3b02eeea0203b0c200bb8203b0c203b820b03830eeec0e02830ef02c20b830e0c3b0c380b02eee0c20b83080eec0e0c3b083c20ba0c3830ec30e0c3bb820b0380ee082c0e03bb0c3830ec20b0e08c3b830e0c3b0c3830eeef082c0b830e02c3b0832ec320cb820b0e083c20bb0c832e0c3832c328320cb082ef0c832eea020b80a020bbc20b082c30e0c3ba082c30c3a0c20bbb082c0e03b820b0382ec30e0c3b0c3830ee0c3830ec30e0bb823082e0c3b082c20b82308eec320b08e082c3b082e082c3830ec20bba082c3082e0c3b8230382ec20b0c3a082c20bb0c832c20ba0c380ec230a0c27bbbbb⟩

def LowPriceR5B64I31S10P108 : Quote := Quote.make 5 (Fr.frac 31 33) (Fr.nat 1) LowPriceR5B64I31S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 475 leaves
def LowPriceR5B64I31S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 247 400, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c0c03bb08200ec20c3bb080b2eea0c0a0203bb00ec02e02c0e0c0bbb80e0c20bb0380ec3082e082c0e03bb830e0c3b082c30e0c3b820b0c380eeeec0b02e02c30e820b0830eef082c20b830e03c3b0c830eee03830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3a0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3832c20b8320b082eef0c820b0ec3820b0e0c832f0eea00e020bb8023a023bc0a03b0c3830ec20b082e08c20bba0380ec20b0c23a08c20bbb0c382c320b820b082ec20b08e082c3b820b08e0c3b0c3832ec320b2082c3ba0382c308e03b82308ec20b0a0c3b08c3a082c21bbbbb⟩

def LowPriceR5B64I31S11P108 : Quote := Quote.make 5 (Fr.frac 31 33) (Fr.nat 1) LowPriceR5B64I31S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
