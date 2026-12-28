module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 504 leaves
def LowPriceR6B115I69S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4583 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbb0202c20c3bbc208202c3bc0cbba80e03808ef0300ee80b0c203b8300b83082eeec302e02c20c3bb082c20c3b830e02c20bb02c0b820b082eee03830ec3082e082c20bb80e03b083c0e03ba0380ec3082e0c20bbbc20b082e03830ec30e0c3bb082c20b830e0c3b082ee0c3830ec30e0c3b830e082f0c382ec30e0c3b082e0c82c20bbbb0832c20b830e082c3b082ec20cb820b0e082c3b0c832e082c38230ec20bb0c832ee8203b082c3082e0c20bb820b0380eee08c308e808ef0382c30e0c3b820b0c382ec2308e0c3b083c23a0c382c20bb820b082e0c23b082c20b8230eec30e0cb082e0c832f0c82e80e0b0c82e0c3b082c38309eeeee⟩

def LowPriceR6B115I69S11P108 : Quote := Quote.make 6 (Fr.frac 3 2) (Fr.frac 14 9) LowPriceR6B115I69S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 767 leaves
def LowPriceR6B115I71S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 12401 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xb0003bbc208202c0bbc202cbba802f00e803802eec03b0c203b8203b0c0b820b080eeee0c203b830c3a0c203bbc3082e082c203bb080ec30e0c0bb830e0c0bb02c20b820b082eee082c30e0c3b8203b0c3830eec3082e02c20bb082c20b820b082ee082c20b823082ec20b082e082c20bbbbb08302ec202c3b820b082e03830ec30e0c3bb082c20b820c3b082eec20b20c832cb8302e082c20bb02c3820b082ee082c20b820b082ec20b082e082c20bbb0c3830ec20b820b0e082c3b0832ee082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b0eec20b0e0c3b082e0c3832c20bbb0c832c8320cb2ee83020b83082ee0c3082e808ef0c0e03b830380eec20b0c3a082c20bb0c23830ec20b082e0c3ba082c20b83082ec20b0c3a082c20bbb83082e0c20bb0c23830ec20b082e0c3b80e0b0c382eec20b08e0c3b0c3830ee0c3830ec320bb0c82c20b820b0ee08c2830ec30e820b082ef0c82c820b2e830e03b082c20b830ee08c23b082c3830ec20b820b086eeeee⟩

def LowPriceR6B115I71S10P105 : Quote := Quote.make 6 (Fr.frac 71 44) (Fr.frac 72 43) LowPriceR6B115I71S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 791 leaves
def LowPriceR6B115I71S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8939 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbb0202c20c0bbbc208202c0bbc0cbba80e03808ef0300ee80b0c0a00bb80b020b83082eeec302e080ec0e0c20bbb0830ec20c0bb80b082e080ec20c3bb082c20b830e0c3b0c3830eeee0c383082ec20b0830ee0380ec30e0c3bb830a0c20bb0c3830ec3082e0c20bba0c20b83082ec20b0c23a082c20bbbc30e0c3b0c3820b082ee02c20b820b082ec20b082e082c20bbb02c0b820b082ec30e082c3b820b082e082c20bb082c20b820b082eee082c20b820b082ec20b082e082c20bb820b082e08c23b082c20b82308eec20b082e082c20bb082c38230ee082c23830ec30e0c3bbbb080b0ec20b820b02e0832c20bb0c832ec320cb830e0c3b082e0c3830ec20bb0c832e0c3832c20b8320b082ec320cbb0c832ee8203b082c3082e0c20bb820b0c2380eee08c3082e808ef0c20b830ec20b082e082c20bb830e03b08c20b830eec20b0c3a082c20bb0c3832c320ba082c20b830ec230a0cbb820b0382e08c20bb0c382c20b820b08eec20b0e0c3b0c82e082c2832f0c832e830e0b0c382e0c3b082c20b82309eeeee⟩

def LowPriceR6B115I71S11P105 : Quote := Quote.make 6 (Fr.frac 71 44) (Fr.frac 72 43) LowPriceR6B115I71S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 509 leaves
def LowPriceR6B115I74S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1313 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc2080f02ec202cbba802f028080eec0b00b80b038302eee00b83080eec0e0c0bb02c20b820b03830eee0c20b83082ec203b0c3830ee0380ec30e0c3bbbb080ec20c3b8302e082c20bb082c0b820b082eec320c832f0e820c3b0c3830ee0c3830ec30e0c3bb0c832c20b830e0c3b082ee0c3830ec30e0c3b830e0c3b0c3830eec30e0cb082e0c832c20bbb0c832c8320cb2ee800b8082ee0c08e03bb020b83082ec20b082e0c280ef0380ec30e0c3b820b0c382ee83082e03b0382c30a0c3b820b082eec30e0c3b0c3832e0c82c20bb082c23820b0ee082c23820bc30e0cbb0c82c820b2e80e0b08c20b830ee0c23b08c3830ec30e820b086eeeee⟩

def LowPriceR6B115I74S10P108 : Quote := Quote.make 6 (Fr.frac 74 41) (Fr.frac 15 8) LowPriceR6B115I74S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 537 leaves
def LowPriceR6B115I74S9P108Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 17233 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0xbc0302ec202c3bba800ec080ee080ec3080ee082c302e0c20bbbb02c203b80e0c0bb0c0b820b082eec0f0e02c3820b0ef0832e83082e082c0e0c3bb0830ec30e0c3b830e0c3b0c3830eee080ec30e0c3b80e0c3b0c38308eec3082e082c20bb082c3820b0ee082c20b820b082ec20b0e08c3bbb0832c20b8320cb082ec20b8320cb082e0c832c20bb082eee8080ee00e03bb082c0e082f0c20b83082ee8203b082c0a03b820b0382eec30e0c3b0c3830ee0c380ec30e0c3bb082c23830ec30e0c3b830e0c3b0c3832ee082c30e0b830a0c3bc320b082e082c23bb0c82c3820b0ec20b8230e0cb08ee80e0b08c20b8308ee08c0e0bb0382c20b820b082ec3208f02e830e0b0c3831eeeeee⟩

def LowPriceR6B115I74S9P108 : Quote := Quote.make 6 (Fr.frac 74 41) (Fr.frac 15 8) LowPriceR6B115I74S9P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 244 leaves
def LowPriceR6B115I75S7P120Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 3493 1250, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc03bba8000bb02c202f0832e80e0c203bb0380ec320cb8302e0c20bb02c820b2eee803b00e8082ec0b03830ee080ec30e0c3bb02c20b820b082ec20b2082cb820b082e082c20bb082c820b2ee830380ee0c0e03bb082c30e820b082ec20b082e08c20bb08c832e820b082e0c23b0382c30e820b086eeeeee⟩

def LowPriceR6B115I75S7P120 : Quote := Quote.make 6 (Fr.frac 15 8) (Fr.frac 76 39) LowPriceR6B115I75S7P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 215 leaves
def LowPriceR6B115I75S9P120Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 19489 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0x3c00ec20c3bba802c02e0c0e0c0bbb0383082ec2082f02e8203b0c3830ee03830ec30e0c3bb0c832c38320cb0eee802e020bb0c3082e80b0280eec30e0c3b0c3830ee0c3830ec30e0c3bb0c832c38320b0ee820b0380ee0c23b082c32830ec20b0e830e0b0c2836eeeee⟩

def LowPriceR6B115I75S9P120 : Quote := Quote.make 6 (Fr.frac 15 8) (Fr.frac 76 39) LowPriceR6B115I75S9P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 925 leaves
def LowPriceR6B148I90S11P104Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8741 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbb0202c20c0bbbc208202c0bbc0cbba80e00b808ef030802ee80b0c0a020bb820b0c203b830380eeeec302e080ec302e02c20bbb0830ec30e02c0bb820b082e03830ec30e0c3bb080ec20b830e02c0bb0c3830eeee0c20b820b080eec203b0c3830ee0c3830ec0b082e082c20bbb830c3a02c20bb0c20b83082ec20b082e082c20bba082c20b820b082ec0e03b083c20ba082c30e0c3bbbc302e082c20bb082c20b820b082ee082c20b820b082ec20b082e03830ec30e0c3bbb082c20b820b082ec20b02e082c20bb820b082e082c20bb082c20b820b082eee082c0e03b820b082ec30e0c3b0c3832e082c20bb820b082e083c20bb082c20b820b082eec20b082e082c20bb082c20b820b0ee082c20b8230ec230e0c3bbbb0c80b0ec20b820b082e0c830ec20bb0c832ec320cb830e0c3b082e0c3830ec20bb0c832e0c3830ec20b8320b082ec320cbb0c832ee80e03b082c30380ee0c20bb820b0c20b830eee08c23082e808ef08c20b83082ec20b0382e082c20bb8308e0c3b082c20b8308eec30e0b08c3a082c20bb0c3830ec320ba082c20b8230ec230a0cbb80e0b0c382e082c20bb0c382c20b820b08eec20b0e0c3b0c82e082c2832f0c832e830e0b0c382e0c3b082c20b82309eeeee⟩

def LowPriceR6B148I90S11P104 : Quote := Quote.make 6 (Fr.frac 45 29) (Fr.frac 91 57) LowPriceR6B148I90S11P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 577 leaves
def LowPriceR6B148I93S10P107Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 12627 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc20820c0bbc202cbba802f028080eec03b0c0b8203b0383082eee0c0b830380eec30e0c20bb082c203b8203b0c3830eee02c20b820b0380eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec20c3b80b082e082c20bb082c0b820b082eec20b20832cb830e0c3b0c3830ee0c380b082ec30e02c3bb0c830ec20b830e0c3b082ee082c20b820b082ec20b0e08c3b82308e0c3b0c3830eec30e0cb082e0c832c20bbb0c832c8320cb2ee83020b83082ee03082e808ef0c20b83082ec20f0382e0c20b830ef0c3830ec30e0c3b80e082f0c382ee83082e0c23b0c380ec30e0c3b820b082eec30e0c3b0c3832e0c382c20bb082c23820b0ee083c23820bc30e0cbb0c82c820b2e80e0b08c20b830ee08c23b08c3830ec30e820b086eeeee⟩

def LowPriceR6B148I93S10P107 : Quote := Quote.make 6 (Fr.frac 93 55) (Fr.frac 47 27) LowPriceR6B148I93S10P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 584 leaves
def LowPriceR6B148I93S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 2253 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c0bbbc208202c0bbc0cbba820380ef000ee830302e8300b8082eeec02e02c20c3bb082c20c3b8302e082c20bb02c20b820b082eee03830ec0b082e082c203bb83082e0380ef082c30e0c3b82082f0c3830eeec203b03830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbb0830ec20b820b02e082c20bb0c832ec320cb820cb082e0c832c20bb0c832e0c832c20b820b08ec320cbb0c832ee820b082c3082e0c20bb8230380eee0c308e808ef0380ec3082e0c23b820b0c380eec30e082f0c382e0c3830ef0c82c20b820f08ee820b082e08c23b082c20b82308eec20b0e0c3b082e0c83c23b0c832e80e0b0c382e0c3b082c3282309eeeee⟩

def LowPriceR6B148I93S11P107 : Quote := Quote.make 6 (Fr.frac 93 55) (Fr.frac 47 27) LowPriceR6B148I93S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 3953 leaves
def LowPriceR6B148I98S0P102Strip : Strip :=
  ⟨6, Fr.frac 49 25, Fr.frac 99 49, Fr.nat 0, Fr.frac 1389 400, Fr.frac 1 256, Fr.frac 258580479 268435456⟩

theorem LowPriceR6B148I98S0P102StripPart256 : LowPriceR6B148I98S0P102Strip.Valid 0 16 0 16 :=
  LowPriceR6B148I98S0P102Strip.piece 0 16 0 16 0x203b0c20b80b082ee038302ec20b0380ee082c30e0c20bbbb02830ec0e0c3b0c38302ee8302e0c20bb082c3082e820b0c3830eeec20b082e082c20bb0380ec30e0c3b830e0c3b0c3830eee082c0e0c3b82082f0c3830eec30e0c3b0c3830ee0c3830ec3082e02c20bbbb0c3830ec0b082e082c20bb830e0c20bb082c20b820b082eec20b080ee082c0e03bb0c3830ec30e0c3b830e0c3b0c3830eee082c30e0c3b80e03b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb80b082e082c20bb082c20b820b0380eee082c20b820b082ec203b0c3830ee0c3830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c38302ee0c3830ec3082e02c20bbb830e0c3b0c3830ee0c3830ec30e0c3bb0c383082ec20b082e082c20bb80b082e082c20bb082c20b820b082eeeee83082e082c20bb080ec30e0c0bb80e0c3b0c20b80b082eee082c203b820b03830eec30e0c0bb082c20b820b082ee0c20b80b082ec20b080ee082c0e0c3bbbb082c20b820b082ec30e0380ef082c20b820f082ee820b082e082c0e03bb0c3830ec302e0c20bb830e0c3b02c20b820b082eeec20b03830ee03830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3820bc30e0c3b820b082e082c20bbc30e0c3b0c0b80b082ee0c0b80a0c3bc20b082e082c20bbbb0c3830ec3082e082c20bb8302e02c20bb082c20b820b082eec20b082e082c20bb082c20b820b03830eee082c20b820b03830eec0e0c3b0c3830ee0c3830ec30e0c3bbb820b082e082c20bb082c20b820b03830eee082c20b820b03830eec0e0c3b0c3830ee0c3830ec30e0c3bbb03830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c0bb830e0c20bb082c20b820b082eeeee820b0c3830ee0380ec30e0c3bb0c0b83082ec20b082e082c20bb80b082e082c20bb082c20b820b080eeee0c3830ec3082e0c20bb830e0c0bb082c20b820b082eec20b082e082c20bb082c0e0c3b80e03b0c3830eee082c203b820b03830eec30e0c3b0c3830ee0c3830ec3082e02c20bbbbb082c203b820b0c3830eec30e0c3b0c2830ee0c3830ec3082e02c20bbb80e03b0c3830ee0c3830ec30e0c3bb0c383082ec20b082e082c20bb80b082e082c20bb082c20b820b082eeec0e0c3b0c3830ee082c30e820b082ef0c3830ec30e0c3b830e0c3b0c3830eee082c20b820b082ec20b03c20ba080ec30e0c3bb820b082e082c0e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeef0c3830ec302e02c20bb8302e082c20bb082c20b820b082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b080ee03830ec30e0c3bbb820b082e083c20bb082c20b820b0830eee0c38302ec0e082f0c3830ee83082e082c20bb082c20b820b082eef080ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb830e0c3b0c3830ee0c3820bc30e0c3bb0c3830ec30e0c3b830e0c3b0c0b820b082eeeee830e0c3b0c20b80b082ee0c383082ec20b082e082c20bbb082c20b820b082ec20b082e082c203bb820b082e082c20bb082c0e0c3b80e0c3b0c3830eeee02c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b03830eeec20b080ee080ec30e0c3bb0c3830ec30e0c3b830e0c3b0c383082eee03830ec30e0c3b830e0c3b0c3830eec30e0c0bb082c20b820b082ee02c20b820b082ec20b082e082c20bbbbb079c71e79c71e71c79e79c2709e709c279e709c279c709e709c279e9e79eeee
    (by decide) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac]) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR6B148I98S0P102StripPart257 : LowPriceR6B148I98S0P102Strip.Valid 0 16 1 16 :=
  LowPriceR6B148I98S0P102Strip.piece 0 16 1 16 0x30c20ba082c03a0c20bbb03830ec3082e082c203bb830e0c20bb082c0e0c3b8203b0c3830eeec30e0c3b0c20b83082ee0c3830ec3082e082c20bbb082c30e0c3b820b0c3830eec302e0c20bb082c0e03b820b0380eee0c20b83082ec20b0380ee082c0e03bbb80e03b0c3830ee0380ec30e0c3bb0c20b83082ec20b0380ee082c0e03bb83082e0c20bb082c0e03b820b0380eeeee0c3830ec20b082e082c20bb83082e0c20bb082c0e03b820b0c3830eeec30e0c3b0c3830ee0c3830ec30e0c3bb0c20b83082ec20b0380ee082c0e03bb820b082e082c20bb082c30e0c3b820b0c3830eeee0c3830ec30e0c3b830e0c3b0c20b83082eec20b082e082c20bb082c30e0c3b80e03b0c3830eee082c20b820b082ec0e03b0c3830ee0c3830ec30e0c3bbbbba
    (by decide) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac]) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR6B148I98S0P102StripPart129 : LowPriceR6B148I98S0P102Strip.Valid 1 16 0 8 :=
  LowPriceR6B148I98S0P102Strip.piece 1 16 0 8 0x82e0c0e020bbb
    (by decide) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac]) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR6B148I98S0P102StripPart65 : LowPriceR6B148I98S0P102Strip.Valid 0 8 1 8 :=
  LowPriceR6B148I98S0P102Strip.piece 0 8 1 8 0x203b0c203b80b038302eec3082e02c0e03bb0c20b83082ec0e0c3b082c0e0c3b820b0c3830eee0c38302ec20b0c383082ee080ec3082e0c20bbbb83080ee082c0e03bb0c20b83082ec0e03b0c20b83082ee0380ec3082e0c20bbb83082e0c20bb03830ec3082e0c20bb830e0c3b082c20b820b082eeeee082c30e0c3b8203b0c20b83082eec20b03830ee082c30e0c3bb0c20b820b082ec30e0c3b082c20b820b082ee0c3830ec20b082e082c0e03bbb820b080ee082c0e03bb0c3830ec20b0380ee082c0e03bb830e0c3b082c0e03b820b0380eeeee080ec30e0c3b80e03b0c383082eec20b0380ee082c0e03bb0c3830ec20b0380ee082c0e03bb830e0c3b082c0e03b820b0380eeee082c0e03b820b0c3830eec30e0c3b082c0e03b820b0380eee0c3830ec20b0380ee082c0e03bbbbbba
    (by decide) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac]) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR6B148I98S0P102StripPart33 : LowPriceR6B148I98S0P102Strip.Valid 1 8 0 4 :=
  LowPriceR6B148I98S0P102Strip.piece 1 8 0 4 0xb
    (by decide) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac]) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR6B148I98S0P102StripPart17 : LowPriceR6B148I98S0P102Strip.Valid 0 4 1 4 :=
  LowPriceR6B148I98S0P102Strip.piece 0 4 1 4 0x2c303c0e0c203bba080ec20b0c3080ee820b0c0b83082eee038302ec203b0c0e03b820b0c383082eee038302ec20b0c20b83082ee0380ec30380ee082c0e03bbbbbba
    (by decide) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac]) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR6B148I98S0P102StripPart9 : LowPriceR6B148I98S0P102Strip.Valid 1 4 0 2 :=
  LowPriceR6B148I98S0P102Strip.piece 1 4 0 2 0x0
    (by decide) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac]) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR6B148I98S0P102StripPart5 : LowPriceR6B148I98S0P102Strip.Valid 0 2 1 2 :=
  LowPriceR6B148I98S0P102Strip.piece 0 2 1 2 0xeeea
    (by decide) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac]) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR6B148I98S0P102StripPart3 : LowPriceR6B148I98S0P102Strip.Valid 1 2 0 1 :=
  LowPriceR6B148I98S0P102Strip.piece 1 2 0 1 0x0
    (by decide) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac]) (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac])
    (by decide +kernel)

def LowPriceR6B148I98S0P102 : Quote := LowPriceR6B148I98S0P102Strip.quote (by norm_num [LowPriceR6B148I98S0P102Strip,Fr.frac])
  (Strip.left (i := 0) (m := 1) (j := 0) (n := 1) (Strip.right (i := 0) (m := 2) (j := 0) (n := 1) (Strip.left (i := 0) (m := 2) (j := 0) (n := 2) (Strip.right (i := 0) (m := 4) (j := 0) (n := 2) (Strip.left (i := 0) (m := 4) (j := 0) (n := 4) (Strip.right (i := 0) (m := 8) (j := 0) (n := 4) (Strip.left (i := 0) (m := 8) (j := 0) (n := 8) (Strip.right (i := 0) (m := 16) (j := 0) (n := 8) LowPriceR6B148I98S0P102StripPart256 LowPriceR6B148I98S0P102StripPart257) LowPriceR6B148I98S0P102StripPart129) LowPriceR6B148I98S0P102StripPart65) LowPriceR6B148I98S0P102StripPart33) LowPriceR6B148I98S0P102StripPart17) LowPriceR6B148I98S0P102StripPart9) LowPriceR6B148I98S0P102StripPart5) LowPriceR6B148I98S0P102StripPart3)
end AllColours.Bounded.Block
