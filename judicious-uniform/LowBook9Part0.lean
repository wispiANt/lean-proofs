module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 574 leaves
def LowPriceR8B115I73S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 22093 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc200b02ec202cbba800ec0383080eee080ec20b0c20b80b082ee0380ec20b0380ee082c30e0c3bbbb080ec0f02e8302e082c203bb082c20b820c3b082eec0b20820bc3b0e8203b0c38302ee0c383082ec20b082e082c20bbb0c3820b082ec320c3b820b082e082c20bb0c3820b0eee0c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b082e082c20bb08c3830ee082c20b820b08ec320cbbb082c820b2c2820b2082cb0eee8082e0280ef080ec30e082f082c30e0c3b820b0382ee80e03b082c30a0c3b820b082eec3082e0c3b082c20b8230ee0c3830ec30e0cbb08c3830ec320b8320b082ee082c20b8320bc20b0e0c3bb08c832c3820b2e820b0c20b80ee0c23b082c23830ec230e820b086eeeee⟩

def LowPriceR8B115I73S10P105 : Quote := Quote.make 8 (Fr.frac 73 42) (Fr.frac 74 41) LowPriceR8B115I73S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 601 leaves
def LowPriceR8B115I73S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 15681 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x300203bbc2080b02ec20cbba80f0280802eec200bb02c203b820c0bb0c20b820b080eeee02c0e03b82082f0c20b83082eec0b082e082c0e0c3bb03830ec30e02c20bb8302e02c20bb082c20b820b082eee080ec30e0c3b80e03b0c3830eec20b082e082c20bb082c20b820b082ee082c20b8308ec20b082e08c23bbbb0830ec0f0e820b082e0830ec20cbb082c3820b0eec20cb2830e082c20bb0c3830ee082c20b820b082ec30e08c3bb082c3820b0ee082c20b820b082ec30e0c3b820b0e0c3b0c832ec20b0e082c3bb082c820b2ee8020b8082ee00e80ef082c0a03b820b0382ec20b0c380ee0c2830ef0c3830ec30e0c3b820b082ee83082e0c23b0382c30a0b820b082eec30e0b082e082c23b08c832e0c3823c20bb08c832e80e0b0c382e0c3b0c82c3282309eeeee⟩

def LowPriceR8B115I73S11P105 : Quote := Quote.make 8 (Fr.frac 73 42) (Fr.frac 74 41) LowPriceR8B115I73S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 3717 leaves
def LowPriceR8B115I76S0P100Strip : Strip :=
  ⟨8, Fr.frac 76 39, Fr.frac 77 38, Fr.nat 0, Fr.frac 5933 1000, Fr.frac 1 512, Fr.frac 261899633 268435456⟩

theorem LowPriceR8B115I76S0P100StripPart64 : LowPriceR8B115I76S0P100Strip.Valid 0 8 0 8 :=
  LowPriceR8B115I76S0P100Strip.piece 0 8 0 8 0xe0203bb00e830280eec20b0c383082ee03830ec3082e02c20bbb082c30e0c3b8203b0c3830eec20b0380ee082c0e03bb0c3830ec20b0382e082c20bb830e0c3b082c20b820b082eee082c0e03b820b0380eec30e0c3b082c20b820b082ee0c3830ec20b082e082c20bbbb80e03b0c383082ee0c3830ec3082e0c20bbb082c0e03b820b03830eec30e0c3b082c20b820b082ee0c3830ec20b082e082c20bbb820b0c3830ee080ec30e0c3bb0c3830ec20b082e082c20bb830e0c0bb082c20b820b082eeeee820b0383082ee080ec3082e082c0e03bbb082c20b03830ee80e03b0c30e820b082eec30e0c0bb082c20b820b080eee0c20b820f082ec20b03830ee0380ec30e0c3bbb03830ec30e0c3b830e0c3b0c3830eec3082e0c20bb082c20b820b082ee02c20b820b082ec20b0380ee082c0e0c3bbb830e0c3b0c0b83082ee0c38302ec0b082e082c20bbb082c20b820b082ec203b0c3830ee03830ec30e0c3bb820b0380ee080ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeeee830e0c0bb082c203b820b03830eee0c20b80b082ec203b0c383082ee03830ec3082e082c20bbbb0c383082ec30e082f0c3830ee83082e02c20bb082c0e03b820b0c3830eeec3082e082c20bb082c20b820b03830eee083c20b83082e0c20bbc0e0c3b0c3830ee0c3820bc30e0c3bbb03830ec30e0c3b830e0c3b0c3830eec30e0c3b0c383082ee0c38302ec20b082e082c20bbb830e0c3b0c38302ee0c383082ec20b082e082c20bbb02c20b820b082ec20b082e082c203bb820b082e082c0e0c3bb0830ec30e0c3b830e0c3b0c3830eeeee820b082e082c20bb0380ec30e0c3b830e0c3b0c20b80b082eee082c0e0c3b8203b0c3830eec30e0c20bb082c20b820b082ee02c20b820b082ec20b082e082c0e0c3bbbb082c20b820b082ec20b082e082c0e0c3bb820b082e082c20bb080ec30e0c3b830e0c3b0c3830eeec20b082e0c2830ef082c20b8203b0c3830eee0c383082ec20b0c3a082c20bb80b082e082c20bb082c20b820b082eef03830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e02c20bbb830e0c3b0c38302ee082c0f082e80e0c3b0c3830eef0c20b820b082ec20b082e082c20bb820b082e083c203bb082c0e0c3b830e0c3b0c3830eeeee820b03830ee080ec30e0c3bb0c3830ec3082e02c20bb8302e0c20bb082c20b820b082eee0c3830ec30e0c0bb830e0c3b02c20b820b082eec20b082e082c20bb082c20b820b080eee082c20b820b082ec203b0c3830ee0c3830ec30e0c3bbbb082c20b820b082ec20b080ee080ec30e0c3bb820b082e082c0e0c3bb0c3830ec30e0c3b830e0c3b0c383082eeec30e0c3b0c3830ee0c3830ec3082e082c20bbb02c20b820b082ec30e082f0c3830ee820b082e082c20bb082c20b820b080eeee0c0b80b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b082e082c203bb080ec30e0c3b830e0c3b0c3830eee082c0e0c3b80e0c3b0c3830eec30e0c3b0c38302ee0c3830ec0b082e082c20bbbbb80e03b0c3830ee0c3830ec30e0c0bbb0c38302ec20b082e082c20bb80b082e082c20bb082c20b820b082eee0c3830ec3082e082c20bb83082e082c20bb082c20b820b082eec20b082e082c20bb082c203b8203b0c3830eee082c20b820b03830eec0e0c3b0c3830ee0c3830ec30e0c20bbbbb09c279c27079e79c71e71c79e71c279c2709e79e79eeeeee
    (by decide) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac]) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR8B115I76S0P100StripPart65 : LowPriceR8B115I76S0P100Strip.Valid 0 8 1 8 :=
  LowPriceR8B115I76S0P100Strip.piece 0 8 1 8 0xb0383080eec02e0c20bb00b83082ec0e03b0380ec20b0c20b83082ee082c3082e0c203bbb80e03b082c30380ee0c0e03bb8203b0c0e03b830380eeeee0c20b83082ec0e03b0380ec20b0380ee082c0e03bb80e03b082c0e03b820b0380eeee0c3830ec0e03b082c0e0c3b820b0c3830eee0380ec20b0c3830ee082c30e0c3bbbbb83082e0c20bb0c20b83082ec3082e0c20bb0380ec20b0c3830ee082c30e0c3bb80e03b082c30e0c3b820b0c3830eeee0c20b83082ec0e03b082c30e0c3b820b0c3830eee0380ec20b0c3830ee082c30e0c3bbbb83082e0c20bb0c20b83082ec0e03b082c30e0c3b820b0c3830eee0380ec20b0c3830ee082c0e03bbb83082e0c20bb0380ec20b0380ee082c0e03bb80e03b082c0e03b820b0380eeeeeee0c203b80b0380eec30380ee02c0e03bb0c20b83082ec3082e0c20bb0380ec20b0380ee082c0e03bb80e03b082c0e03b830382eee0c20b83082ec0e03b0c20b83082ee0380ec3082e0c20bbbb83082e0c20bb0c20b83082ec0e03b0c20b83082ee0380ec3082e0c20bbb83082e0c20bb0382c3082e0c20bb820b0c23830eeeee082c0e03b820b03830eec3082e082c20bb0c23830ec20b0c3830ee082c30e0c3bb830e0c3b082c30e0c3b820b0c3830eeee082c20b820b082ec30e0c3b082c0e03b820b0380eee0c3830ec20b0380ee082c0e03bbbbbba
    (by decide) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac]) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR8B115I76S0P100StripPart33 : LowPriceR8B115I76S0P100Strip.Valid 1 8 0 4 :=
  LowPriceR8B115I76S0P100Strip.piece 1 8 0 4 0x0
    (by decide) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac]) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR8B115I76S0P100StripPart17 : LowPriceR8B115I76S0P100Strip.Valid 0 4 1 4 :=
  LowPriceR8B115I76S0P100Strip.piece 0 4 1 4 0xc0e0c203bba02c300ec3080ee02c30e0c203bbba080ec20b0380ec0b03830ee080ec3082e0c0e03bbba0380ec203b03830ec0b03830ee082c30e0c20bbba0380ec20b0383c3082e0c0e03bba0380ec20b0383082ee082c3082e0c20bbbbbbbba
    (by decide) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac]) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR8B115I76S0P100StripPart9 : LowPriceR8B115I76S0P100Strip.Valid 1 4 0 2 :=
  LowPriceR8B115I76S0P100Strip.piece 1 4 0 2 0x0
    (by decide) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac]) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR8B115I76S0P100StripPart5 : LowPriceR8B115I76S0P100Strip.Valid 0 2 1 2 :=
  LowPriceR8B115I76S0P100Strip.piece 0 2 1 2 0x2eea
    (by decide) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac]) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR8B115I76S0P100StripPart3 : LowPriceR8B115I76S0P100Strip.Valid 1 2 0 1 :=
  LowPriceR8B115I76S0P100Strip.piece 1 2 0 1 0x0
    (by decide) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac]) (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac])
    (by decide +kernel)

def LowPriceR8B115I76S0P100 : Quote := LowPriceR8B115I76S0P100Strip.quote (by norm_num [LowPriceR8B115I76S0P100Strip,Fr.frac])
  (Strip.left (i := 0) (m := 1) (j := 0) (n := 1) (Strip.right (i := 0) (m := 2) (j := 0) (n := 1) (Strip.left (i := 0) (m := 2) (j := 0) (n := 2) (Strip.right (i := 0) (m := 4) (j := 0) (n := 2) (Strip.left (i := 0) (m := 4) (j := 0) (n := 4) (Strip.right (i := 0) (m := 8) (j := 0) (n := 4) LowPriceR8B115I76S0P100StripPart64 LowPriceR8B115I76S0P100StripPart65) LowPriceR8B115I76S0P100StripPart33) LowPriceR8B115I76S0P100StripPart17) LowPriceR8B115I76S0P100StripPart9) LowPriceR8B115I76S0P100StripPart5) LowPriceR8B115I76S0P100StripPart3)

-- 470 leaves
def LowPriceR8B148I91S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 15557 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x300c03bbc2080b02ec0cbba80f00e802802eec200bb02c203b820c0bb0c0b820b082eee02c0e03b82082f0c20b83082eec0b082e082c203bb080ec0e0c3b830e0c3b0c3830eee082c30e0c3b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec30e80b02e082c20bb0c80b2ec20b28320c3b082e0c3830ec20cbb082c3820b0ee0c3830ec20b830e0cb082ec20b0e0cbb082c8232ee8020b8082ee00e80ef082c0e03b820b082ec20f0382e0c380ef0c382c320b820f082ee83082e0c23b082c20b82308eec20b08e08c3b0c82e0c823c23b0c832e820b0c382e0c3b082c3282309eeeee⟩

def LowPriceR8B148I91S11P106 : Quote := Quote.make 8 (Fr.frac 91 57) (Fr.frac 23 14) LowPriceR8B148I91S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 515 leaves
def LowPriceR8B148I91S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10321 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0202c20c0bbbc2080b0ec0bba82080ef0308302ee80b02c0f0380ee820b0c20b820b082eeec0b082e080ec30e02c20bbb0830ec20c3b80b082e082c20bb082c0b820b082eee0c20b820b082ec20b0830ee03830ec30e0c3bb820f082e0c20b8308ef0c3830ec30e0c3b80e082f0c382eec30e0c3b0c3830ee0c3830ec30e0c3bb0832c20b8320cb082ee0c3830ec30e0c3b830e0b0c82ec320b082e082c23bbb082c28320c3b082ec32820b0e082c3b082e0c3832c20bb082ee820b082c3082e0c20bb8230c382ee0c308e80ef0c380ec2308e0c3b820b082ec20f082e082f08c3832e823082e0c3b08c23832ec20b0e0c3b082e82308e03b08c2836eeee⟩

def LowPriceR8B148I91S12P106 : Quote := Quote.make 8 (Fr.frac 91 57) (Fr.frac 23 14) LowPriceR8B148I91S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 583 leaves
def LowPriceR8B148I95S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 11027 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc200b02ec202cbba802c0383080eee080ec0b0c0b83082ee0380ec20b0380ee082c30e0c3bbbb080ec0b02e8302e082c203bb082c30e820c3b0832eec0b20832c3b02e8203b0c38302ee0c383082ec20b082e082c20bbb0c3820b082ec320c3b820b082e082c20bb082c3820b0eee0c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b082e082c20bb082c38230ee082c20b820b08ec30e0cbbb082c820b2c2820b2082cb0eee8082e0280ef080ec30e0c3b082c30e0c3b820b0382ee80e03b082c20f082e820b082eec23082e0c23b082c20b82308ee0c3830ec30e0c3bb082c3830ec320b8320b082ee082c20b82308ec20b0e0c3bb08c832c38320b0ee820b0c20b80ee0c23b082c2830ec230e820b086eeeee⟩

def LowPriceR8B148I95S10P105 : Quote := Quote.make 8 (Fr.frac 95 53) (Fr.frac 24 13) LowPriceR8B148I95S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 614 leaves
def LowPriceR8B148I95S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3891 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x300203bbc2080b02ec202cbba80f0280802eec200bb02c203b820c0bb0c20b820b080eeee02c203b820b0c20b83082eec0b082e082c0e0c3bb03830ec30e02c20bb8302e02c20bb082c20b820b082eee080ec30e0c3b80e03b0c3830eec20b082e082c20bb082c20b820b082ee082c20b83082ec20b082e082c23bbbb08302ec0b0e820b082e0830ec20cbb082c2820b0eec20cb280b0e082c20bb0c380b0ee082c20b820b082ec20b0e082c3bb082c20b820b082ee082c20b820b082ec20b0e0c3b820b08e0c3b0c3832ec20b0e082c3bb082c820b2ee8020b8082ee00e80ef082c3082e820b0382ec20b0c380ee083c20bb0c3830ec30e0c3b820b082ee83082e0c23b0382c2308e820b082eec30e0b082e082c23b08c3832e0c382c20bb08c832e820b0c382e0c3b0c82c3282309eeeee⟩

def LowPriceR8B148I95S11P105 : Quote := Quote.make 8 (Fr.frac 95 53) (Fr.frac 24 13) LowPriceR8B148I95S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1885 leaves
def LowPriceR8B148I98S0P102Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 29969 5000, Fr.frac 1 256, Fr.frac 255547691 268435456,
    0xbba80030800eee80b0c0b00b830380eee8203b02c20b0c0b83080eee8203b02c0b03830ee820b0c30e83082eeeeee802c0e020bb03802ec0e03b082c30380ee0c0e03bb80e03b02c0e03b820b0380eeee038302ec0e03b082c0e0c3b820b0c3830eee0380ec20b0c3830ee082c30e0c3bbbb83082e0c0e03bb0c20b83082ec0e0c3b082c30e0c3b820b0c3830eee0c3830ec20b0c3830ee082c30e0c3bbb83082e02c203bb0c3830ec20b0c3830ee082c30e0c3bb8302e0c20bb082c30e0c3b820b0c3830eeeeee80e0203bb00e83080eec20b03830ee0380ec302e0c20bbb082c0e03b820b03830eec3082e0c20bb082c30e0c3b820b0c3830eee0c20b83082ec203b0c3830ee0380ec30e0c3bbb8203b0c3830ee03830ec30e0c0bbb0c20b820b082ec0e03b0c3830ee03830ec30e0c3bb820b082e082c0e03bb0c3830ec30e0c3b830e0c3b0c38302eeeee80b03802ee082c3082e02c203bbb082c20b080ee8203b0c30e83082eec30e0c3b0c20b80b082ee0c383082ec20b082e082c0e0c3bbb082c0e0c3b8203b0c3830eec30e0c3b0c20b83082ee0c3830ec20b082e082c20bbb830e0c3b0c3830ee0c3830ec30e0c20bbb0c20b80b082ec20b082e082c203bb820b082e082c20bb082c0e0c3b80e0c3b0c3830eeeee80e0c3b082c20b820b0380eee0c20b83082ec20b0c3830ee0380ec3082e0c20bbbb0c3830ec0e082f0c3830ee8302e0c20bb082c20b820b0380eeec30e0c0bb082c20b820b082ee02c20b830a0c3bc20b03830ee03830ec30e0c3bbb082c0e0c3b80e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c0bbb830e0c3b0c3830ee0c3830ec30e0c20bbb0c38302ec0b082e082c20bb820b082e082c20bb082c20b820b03830eeeee80b082e082c20bb082c30e0c3b80e03b0c38302eee082c203b820b03830eec30e0c3b0c20b820b082ee0c0b83082ec20b082e082c203bbbb0c20b83082ec20b0c3a082c20bb820b082e082c20bb082c0e03b8203b0c3830eeec302e03c20bb082c20b820b082ee0c3830ec202f03830ee830e0c20bb082c20b820b082eef082c203b80e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb830e0c3b0c3830ee0c3820bc30e0c20bbb0c3830ec302e082c20bb80b082e082c20bb082c20b820b080eeeee820b082e082c0e0c3bb03830ec30e0c0bb830e0c3b0c20b820b082eee080ec30e0c3b830e0c3b0c383082eec302e02c20bb082c20b820b082ee082c20b820b082ec20b080ee080ec30e0c3bbbb1c279c2709e79c271c29e709c279c1e71c79e7a79eeeeeeee⟩

def LowPriceR8B148I98S0P102 : Quote := Quote.make 8 (Fr.frac 49 25) (Fr.frac 99 49) LowPriceR8B148I98S0P102Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 241 leaves
def LowPriceR8B205I135S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 45873 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800b0c03b080b0ee80e020bb02802ec20cb0e83082e0c20bb082c2820b0eeee830802ec30380ee02c0e0c3bb082c20b820b082ec20b0e082c3b820b082e082c20bb082c3820b0eee8082e020bb0c30e83082ec20b082e082c20bb082c3820b0ee83082e0c23b0c280ec20b0e820b0c286eeeeee⟩

def LowPriceR8B205I135S7P114 : Quote := Quote.make 8 (Fr.frac 27 14) (Fr.frac 136 69) LowPriceR8B205I135S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 31 leaves
def LowPriceR8B25I16S8P200Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 5221 625, Fr.frac 8280361 134217728, Fr.nat 0,
    0x28000ee80082e8300e83081eeeeee⟩

def LowPriceR8B25I16S8P200 : Quote := Quote.make 8 (Fr.frac 16 9) (Fr.frac 17 8) LowPriceR8B25I16S8P200Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 438 leaves
def LowPriceR8B301I190S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 15533 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x30003bbc2080b02ec20cbba80f0280802eec200bb02c20b8203b0c0b80b082eee0c203b820f0c38302eec3082e082c20bb082c20c3b80e0c3b0c3830eee082c0e03b820b0382ec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec30e80b02e082c20bb0c80b0eec20b2820c3b082e0c3830ec20bb082c3820b0ee0c3830ec20b8320b082ec20b0e08cbb082c820b2ee8020b8082ee00e80ef082c20b83082ec20b082e0c280ef082c20b820b082ee83082e03b082c20b82308eec20b082e08c3b0c82e0c823c20bb0c832e820b0c382e0c3b082c3282309eeeee⟩

def LowPriceR8B301I190S11P107 : Quote := Quote.make 8 (Fr.frac 190 111) (Fr.frac 191 110) LowPriceR8B301I190S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
