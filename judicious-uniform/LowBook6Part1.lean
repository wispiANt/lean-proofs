module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 4886 leaves
def LowPriceR5B148I98S0P104Strip : Strip :=
  ⟨5, Fr.frac 49 25, Fr.frac 99 49, Fr.nat 0, Fr.frac 5971 2500, Fr.frac 1 256, Fr.frac 130055181 134217728⟩

theorem LowPriceR5B148I98S0P104StripPart1024 : LowPriceR5B148I98S0P104Strip.Valid 0 32 0 32 :=
  LowPriceR5B148I98S0P104Strip.piece 0 32 0 32 0x20b082e082c0e03bb0c3830ec3082e082c20bb830e0c20bb082c20b820b082eee082c30e0c3b80e03b0c383082eec3082e082c20bb082c203b820b03830eee082c20b820b082ec203b0c3830ee03830ec30e0c0bbbbb082c203b820b03830eec30a0c3b082c0e0c3ba0c3830ec30c3a082c20bbb820b0c3830ee0380ec30e0c3bb0c383082ec20b082e082c20bb83082e082c20bb082c20b820b082eeec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c20bb830e0c0bb082c20b820b082eee082c30e820b080eec0b082e082c20bb082c20b820b082ee820b03830ee0380ec30e0c3bb0c2830ec20b0830ee830e0c3b02c30e820b082eeef082c20b820b082ec20b082e082c20bb820b082e082c20bb082c203b8203b0c3830eeec20b03830ee03830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb820b080ee080ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c383082ee0c383082ec20b082e082c20bbb830e0c3b0c380b082ee0c0b80b082ec20b082e082c20bbb082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b080eeeeee830e0c3b0c383082ee0c3830ec0b082e082c20bbb082c20b820b082ec20b082e082c0e03bb820b082e082c20bb080ec30e0c3b80e0c3b0c3830eeee0c0b83082ec20b082e082c20bb820b082e082c20bb082c20b820b080eeec20b080ee082c30e0c3bb0c3830ec30e0c3b830e0c3b0c20b80b082eee03830ec30e0c3b830e0c3b0c3830eec30e0c20bb082c20b820b082ee02c20b820b082ec20b082e082c20bbbbb0c3830ec30e0c3b830e0c3b0c3830eec302e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb830e0c3b0c20b80b082ee0c383082ec20b082e082c20bbb082c20b820b082ec20b082e082c20bb820b082e082c20bb082c203b820b0c3830eeeec20b0c3a082c20bb0c3830ec3082e082c20bba082c20b820b080eec0a0c3b082c20ba0c3830ec30a0c3bbb082c20b820b082ec20b082e082c20bb820b082e082c20bb082c203b80e0c3b0c3830eeec20b082e080ec0e0c3bb03830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbba082c30e0c3b80e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c0bbb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec0b082e082c20bb83082e02c20bb082c20b820b082eeec303a0c20bb0c3830ec30e0c3ba082c20b820b082ec20b0c3a082c20bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec302e02c20bbba082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b0c3a082c203bb02c20b820b082ec20b082e082c20bba080ec30e0c3b80e0c3b0c3830eec30a0c3b082c20ba0c3830ec30a0c3bbbbb80b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb082c20b820b080eec0e0c3b0c3830ee0c3830ec30e0c3bb820b0c3830ee03830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c0b80b082eeee082c20b820b082ec20b0380ee080ec30e0c3bb820b082e082c0e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeec30e0c3b0c3830ee0c3830ec30e0c0bbb0c383082ec20b082e082c20bb80b082e082c20bb082c20b820b082eee0c3830ec3082e082c20bb83082e02c20bb082c20b820b082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c0e0c3bbbbb1c79c71e79c2709e709c279e79c2709e709c0e79e70c39c30e79c30e70c0b9e79e79eee
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR5B148I98S0P104StripPart1025 : LowPriceR5B148I98S0P104Strip.Valid 0 32 1 32 :=
  LowPriceR5B148I98S0P104Strip.piece 0 32 1 32 0x3082e0c20bb0c3820bc3082e082c20bba0c20b820b082ec203b0c2830ee0380ec302e0c20bbbb082c0e03b8203b0c3830eec30e0c3b0c3830ee0c3830ec30e0c0bbb80e0c3b0c3830ee082c30e820b082ef0c3830ec3082e082c20bb83082e02c20bb082c20b820b082eeec3082e02c20bb082c20b820b082ee082c20b820b082ec20b080ee082c30e0c3bbb080ec30e0c3b80e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c20bb830e0c3b0c20b820b082eeee082c20b820b080eec0e03b0c3830ee0c3830ec30e0c3bb820b0c3830ee03830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeec30e0c3b0c3830ee0c3830ec30e0c3bb0c383082ec20b082e082c20bb80b082e082c20bb082c20b820b082eee0c3830ec3082e02c20bb8302e0c20bb082c20b820b082eec20b082e082c20bb082c20b820b080eee082c20b820b082ec20b0c3830ee03830ec30e0c3bbbbba
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR5B148I98S0P104StripPart513 : LowPriceR5B148I98S0P104Strip.Valid 1 32 0 16 :=
  LowPriceR5B148I98S0P104Strip.piece 1 32 0 16 0xe03b082c203b820b03830eee0c20b83082ec20b0c383082ee0380ec3082e082c20bbbb
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR5B148I98S0P104StripPart257 : LowPriceR5B148I98S0P104Strip.Valid 0 16 1 16 :=
  LowPriceR5B148I98S0P104Strip.piece 0 16 1 16 0x20b02c203ba082c30c3a0c20bbb0c38302ec20b080ee082c0e0c3bb83082e083c20bb080ec30e0c3b830e0c3b0c38302eeec30e0c3b0c20b80b082ee0c3830ec20b082e082c20bbb082c30e0c3b80e03b0c3830eec30e0c3b082c20b820b082ee0c383082ec20b082e082c20bbb80e0c3b0c3830ee0c3830ec30e0c3bb0c20b83082ec20b082e082c20bb83082e02c20bb082c0e03b820b0380eeeee0c20b83082ec20b0380ee082c30e0c3bb820b082e082c20bb080ec30e0c3b80e0c3b0c3830eeec30e0c3b0c3830ee0c3830ec30e0c20bbb082c20b820b082ec20b03830ee082c30e0c3bb820b082e082c20bb080ec30e0c3b80e03b0c3830eeee0c3830ec3082e02c20bb830e0c0bb082c20b820b082eec20b082e082c20bb03830ec30e0c3b830e0c3b0c3830eee082c0e03b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbbba
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR5B148I98S0P104StripPart129 : LowPriceR5B148I98S0P104Strip.Valid 1 16 0 8 :=
  LowPriceR5B148I98S0P104Strip.piece 1 16 0 8 0x3080ee02c02e0c20bbb
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR5B148I98S0P104StripPart65 : LowPriceR5B148I98S0P104Strip.Valid 0 8 1 8 :=
  LowPriceR5B148I98S0P104Strip.piece 0 8 1 8 0xa020bb0c0e03b8203b0c383082eec3080ee082c0e0c3bb0c20b83082ec0e03b0c20b83082ee03830ec3082e082c203bbb83082e082c0e03bb0c3830ec20b0380ee082c0e03bb8302e0c20bb082c30e0c3b820b0c3830eeeee080ec30e0c0bb80e0c3b0c20b80b082eec20b03830ee082c30e0c3bb0c20b83082ec0e03b0c3830ee0380ec30e0c3bb80b082e082c20bb03830ec30e0c3b830e0c3b0c20b83082eeee0380ec30e0c3b830e0c3b0c20b83082eec20b082e082c0e03bb0c3830ec3082e0c20bb830e0c3b0c20b83082eee082c0e03b820b0c3830eec30e0c3b0c20b820b082ee0c3830ec20b082e082c20bbbbbba
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR5B148I98S0P104StripPart33 : LowPriceR5B148I98S0P104Strip.Valid 1 8 0 4 :=
  LowPriceR5B148I98S0P104Strip.piece 1 8 0 4 0x200bb
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR5B148I98S0P104StripPart17 : LowPriceR5B148I98S0P104Strip.Valid 0 4 1 4 :=
  LowPriceR5B148I98S0P104Strip.piece 0 4 1 4 0xec0b00e8303802eee03802ec203b0c203b820b038302eee0383082ec203b0c20b83080eee03830ec20b03830ee082c30e0c0bbbbbba
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR5B148I98S0P104StripPart9 : LowPriceR5B148I98S0P104Strip.Valid 1 4 0 2 :=
  LowPriceR5B148I98S0P104Strip.piece 1 4 0 2 0x0
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR5B148I98S0P104StripPart5 : LowPriceR5B148I98S0P104Strip.Valid 0 2 1 2 :=
  LowPriceR5B148I98S0P104Strip.piece 0 2 1 2 0xeeea
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR5B148I98S0P104StripPart3 : LowPriceR5B148I98S0P104Strip.Valid 1 2 0 1 :=
  LowPriceR5B148I98S0P104Strip.piece 1 2 0 1 0x0
    (by decide) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac]) (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
    (by decide +kernel)

def LowPriceR5B148I98S0P104 : Quote := LowPriceR5B148I98S0P104Strip.quote (by norm_num [LowPriceR5B148I98S0P104Strip,Fr.frac])
  (Strip.left (i := 0) (m := 1) (j := 0) (n := 1) (Strip.right (i := 0) (m := 2) (j := 0) (n := 1) (Strip.left (i := 0) (m := 2) (j := 0) (n := 2) (Strip.right (i := 0) (m := 4) (j := 0) (n := 2) (Strip.left (i := 0) (m := 4) (j := 0) (n := 4) (Strip.right (i := 0) (m := 8) (j := 0) (n := 4) (Strip.left (i := 0) (m := 8) (j := 0) (n := 8) (Strip.right (i := 0) (m := 16) (j := 0) (n := 8) (Strip.left (i := 0) (m := 16) (j := 0) (n := 16) (Strip.right (i := 0) (m := 32) (j := 0) (n := 16) LowPriceR5B148I98S0P104StripPart1024 LowPriceR5B148I98S0P104StripPart1025) LowPriceR5B148I98S0P104StripPart513) LowPriceR5B148I98S0P104StripPart257) LowPriceR5B148I98S0P104StripPart129) LowPriceR5B148I98S0P104StripPart65) LowPriceR5B148I98S0P104StripPart33) LowPriceR5B148I98S0P104StripPart17) LowPriceR5B148I98S0P104StripPart9) LowPriceR5B148I98S0P104StripPart5) LowPriceR5B148I98S0P104StripPart3)

-- 2422 leaves
def LowPriceR5B148I98S1P104Tree : PriceTree :=
  ⟨Fr.frac 7629 500000000, Fr.frac 5829 2500, Fr.frac 262137 67108864, Fr.nat 0,
    0xc03bba8003b02c03a02c0e0c0bbb80e0c20bb080ec0b080ee082c30e0c20bbb8302e0c20bb0380ec3082e082c0e03bb8302e0c20bb082c30e0c3b80e0c3b0c38302eeeeee8200bb028082ec0b03830ee080ec3082e0c20bbb02c0e03b820b0c38302eec3082e082c0e03bb0c3830ec3082e0c20bb830e0c3b082c20b820b082eee082c0e0c3b820b0c3830eec3082e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbb80e03b0c20b83082ee0c3830ec20b080ee082c0e03bbb0380ec30e0c3b80e0c3b0c20b83082eec20b082e082c20bb0380ec320cb830e0c3b0c832ee082c203b820b03830eec30e0c3b0c832e0c3830ec320cbbb830e0c3b0c20b80b082ee0c3830ec20b082e082c20bbb082c30e0c3b80e03b0c3830eec30e0c3b0c832e0c3830ec320cbb80e03b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e0c3b0c832eeeee830380ee02c082e0c20bbb082c20b03830ee8203b0c30e820b082eec302e0c20bb082c30e0c3b80e03b0c3830eee082c20b820f0380eec30e0c3b0c3830ee0c3830ec3082e0c20bbbb0c383082ec20b082e082c0e03bb83082e02c20bb082c0e03b820b0c3830eeec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec320cb830e0c3b0c832ee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c832e0c3830ec320cbbb820b082e082c20bb080ec30e0c3b80e0c3b0c3830eee082c203b820b0380eec30e0c3b0c3830ee0c3830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c832e0c3830ec320cbb830e0c3b0c3830ee0c38302ec30e082c0bbb0c3830ec320cb830e0c3b0c832eeee80e0c0bb082c0e03b820b0c3830eee0c20b83082ec203b0c0b83082ee0380ec3082e0c20bbbb0c20b80b082ec30e080ef082c20b820b082ee820b082e082c20bb0380ec30a0c20bb830e0c3b0c20b83082eeec203b0c3830ee03830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c383082eee0c3830ec30e0c3b820b0c3a082c20bbc30e0c3b02c20b820b082ee0c20b80b082ec20b082e082c20bbbb0c20b80b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec0b0e082c0bb0c832e082c20b820b082ec320cbb820b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb082c20b820b082ec320cb820b082e082c20bb02c820b0eeee820b080ee082c0e0c3bb0c3830ec20b082e082c20bb830e0c20bb082c20b820b082eee082c30e0c3b820b0380eec3082e0c20bb082c20b820b082ee0c3830ec20b082e08c23bbb082c20b820b0380eec30a0c3b082c20ba0c3830ec30a0c3bb820b03830ee082c30e0c3bb0c3830ec30e0c3b830e0c3b0c20b83082eeec20b082e080ec0e0c3bb0830ec20b830e0c3b0c832ee082c30e820b082ec30e0c3b0c3830ee820b082e082c20bb082c30e820b082eef082c20b820b082ec20b0e082c3b820cb082e0c830ec20bb082c3820b0eee8203b0c3830ee082c30e0c3bb0c3830ec3082e0c20bb830e0c3b0c20b830eee082c0e0b82308ec30e0c3b0c3830ee082c30e0bbb082c20b820b082ec20b082e082c20bb820b082e08c20bb082c20b820b08eec0b0a082c3b082c3a08c3830ec320cbb830e0c3b0c3830ee0c382c30e0bb0c3830ec320cb830e0b0c38309eeeeeeeeee⟩

def LowPriceR5B148I98S1P104 : Quote := Quote.make 5 (Fr.frac 49 25) (Fr.frac 99 49) LowPriceR5B148I98S1P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 48 leaves
def LowPriceR5B205I121S10P200Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1853 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ee830c0b0830ee82082f082c0f0e820b0c3831eeeee⟩

def LowPriceR5B205I121S10P200 : Quote := Quote.make 5 (Fr.frac 121 84) (Fr.frac 122 83) LowPriceR5B205I121S10P200Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 48 leaves
def LowPriceR5B205I121S11P200Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 5467 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ee802f02c203b0832e80e082f082c30e820b086eeee⟩

def LowPriceR5B205I121S11P200 : Quote := Quote.make 5 (Fr.frac 121 84) (Fr.frac 122 83) LowPriceR5B205I121S11P200Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 850 leaves
def LowPriceR5B205I128S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8071 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b00c03bbc208202c0bbc203cbba82028082ef002e8300b83080eeec0e0c0bb02c203b80e0c0bb0c0b820b0830eeee082c0e0c0bb820b0c20ba082c303a0c20bbbc20b080ee080ec30e0c3bb0c3830ec30e0c0bb8302e02c20bb082c20b820b082eee0c3830ec302e0c20bb830e0c3b0c20b83082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbbb0830ec20c3b820b082e03830ec320c3bb082c3820cb082eec20b20832cb830e082c20bb0c380b0ee082c20b820b082ec20b0e082c3bb0c830ec20b830e0c3b082ee082c20b820b082ec20b0e082c3b820b082e082c20bb08c3830eec30e0cb082e0c832c20bbb0c832c8320cb2ee820b02c0e03b820b0c3830eee0383c230382e0c3bb082c3082e0c20bb820b0c20b830eec20b0c23a082c20bb082c20b82308ec20b082e08c3ba082c20b820b082ec20b0c3a082c20bbb820b0c380ee082c20bb08c20b830ec20b082e0c3b830e0b0c382eec230e0c3b0c3830ee0c3832c320bb082c3820b0ee08c2830ec30e820b082ef0c82c820b2e8308e0c3b082c20b830ee08c23b082c3830ec20b820b086eeeee⟩

def LowPriceR5B205I128S10P106 : Quote := Quote.make 5 (Fr.frac 128 77) (Fr.frac 129 76) LowPriceR5B205I128S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 560 leaves
def LowPriceR5B205I135S6P113Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 19399 10000, Fr.frac 7527597 268435456, Fr.nat 0,
    0xc0c0c0bbba80c2003bb080ec30c3a080ec3202c3bb83082e02c0e0c0bbb0c383082ec20b02e082c20bb80b0380ee082c30e0c3bb0c3830ec20b830e0c3b082eeee80e020bb00e830280eec0e03b0c20b820b080eee0c38302ec20b03830ee080ec30e0c3bbb03830ec30e0c0bb830e0c3b0c20b83082eec30e082c3b082e082c3820b0ec20bb830e0c3b0c20b83082ee0c3830ec0b082e0c20bbb082c3820b0ec20b820b0e08c3b082eee80b020b83082ee082c3082e0c23bb0280ec0e03b0c3830ee80e03b082c30e820b082eec30e0c3b0c20b8308ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee80e03b082c20b823082ee0382c30e0bb082c30e820b082ec30e0c3b082e82308e0c3b082c3283086eeeeeee⟩

def LowPriceR5B205I135S6P113 : Quote := Quote.make 5 (Fr.frac 27 14) (Fr.frac 136 69) LowPriceR5B205I135S6P113Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 984 leaves
def LowPriceR5B205I136S4P109Tree : PriceTree :=
  ⟨Fr.frac 6499 40000000, Fr.frac 4399 2000, Fr.frac 1710815 134217728, Fr.nat 0,
    0xc03bba8000bb02c30c3a02c0a0c0bbb802e0c203bb03830ec0b082e080ec320c3bb83082e02c0e03bb03830ec30e082c3b8302e0c20bb082c3820b02eeeee8200bb00e8080eec20b038302ee0380ec3082e082c0e03bbb082c30e0c3b80e03b0c20b83082eec0b082e082c20bb082c20b8320cb082ee082c0e03b820b0c3830eec320c3b082e0c3830ec20bbb830e0c3b02c20b820b082ee0c383082ec20b0380ee082c30e0c3bbb0380ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082eeee8303802ee082c3082e0c20bbb082c20b0c3830ee80e03b082c30e820b0280eeec3082e082c20bb080ec30e0c3b80e03b0c3830eee082c20b820b0380eec30e0c3b0c3830ee0c3830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082eee80e0c0bb082c0e03b820b0380eee0c3830ec20b0380ee082c0e0bbb0c0e83082ec30e0c3b0c3830ee83082e0c20bb082c30e820b082eec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee83082e0c23b082c20b820b082ee0c382c2308e0c3bb082c30e820b082ec30e0c3b082e823082e0c3b082c32823086eeeeeeee⟩

def LowPriceR5B205I136S4P109 : Quote := Quote.make 5 (Fr.frac 136 69) (Fr.frac 137 68) LowPriceR5B205I136S4P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
