module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 4295 leaves
def LowPriceR4B385I256S0P107Strip : Strip :=
  ⟨4, Fr.frac 256 129, Fr.frac 257 128, Fr.nat 0, Fr.frac 1409 1000, Fr.frac 1 256, Fr.frac 261681545 268435456⟩

theorem LowPriceR4B385I256S0P107StripPart1024 : LowPriceR4B385I256S0P107Strip.Valid 0 32 0 32 :=
  LowPriceR4B385I256S0P107Strip.piece 0 32 0 32 0x20b080ee082c30e0c3bb0c3830ec20b082e082c20bb83082e0c20bb082c20b820b082eee0380ec30e0c0bb830e0c3b0c20b80b082eec20b082e082c20bb082c0e03b820b0c3830eee082c20b820b080eec0e0c3b0c3830ee0c3830ec302e0c20bbbbb082c302e820b03830eec20b082e083c20bb082c203b8203b0c3830eee8203b0c3830ee03830ec30e0c3bb0c0b83082ec30e082f0c3830ee80b082e082c20bb082c20b820b082eeec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c20b820b082eee0c3830ec30e0c0bb830e080ef02c20b820f082eec3082e082c20bb082c20b820b082ee082c20b820b082ec20b080ee080ec30e0c3bbbb0c0b80b082ec20b082e082c20bb820b082e082c20bb082c20b820b080eeec20b082e082c20bb082c0e0c3b80e0c3b0c3830eee080ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb820b082e082c0e0c3bb0830ec30e0c3b830e0c3b0c3830eee03830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c20bbb830e0c3b0c3830ee0c38302ec3082e082c20bbb0c0b80b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eeeee830e0c3b0c20b83082ee0c38302ec20b082e082c20bbb082c20b820b082ec20b082e082c0e0c3bb820b082e082c20bb080ec30e0c3b830e0c3b0c3830eeee0c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b03830eeec20b03830ee080ec30e0c3bb0c3830ec30e0c0bb830e0c3b0c20b820b082eee0c3830ec30e0c3b830e0c3b0c383082eec302e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbbb0c3830ec30e0c3b830e0c3b0c3830eec20f0830ee02c20b820b082ef0c3830ec30e0c3b830e082f0c3830eee830e0c3b0c20b80b082ee0c383082ec20b082e082c20bbb082c20b820b082ec20b082e082c20bb820b082e082c20bb082c203b820b03830eeeec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c20bb8302e082c20bb082c20b820b082eee0c38203bc0b082e083c20bb830e0c3b0c3830ee0c3830ec30e0c3bbc20b082e082c20bb082c20b820b082ee083c20b8302e0c20bbc203b0c3830ee0c3820bc30e0c3bbbb02c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b03830eeec20b082e082c20bb082c203b80e0c3b0c3830eee080ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb820b080ee03830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c0bbb830e0c3b0c3830ee0c38302ec0b082e082c20bbb0c380b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eeeee820b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb082c20b820b080eec0e0c3b0c3830ee0c3830ec30e0c3bb8203b0c3830ee03830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c0b80b082eeee082c20b820b082ec20b03830ee080ec30e0c3bb820b080ee082c30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeec30e0c3b0c3830ee0c3830ec30e0c0bbb0c383082ec20b082e082c20bb820b082e082c20bb082c20b820b082eee0c3830ec0b082e082c20bb83082e082c20bb082c20b820b082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c0e0c3bbbbb1c79c71e79c2709e709c279e79c71e71c79e71c79c71e79e709c279c2709e79c2709e709c279e79e9eee
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR4B385I256S0P107StripPart1025 : LowPriceR4B385I256S0P107Strip.Valid 0 32 1 32 :=
  LowPriceR4B385I256S0P107Strip.piece 0 32 1 32 0x30c3a0c20bb0c3830ec3082e082c20bba082c20b820b082ec0a03b082c20ba03830ec303a0c20bbbb082c203b820b03830eec30e0c3b0c3830ee0c3830ec30e0c3bb80e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec302e02c20bb8302e02c20bb082c20b820b082eeec30e0c3b0c20b820b082ee0c20b820b082ec20b082e082c20bbb082c20b820b082ec203b0c3830ee0c3830ec30e0c3bb820b03830ee03830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeee082c20b820b082ec20b0380ee080ec30e0c3bb820b080ee080ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c0b80b082eee0c3830ec30e0c3b830e0c3b0c0b80b082eec302e02c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbbba
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR4B385I256S0P107StripPart513 : LowPriceR4B385I256S0P107Strip.Valid 1 32 0 16 :=
  LowPriceR4B385I256S0P107Strip.piece 1 32 0 16 0xe0c20bb082c0e03b820b0c3830eee0c20b820b082ec0e03b0c20b83082ee0c38302ec20b082e082c20bbbb
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR4B385I256S0P107StripPart257 : LowPriceR4B385I256S0P107Strip.Valid 0 16 1 16 :=
  LowPriceR4B385I256S0P107Strip.piece 0 16 1 16 0x20b082c0e0c3ba0380ec30c3a082c20bbb0c38302ec20b082e082c0e0c3bb80b082e082c203bb080ec30e0c3b830e0c3b0c3830eeec30e0c3b0c3830ee0c3830ec3082e0c20bbb02c20b820b082ec20b0c3830ee0380ec30e0c3bb820b082e082c0e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeee0c38302ec20b082e082c20bb80b082e082c20bb082c0e0c3b8203b0c3830eeec203b0c3830ee03830ec30e0c3bb0c3830ec30e0c20bb830e0c3b0c20b820b082eee0c3830ec30e0c3b830e0c3b0c38302eec302e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c0e03bbbbba
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR4B385I256S0P107StripPart129 : LowPriceR4B385I256S0P107Strip.Valid 1 16 0 8 :=
  LowPriceR4B385I256S0P107Strip.piece 1 16 0 8 0xb03802ee082c3082e02c203bbb
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR4B385I256S0P107StripPart65 : LowPriceR4B385I256S0P107Strip.Valid 0 8 1 8 :=
  LowPriceR4B385I256S0P107Strip.piece 0 8 1 8 0x3a0203bb02c0e03b8203b0c0b83082eec3082e082c0e03bb03830ec3082e02c20bb830e0c20bb082c0e03b820b0c3830eeee080ec30e0c3b80e0c3b0c0b83082eec3082e082c203bb03830ec30e0c3b830e0c3b0c0b83082eee082c0e0c3b8203b0c3830eec30e0c3b02c20b820b082ee0c0b83082ec20b082e082c0e03bbbbba
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR4B385I256S0P107StripPart33 : LowPriceR4B385I256S0P107Strip.Valid 1 8 0 4 :=
  LowPriceR4B385I256S0P107Strip.piece 1 8 0 4 0xe0203bb
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR4B385I256S0P107StripPart17 : LowPriceR4B385I256S0P107Strip.Valid 0 4 1 4 :=
  LowPriceR4B385I256S0P107Strip.piece 0 4 1 4 0x30802ec0b0383080eee038302ec20b0c383082ee03830ec0b0380ee080ec30e0c0bbbbba
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR4B385I256S0P107StripPart9 : LowPriceR4B385I256S0P107Strip.Valid 1 4 0 2 :=
  LowPriceR4B385I256S0P107Strip.piece 1 4 0 2 0x0
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR4B385I256S0P107StripPart5 : LowPriceR4B385I256S0P107Strip.Valid 0 2 1 2 :=
  LowPriceR4B385I256S0P107Strip.piece 0 2 1 2 0xbbba
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

theorem LowPriceR4B385I256S0P107StripPart3 : LowPriceR4B385I256S0P107Strip.Valid 1 2 0 1 :=
  LowPriceR4B385I256S0P107Strip.piece 1 2 0 1 0x0
    (by decide) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac]) (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
    (by decide +kernel)

def LowPriceR4B385I256S0P107 : Quote := LowPriceR4B385I256S0P107Strip.quote (by norm_num [LowPriceR4B385I256S0P107Strip,Fr.frac])
  (Strip.left (i := 0) (m := 1) (j := 0) (n := 1) (Strip.right (i := 0) (m := 2) (j := 0) (n := 1) (Strip.left (i := 0) (m := 2) (j := 0) (n := 2) (Strip.right (i := 0) (m := 4) (j := 0) (n := 2) (Strip.left (i := 0) (m := 4) (j := 0) (n := 4) (Strip.right (i := 0) (m := 8) (j := 0) (n := 4) (Strip.left (i := 0) (m := 8) (j := 0) (n := 8) (Strip.right (i := 0) (m := 16) (j := 0) (n := 8) (Strip.left (i := 0) (m := 16) (j := 0) (n := 16) (Strip.right (i := 0) (m := 32) (j := 0) (n := 16) LowPriceR4B385I256S0P107StripPart1024 LowPriceR4B385I256S0P107StripPart1025) LowPriceR4B385I256S0P107StripPart513) LowPriceR4B385I256S0P107StripPart257) LowPriceR4B385I256S0P107StripPart129) LowPriceR4B385I256S0P107StripPart65) LowPriceR4B385I256S0P107StripPart33) LowPriceR4B385I256S0P107StripPart17) LowPriceR4B385I256S0P107StripPart9) LowPriceR4B385I256S0P107StripPart5) LowPriceR4B385I256S0P107StripPart3)

-- 917 leaves
def LowPriceR4B385I257S2P118Tree : PriceTree :=
  ⟨Fr.frac 33569 1000000000, Fr.frac 922 625, Fr.frac 1555281 268435456, Fr.nat 0,
    0xc0c0c03bba082020bbc203b02c0e0c0bb80e0c0bb02c0e0c3b80e03b0c0b80b082eeee0c203b830380ee082c3082e0c20bbbc3080ee080ec30e0c0bbb0c0b83082ec20b03830ee03830ec30e0c3bb820b0380ee080ec30e0c3bb0c3830ec302e082c20bb83082e082c20bb082c20b820b082eeee03820bc0b082e083c0e0c3bb80e03b082c20b820b0380eee0c0b83082ec20b03830ee082c30e0c3bbbc30e0c3b0c0b83082ee0c383082ec20b082e082c0e0c3bbb082c203b8203b0c3830eec0e0c3b0c832e0c3830ec320c3bb80e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeee083c20b8302e0c20bbc0e0c3b0c3830ee0c3820bc30e0c0bbb80b082e082c20bb082c0e0c3b820b0c3830eee082c20b82308ec20b0c3830ee082c0e0bbbc30e0c0bb02c20b820b082ee02c20b820b082ec20b082e082c203bbb082c20b820b082ec20b0e082c3b820b082e0830ec20bb082c3820b02eee083c20b8302e0c20bbc0e0c3b0c3830ee0c3820bc30e0c3bb8308e0c3b082c20b820b082ee0c382c2308e0c3bbc30e0c3b0c3830ee0c3830ec30e0c3bb0c832c20b8320c3b082ee0c3820bc30e0c3b823082e0c3bc30e0c3b082e0c3823c320c7bbbbbbbba⟩

def LowPriceR4B385I257S2P118 : Quote := Quote.make 4 (Fr.frac 257 128) (Fr.frac 258 127) LowPriceR4B385I257S2P118Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 58 leaves
def LowPriceR4B46I26S10P200Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1149 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ee802f02c202f0c830ee80e082f082c320cb80e03b0c3831eeeee⟩

def LowPriceR4B46I26S10P200 : Quote := Quote.make 4 (Fr.frac 13 10) (Fr.frac 27 19) LowPriceR4B46I26S10P200Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1139 leaves
def LowPriceR4B46I30S5P109Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 6717 5000, Fr.frac 5075105 268435456, Fr.nat 0,
    0x8300eeee8302c0e0c203bb080ec3080ee080ec30e02c20bbb83080ee082c30e0c20bbb0c0b80b080eec203b0832e0c3830ec320cbb820b03830ee03830ec30e0c20bbb0c20b80b082ec32082cb820b082e082c20bb082c820b2eeee802e0203bb0c302e80b00e83082eec0e0c3b02c203b820b03830eee0c20b80a02bc0e03b0c3830ee0c3830ec3082e0c20bbbb0c3830ec0b082e082c20bb83082e02c20bb082c0e03b820b0c3830eeec203b0c832e0c3830ec30e0c3bb082c820b2e0c3830ec30e0c3b830e0c3b0c3830eec20b2082c3bb820b082e082c203bb0380ec30e0c3b830e0c3b0c3830eee082c0e03b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec20b0e082c3b830e0c3b0c3830ee0c3830ec30e0c3bb082c3820b0eeee820b0c20b80b080eee0380ec20b0380ee082c0e0bbb0c0b83082ec30e082f02c20b820f082ee83082e0c20bb082c30e0c3b80e03b0c3830eeec203b0c3830ee0380ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee03820bc30e0c3b830e0c3b0c3830ee820b082e082c20bb082c30e820b0c3aef0c3830ec30e0c3b830e0c3b0c3830eec20b0e082c3b830e0c3b0c3832e0c3830ec320cbb082c3820b0eee83082e0c20bb0380ec30e0c3b820b0c3830eee0c20b830ec20b0380ee08c23bb082c20b820b082ec20b082e082c20bb8308e0c3b08c23830eec30e082f0c82e0c3830ef082c38220cbe830e0c3b0c3830ee08c20bb0c3830ec320cb830e0b0c3831eeeeeeee⟩

def LowPriceR4B46I30S5P109 : Quote := Quote.make 4 (Fr.frac 15 8) (Fr.frac 31 15) LowPriceR4B46I30S5P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 38 leaves
def LowPriceR4B46I31S9P300Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 20729 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0xba00bc3080ee0820bc302e083c20dbbbba⟩

def LowPriceR4B46I31S9P300 : Quote := Quote.make 4 (Fr.frac 31 15) (Fr.frac 16 7) LowPriceR4B46I31S9P300Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 631 leaves
def LowPriceR4B64I27S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4313 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec002ef003c0c3bb080cb0eeea002fc03a0203bb080ec30e02c20c3bb8302e0280ef0380ec30e0c20bb830e0c3b082c20b820b0380eeeec203b02830ee0c383082ec0b082e0830ec20cbbb02c380b0a082c3bc20cba082c0e0c3b8203b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeec20b0e082c3b082e082c3820b0ec20bbba0c082e020bb80280ee0c0e0bbc082e0c20bb0280ec20b0380ee80e03b0c2830eee0c20b83082ec0e0b0c3830ee082c0e0bbb0c3830ec30e0c3b830e03b0c3830eec30e0c3b0c3832e0c3830ec320bb8303a0c3b0c82c20ba0c380ec30a0cbbc20b0e082c3b082e0c3830ec23ba0c3830ec20b082e082c20bb820b0c3a0c23bc20b082e082c20bb082c820b0ee08c23830ec230e0c27bbbbb⟩

def LowPriceR4B64I27S10P108 : Quote := Quote.make 4 (Fr.frac 27 37) (Fr.frac 7 9) LowPriceR4B64I27S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 592 leaves
def LowPriceR4B64I27S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 709 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0300eef0200bc0c3bb080b2eea082082fc00ba0c082e0c203bbb038302ec0b080ee03830ec30e02c20bbb820b0c3830ee082c30e820b0280eef0c0b80b082ec20b0c3830ee03830ec30e0c3bb820b080ee082c0e03bb0c3830ec30e0c3b830e0c3b0c3830eeeec20c3b0832e082c20b820b082ec0b0e082c3bb0c820bc3a0c3830ec320c3b830e0c3b0c3830eec20b0e082c3b830e0c3b0c3830ee0c3830ec320cbb082c3820b0eec20cb2082cbba083c30380ee0c0e03bb820b00e8082ee0c0e0bbc20b0382e082c20bb0c2830ec30e0b0c3830ee830e03b0c2830eee082c20b823082ec20b0c382e082c20bbb0c3832c20b820b082ec20b0e0c3b8320b0c3a082c20bbc20b2082cba0c23830ec2308e0c3b82303a03bc20b0e0c3b082e0c382c20dbbbbb⟩

def LowPriceR4B64I27S11P108 : Quote := Quote.make 4 (Fr.frac 27 37) (Fr.frac 7 9) LowPriceR4B64I27S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 568 leaves
def LowPriceR4B64I27S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2737 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xeec0803b08302eef08200bc0bb032eea00b802e0280efc0b03c0e0c0bba080ec20b0c0e83082ee080ec3082e02c20bbbb0c0b8203b0c38302eec20c3b0830ee02c0b820b082ec0b02e082c20bbb830e0c0bb02c203b820b03830eee0280ec20b0c3830ee80e03b0c30e830eef0830ec20c3b830e0c3b0c3830eec20cb082e0c832c20bb830e0c3b0c3830ee0c3830ec320bb0c82c20b820b082eeec20cb02e0c3830ec20bb0ca082c3820b0ec20b8230e0c3b082ec320cbba03820bc0e03b082c20b823082ee0382c308e0c3bb820b08c0e830ee08c23bc0e03b0c3830ee082c30e0bb08c2830ec20b08e830e0cb082ee082c20b8308ec20b082e08c23bb0c3832c20b8320cbc320cba0c382c30e0b80a0bc20b082e08c27bbbb⟩

def LowPriceR4B64I27S12P108 : Quote := Quote.make 4 (Fr.frac 27 37) (Fr.frac 7 9) LowPriceR4B64I27S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 645 leaves
def LowPriceR4B64I28S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4357 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec002ef002c0c3bb0820c3b0eeea00bc03a0203bb080ec30e02c20c3bb8302e0c20bb0380ec30e0c20bb830e0c3b082c20b820b0380eeeec203b03c20c3ba0c383082ec20b082e0830ec20cbbb082c3830e082f082ec20cba082c0e0c3b8203b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eeec20b0e0c832c3b0ca0c832c38320b0ec20bbba0c02e020bb80c20ba0c0e0bbc02e0c20bb0c20b80e03bc20b0380ee083c20bba0c20b83082ec0e0b0c3830ee082c0e0bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec320cbb820f0c382e0c3830ef0c382c20b820f08eec20b0e082c3b082e08c3830ec20bba0c3830ec20b082e082c20bb80e0f0c382ec20b082e082c20bb0c820bc20ba08c23830ec230e0c27bbbbb⟩

def LowPriceR4B64I28S10P108 : Quote := Quote.make 4 (Fr.frac 7 9) (Fr.frac 29 35) LowPriceR4B64I28S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 604 leaves
def LowPriceR4B64I28S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 222 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec0300eef02030ec0c3bb080b2eea08203bc00ba0c03a0c203bbb038302ec0b080ee03830ec302e02c20bbb820b03830ee03820bc30e0c20bbb0c0b80b082ec203b0c3830ee03830ec30e0c3bb820b080ee082c0e03bb0c3830ec30e0c3b830e0c3b0c3830eeeec0e0c3b03c0ba082c20b820c3b082ec0b0e082c3bb0c830ec3a0c3830ec30e0c3b830e0c3b0c3830eec20b082e082c20bb830e0c3b0c3830ee0c3830ec30e0cbb082c20b820b0eec320cb20c832cbba082c30380ee0c0e03bb830c0e0ba0c0e0bbc20b0382e082c20bb083c20b830e03bc30e03b0c3830ee083c20bba082c20b820b082ec20b0c382e082c20bbb0c3832c320b820b082ec20b0e0c3b8230e082f0c3832ec20b2082cba0c23830ec23082e0c3b823082ec20b0e0c3b08c3a0c382c20dbbbbb⟩

def LowPriceR4B64I28S11P108 : Quote := Quote.make 4 (Fr.frac 7 9) (Fr.frac 29 35) LowPriceR4B64I28S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
