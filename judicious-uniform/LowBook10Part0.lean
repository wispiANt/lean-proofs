module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 383 leaves
def LowPriceR9B115I71S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 9659 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc2080b02ec0cbba830802ec03b0c0b820b038302eee020b830380eec0e0c20bb082c20b820b03830eee0c20b820b082ec0e03b0c3830ee0382c30e0c3bbbb082c30e8302e082c20bb0c80b0eec20b2820b082e0c3830ec20bb082c3820b0ee0c3830ec20b830e0b082ec20b0e082c3bb082c820b2ee80380ee00e80ef0c20b83082ec23082e0282f082c20b820b082ee808e03b082c20b82308eec20b082e08c3b0c832e0c3823c20bb0c832e820b0c382e0c3b0c82c3282309eeeee⟩

def LowPriceR9B115I71S11P107 : Quote := Quote.make 9 (Fr.frac 71 44) (Fr.frac 72 43) LowPriceR9B115I71S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 399 leaves
def LowPriceR9B115I71S12P107Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12737 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbb0202c20c3bbc2080b0ec0bba803f000ee80302e8300b8082eeec02e02c20c3bb082c20b830e02c20bb02c3820b082eee0380ec3082e082c20bb830e082f082c20b820b082eec20b082e080ec0e0c3bb082c20b820cb082ee0380ec30e0cb820b082ec20b082e082c20bbbb082c283202c3b082ec32820b0e082c3b082e082c3832c20bb082ee830c082e03b830382ee008e80ef082c30a03b820b082ec20b082e082f08c3830ee823082e03b082c23830eec320b08e08c3b082e823082e03b08c2836eeee⟩

def LowPriceR9B115I71S12P107 : Quote := Quote.make 9 (Fr.frac 71 44) (Fr.frac 72 43) LowPriceR9B115I71S12P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 385 leaves
def LowPriceR9B115I72S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 19401 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc2080b02ec20cbba830802ec03b0c0b820b038302eee00b83080eec0e0c20bb082c20b820b03830eee0c20b83082ec203b0c3830ee0382c30e0c3bbbb082c30e8302e082c20bb0c820b0eec20cb2820b082e0c3830ec320cbb082c3820b0ee0c3830ec320cb830e0cb082ec20b0e082c3bb082c820b2ee80380ee00e80ef020b8082ec3082e0282f082c20b820b082ee808e03b082c20b823082eec20b082e08c3b0c832e0c3823c20bb08c832e820b0c382e0c3b0c82c3282309eeeee⟩

def LowPriceR9B115I72S11P107 : Quote := Quote.make 9 (Fr.frac 72 43) (Fr.frac 73 42) LowPriceR9B115I72S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 408 leaves
def LowPriceR9B115I72S12P107Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12683 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xbb0202c20c0bbbc2080b0ec0bba80f000ee8002e83038082eeec02e02c203bb082c203b830e02c20bb02c0b820b082eee080ec3082e082c20bb830e082f082c20b820b082eec20b082e080ec30e0c3bb082c20b8320c3b082ee0380ec30e0c3b820b082ec320cb082e082c20bbbb082c2832082c3b082ec32820b0e082c3b082e082c38230ec20bb082ee830c08e03b830382ee008e80ef082c30a03b820b082ec20b082e082f082c23830ee823082e03b082c23830eec320b08e08c3b082e823082e03b082c2836eeee⟩

def LowPriceR9B115I72S12P107 : Quote := Quote.make 9 (Fr.frac 72 43) (Fr.frac 73 42) LowPriceR9B115I72S12P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 388 leaves
def LowPriceR9B115I73S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 487 250, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc2080b02ec20cbba830802ec0b00b820b038302eee00b83080eec0e0c0bb082c20b820b03830eee0c20b83082ec203b0c3830ee0382c30e0c3bbbb080ec30e80b02e082c20bb0c820b0eec20cb28203b082e0c3830ec320cbb082c3820b0ee0c3830ec320cb830e0c3b0c82ec20b0e082c3bb082c820b2ee80380ee00e82f00e8082ec3082e0c23b082c20b820b082ee808e03b082c30e823082eec20b082e082c23b08c3832e0c382c20bb08c832e820b0c382e0c3b0c82c3282309eeeee⟩

def LowPriceR9B115I73S11P107 : Quote := Quote.make 9 (Fr.frac 73 42) (Fr.frac 74 41) LowPriceR9B115I73S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 411 leaves
def LowPriceR9B115I73S12P107Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12623 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c20c0bbbc2080b02ec0bba80f002e8002e830280eeec02e02c203bb082c20c3b830e02c20bb02c0b820b082eee080ec3082e02c20bb830e0c3b082c20b820b082eec20b082e080ec30e0c3bb0832c20b830e0c3b0832ee0380ec30e0c3b820b082ec30e0c3b082e082c20bbbb082c2830e082c3b082ec32820b02e082c20bb082e082c3820b0ec20bb0c82ee830c0e03b83082ee00e82f082c23082e820b082ec20b082e0c3b082c23830ee83082e03b082c2830eec320b082e08c3b082e823082e03b082c2836eeee⟩

def LowPriceR9B115I73S12P107 : Quote := Quote.make 9 (Fr.frac 73 42) (Fr.frac 74 41) LowPriceR9B115I73S12P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 442 leaves
def LowPriceR9B115I74S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 27559 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec20302ec202cbba80c0802ee0c3080ee02c3082e0c20bbbb0380e0c20bbc302e0820bc20c3bb80b080ee082c0e0c3bb03830ec320c3b8302e082c20bb0c380b0eee0380ec3082e0c20bb80e0c3b02c20b83082eec20b082e082c20bb082c3820b0ee082c20b820b08ec30e0cbbbc320832c3b02e0c820bc20b820b0e082cbc20bba80e0282f02c20b0c20b83082ee820b082c308e83082eec30e03b0c23830ee0382c30e0bb08c3830ec320b8320b082ee082c20b830ec20b08e0c3bb082c832c38320b0ee8230c2380ee0c23b082c2830ec20b0e820b086eeeee⟩

def LowPriceR9B115I74S10P106 : Quote := Quote.make 9 (Fr.frac 74 41) (Fr.frac 15 8) LowPriceR9B115I74S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 461 leaves
def LowPriceR9B115I74S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1937 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xeec2080b02ec202cbba830802ec0b0c0b820b0383082eee00b83080eec0e0c20bb082c203b8203b0c3830eee0c20b820b082ec0e0c3b0c20b83082ee0c3830ec308e0c3bbbb03c0b80b082e082c20bbc0b0e0820bc20bb830e0c3b0c3830ee0c0b820b082ec30e02c3bb082c20b8320cb082ee082c20b820b082ec20b0e0c3b8230e0c3b0c3832ec320b082e082c23bbc20cb20c820bcba80380ee00e82f00e8082ec23082e0c20bb0382c30e03b820b082ee8082e03b082c308e823082eec30e0b082e082c20bb082c3832e0c382c20bb082c832e820b0c382e03b0c82c3282309eeeee⟩

def LowPriceR9B115I74S11P106 : Quote := Quote.make 9 (Fr.frac 74 41) (Fr.frac 15 8) LowPriceR9B115I74S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 240 leaves
def LowPriceR9B115I75S10P112Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 29473 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c00ec202cbba8002e002e0c203bbb0820bc0e03c0bb80e0c0bb02c20b820b082ee0c20b83082ec20b082e082c20bbbc202c3b0e083c38320cbc20bba82082f030380ee8300e8082eec20b082e0c20bb082c20b820b0ee0c3830ec30e0cbb0c832c820b2e830382e023b08c2830ec230e820b086eeeee⟩

def LowPriceR9B115I75S10P112 : Quote := Quote.make 9 (Fr.frac 15 8) (Fr.frac 76 39) LowPriceR9B115I75S10P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 235 leaves
def LowPriceR9B115I75S8P112Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 23901 5000, Fr.frac 8280361 134217728, Fr.nat 0,
    0xc0bbba800b00b8082e0c0e00bbbc20c0bb080b2e080bc20c3b820b082e082c20bbc20b20c820bcbba802802ec0b0c20b83082ee082c3082e0c20bbb082c20b820b082ec20b2082cb820b082e082c20bb0c832ee8082e020bb0c30e83082ec230e0c3b0c832e83082e03b082c32823086eeeeee⟩

def LowPriceR9B115I75S8P112 : Quote := Quote.make 9 (Fr.frac 15 8) (Fr.frac 76 39) LowPriceR9B115I75S8P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1471 leaves
def LowPriceR9B115I76S0P102Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 9259 1250, Fr.frac 1 256, Fr.frac 63503837 67108864,
    0x3ba8003c0802ee00bc30383080eee0820bc0b0383082ee080ec30380ee02c0e0c3bbbbba80c0e00bb0380ec203b082c20f0c383082ee820b0c0a03b830380eeee0380ec20b0c0e03b80b0380eee0380ec20b0380ee082c0e03bbbb8082e0c20bb0383082ec0e03b082c0e03b820b0380eee0380ec20b0380ee082c0e03bbb83082e0c20bb0380ec20b0380ee082c0e03bb830e0c3b082c0e03b820b0380eeeeee82020bb00e8082ec0b0380ee082c30e0c0bbb0c20b820b080eec30e0c3b082c0e03b820b0380eee0c3830ec20b0380ee082c0e03bbb820b0380ee082c30e0c3bb0c20b83082ec20b0c3830ee082c30e0c3bb83082e02c20bb080ec30e0c3b80e03b0c3830eeeee830380ee082c3082e0c20bbb082c3082e820b0c283082eec0e0c3b0c38302ee0c3830ec3082e082c20bbb082c20b820b0380eec30e0c3b0c3830ee0c3830ec30e0c0bbb8203b0c3830ee03830ec30e0c3bb0c3830ec3082e082c20bb8302e02c20bb082c20b820b080eeeee80e03b0c20b820b082ee0c383082ec20b0380ee080ec30e0c0bbbb0380ec20f03830ee830e0c3b082c20b820b082eec30e0c3b0c0b83082ee0c0b80a0c3bc20b082e082c20c3bbb082c20b820b080eec203b0c3830ee0c3830ec30e0c3bb8203b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c0bb830e0c20bb02c20b820b082eeee83082e0c20bb082c203b820b0c3830eee082c20b820b080eec0e03b0c383082ee0c3830ec0b082e082c20bbbb0c3830ec0b0c3a082c20bb83082e02c20bb082c20b820b080eeec30e0c3b0c0b80b082ee0380ec20f082e830e0c3b0c0b83082eef082c20b820b082ec20b0830ee03830ec30e0c3bb8203b0c3830ee0c3820bc30e0c3bb0c3830ec30e0c3b830e0c0bb0c20b820b082eeee820b082e082c20bb082c30e0c3b80e0c3b0c38302eee082c0e03b8203b0c3830eec30e0c3b0c20b820b082ee0c20b80b082ec20b082e082c203bbbb1c79c2709e79c2709e709c279c2709e7a79eeeeeeee⟩

def LowPriceR9B115I76S0P102 : Quote := Quote.make 9 (Fr.frac 76 39) (Fr.frac 77 38) LowPriceR9B115I76S0P102Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 336 leaves
def LowPriceR9B148I95S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 13863 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec20302ec202cbba80c0802ee0c080ee02c0e0c20bbbb08203bc30e0820bc20cbb83082e082c20bb082c20b820c3b0832ee082c0e03b820b0c3830eec30e0c3b0c832e0c3830ec20bbbc32082c3b0e0820bc3820b2082cbc20bba80e082f0c20b0c20b83082ee820b0c30e83082eec20b0382e082c20bb0c82c20b820b082ee08c20b830ec230e0c3bb08c832c3820b0ee8230c2380ee0c23b082c2830ec230e820b086eeeee⟩

def LowPriceR9B148I95S10P108 : Quote := Quote.make 9 (Fr.frac 95 53) (Fr.frac 24 13) LowPriceR9B148I95S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 349 leaves
def LowPriceR9B148I95S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 9771 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xeec2080b02ec20cbba8002ec0b00b80b08302eee00b83082ec0e03b02c20b820b082ee0c20b83082ec20b0380ee082c0e0bbbb0c38302e082c20bbc30e0820bc0bb820b082e0830ec20cbb082c3820b0ee0c3830ec320b830e0b082ec20b0e082c3bbc20cb20c820bcba80380ee0282f028082ec3082e0c3b082c20b823082ee80e03b082c30e823082eec20b082e08c23b08c832e0c382c20bb08c832e820b0382e03b0c82c3282309eeeee⟩

def LowPriceR9B148I95S11P108 : Quote := Quote.make 9 (Fr.frac 95 53) (Fr.frac 24 13) LowPriceR9B148I95S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 294 leaves
def LowPriceR9B205I131S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3941 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xeec200b02ec20cbba8002ec0b00b80b080eee0383082ec203b0c0b80b082ee03830ec20b082e082c20bbbb0c3830e02c0bbc32083c3b820b082e082c20bb082c3820b0ee082c20b820b082ec20b0e08cbbc20b20c820bcba8080ee0282f0280ec30e0c3b082c20b830ee80e0b082c30e8308eec20b08e0c3b0c82e0c82c20bb08c832e8230382e03b082c3282309eeeee⟩

def LowPriceR9B205I131S11P110 : Quote := Quote.make 9 (Fr.frac 131 74) (Fr.frac 132 73) LowPriceR9B205I131S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 272 leaves
def LowPriceR9B205I131S9P110Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 3627 1000, Fr.frac 383805 4194304, Fr.nat 0,
    0x2c202c3bba8020203bb03c20c0bb820b0c20b80b082ee0380ec20b082e082c203bbbc30e082c0bb0832e0c3820bc20cb820b082e082c20bbc320cbba802f002e80280eec3082e0c20bb082c20b820b082ee0c3830ec20b082e0c23bb082c20b820b0ec20b8230e0cb082ee830380ee0c23b082c30e823082ec320b082e830e0b0c2831eeeeee⟩

def LowPriceR9B205I131S9P110 : Quote := Quote.make 9 (Fr.frac 131 74) (Fr.frac 132 73) LowPriceR9B205I131S9P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 332 leaves
def LowPriceR9B205I135S7P109Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 53781 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba803080e020bbc200bb0c820b02ee03c0e0c3b80b0280ee082c30e0c0bbbc30e02c3b082e082c0b830a082c3bc20bbba8080ec30380ee02c302e0c20bbb080ec3082e0c20bb80e03b0c20b8308eec20b0e082c3b082e0c3832c23b80e03b0c3830ee0380ec30e0c3bb0c832c38320cb0eee8082e020bb0c3082e83082ec0e0b0c382e082c20bb082c3820b0ee83082e0c23b0c2830ec20b0e80e0b0c2831eeeeeee⟩

def LowPriceR9B205I135S7P109 : Quote := Quote.make 9 (Fr.frac 27 14) (Fr.frac 136 69) LowPriceR9B205I135S7P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 777 leaves
def LowPriceR9B205I136S4P104Tree : PriceTree :=
  ⟨Fr.frac 6499 40000000, Fr.frac 66349 10000, Fr.frac 1710815 134217728, Fr.nat 0,
    0x3bba8000bc303830830eee0380e00bbc203b02c20b8203b0832ee0c203b803a0c20bbc30e0c20bb0c80b2e082c20b820b0832ec20b2082cbbbba802c02e0c203bb0c20b830380eec30380ee02c0e03bb082c30e820b082ec20b2820b082e082c20bb0c832ee082c0e03b820b0c3830eec20b082e082c20bb0c832e082c20b820b082ec320cbbb80b03830ee082c30e0c20bbb082c30e0c3b820b0c3830eec20b082e082c20bb0c832e082c20b820b082ec320cbb820b0c3830ee082c30e0c3bb082c238230ec320cb830e0c3b0c82eeee80e020bb00e830280eec0e03b0c20b83082ee03830ec0b082e082c20bbb082c30e0c3b8203b0c3830eec30e0c3b082e0c3830ec20bb80e03b0c3830ee0380ec30e0c3bb0c3830ec20b830e0c3b082eee820b00b83082ee082c3082e0c23bb082c20b082e8203b0c0e83082eec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee820b0c23830ee0382c30e03bb082c30e820b082ec30e0c3b082e823082e0c3b082c32823086eeeeeeee⟩

def LowPriceR9B205I136S4P104 : Quote := Quote.make 9 (Fr.frac 136 69) (Fr.frac 137 68) LowPriceR9B205I136S4P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 362 leaves
def LowPriceR9B301I199S6P109Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 2991 500, Fr.frac 7527597 268435456, Fr.nat 0,
    0x3bba800203bc0b0380b082ee00b802e0c203bbc0e0c0bb0c832e02c20b830a0c20bbc20b2082cbbba802c082e0c0e03bb0c0e03b80b0380eec20b082e082c20bb0c832e082c20b820b082ec320cbb820b0c3830ee082c30e0c3bb082c20b820b08ec320cb820b0e0c3b0c82eee802e020bb0c30e830280eec20b0c3830ee082c30e0c3bb0c3830ec20b830e0c3b082ee820b0380ee08c0e0bb0c30e83082ec30e0c3b082e8308e0c3b082c32823086eeeeeee⟩

def LowPriceR9B301I199S6P109 : Quote := Quote.make 9 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR9B301I199S6P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 219 leaves
def LowPriceR9B301I199S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 3509 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3bba800203bc03b080b0ee0c0b8082e0c20bbc20b02e0c3820bc20bbba8080ec082e0c0e03bb0c20b820b082ec20b0e082c3b820b082e082c20bb082c3820b0eee802e020bb0c0e83082ec20b082e08c20bb082c3820b0ee83082e0c23b0280ec20b0e820b0c2836eeeeee⟩

def LowPriceR9B301I199S7P114 : Quote := Quote.make 9 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR9B301I199S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1551 leaves
def LowPriceR9B301I200S0P102Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 36127 5000, Fr.frac 1 256, Fr.frac 63524091 67108864,
    0xbba8003c0802ee00bc30383080eee03820bc0b0383082ee080ec30380ee02c0e0c3bbbbba80c0e00bb0380ec203b082c20b0c383082ee820b0c3082e830380eeee0380ec203b0c0e03b820b0380eee0380ec20b0380ee082c0e03bbbb8082e0c20bb0383082ec0e03b082c0e03b820b0380eee0380ec20b0380ee082c0e03bbb83082e0c20bb03830ec20b0380ee082c0e03bb830e0c3b082c0e03b820b0380eeeeee80e020bb00e8082ec0b0380ee080ec30e0c0bbb0c20b820b0380eec30e0c3b082c0e03b820b0380eee0c383082ec20b0c3830ee082c30e0c3bbb820b03830ee080ec30e0c3bb0c20b83082ec20b0c3830ee082c30e0c3bb83082e082c20bb0380ec30e0c3b80e0c3b0c3830eeeee830380ee082c3082e0c20bbb082c3082e820b0c0e83082eec0e0c3b0c383082ee0c3830ec0b082e082c203bbb082c203b820b03830eec30e0c3b0c3830ee0c3830ec302e0c20bbb8203b0c3830ee0c3830ec30e0c3bb0c3830ec0b082e082c20bb83082e082c20bb082c20b820b03830eeeee80e03b0c20b820b082ee0c383082ec20b0380ee080ec30e0c20bbbb0280ec20b03830ee830e0c0bb082c30e820b082eec30e0c3b0c0b80b082ee0c0b80f082ec20b082e082c0e0c3bbb082c20b820b03830eec0e0c3b0c3830ee0c3830ec30e0c3bb80e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c20bb8302e02c20bb082c20b820b082eeee83082e02c20bb082c0e03b820b0c3830eee082c20b820b080eec0e0c3b0c0b83082ee0c38302ec20b082e082c20bbbb0c38302ec0e082f0c3830ee83082e082c20bb082c20b820b0380eeec30e0c3b0c0b820b082ee02c20b830a0c3bc20b082e080ec30e0c3bbb082c20b820b080eec203b03830ee0c3830ec30e0c3bb80e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e02c20bb02c20b820b082eeee820b082e082c20bb080ec30e0c3b80e0c3b0c383082eee082c0e0c3b8203b0c3830eec30e0c0bb02c20b820b082ee0c20b820b082ec20b082e082c203bbbb1c79c271c7a79c71e71c79e709c279c2709e79e9eeeeeeee⟩

def LowPriceR9B301I200S0P102 : Quote := Quote.make 9 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR9B301I200S0P102Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
