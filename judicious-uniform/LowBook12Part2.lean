module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 408 leaves
def LowPriceR11B96I56S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 17053 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00f030eec00b0ec0bba80f002e800e80380eeec0e0c203bb02c20b80e0c0bb0c3820b082eee080ec302e02c20bb80e082f082c20b820f082eec20b082e080ec0e0c3bb082c20b830e0c3b0832ee03830ec30e0c3b830e03b0c3830eec30e0c3b0c82e0c382c20bbbb0c83202c3bc20cb820b0e082c3b082e082c3820b0ec20bbc320cba80c0e03b83082ee00a0b80ef082c3082e0c3b820b0382ec2082f082e0c382f082c20b8230ee823082e0c3b082c20b8230eec320cb082e08c3b082e820b082e08f082c2836eeee⟩

def LowPriceR11B96I56S12P105 : Quote := Quote.make 11 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR11B96I56S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 494 leaves
def LowPriceR11B96I56S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2983 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x302c02c202c0bbb002f032ec02cba800b8080eee0082e023b80a3f0283082ec0e03c203bb02c0b820c3b038302eee820b03802ee082c3082e0c20bbb082c20b820b0380eec0f082e0c20b80b082ef082c20b82082f082ee820b0c3830ee082c0e03bb082c20b823082ec20b082e082c20bb8308e0c3b082c20b830eeeec0b02e0c380b02ec20c3bb02c3820b082ee082c20b820b082ec20b0e082c20bb82082f082e08c3830ef082c238230eec320cb082e0c832c20bbb0c8320cbc3a820b0c380ee0282f082c20b82308ec0e0b0c382e082c20bb80e0b0c382ee08c20b82f082c20b820b08ec20f0e8320b082ec20b0e830e0f09eeee⟩

def LowPriceR11B96I56S14P105 : Quote := Quote.make 11 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR11B96I56S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 352 leaves
def LowPriceR11B96I56S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 29141 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba803080e00bbc200bb0c820c3b02ee03c0e0c20bb80b0c0b83082ee082c3082e0c20bbbc0b0e082c20bb0832e0c820bc20b820b082e082c20bbc320cbbba802c30380ee0c0e03bb080ec3082e0c20bb80e03b0c20b8308eec20b08e082c3b082e082c38230ec20bb80e0b0c3830ee082c30e03bb0c832c38320b0eee802e02808ef0c20b83082ec20f082e0c3830ef082c3820f0ee83082e0c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR11B96I56S7P105 : Quote := Quote.make 11 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR11B96I56S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 445 leaves
def LowPriceR11B96I57S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 79511 10000, Fr.frac 1 256, Fr.frac 126995441 134217728,
    0xba800c00ee03c080ee0c02e0c203bbbba8003b02c300e80ee0c0e03bb8203b0c0e03b820b0c3830eeee82080ef080ec0e080ef082c30e0c0bb80e082f0c20b80b082eee8082e03c0e0c0bbb0383082ec203b0c0e83082ee03830ec0b082e082c203bbb80b080ee080ec302e02c20bbb0c20b80b082ec203b0c38302ee0c3830ec3082e082c203bbb820b03830ee03830ec3082e082c203bbb0c20b820b080eec203b0c3830ee0c3830ec3082e082c20bbb8203b0c38302ee0c383082ec0b082e082c0e0c3bbb02c20b82709ec203b0c3830ee1c79c709e7b9eeeeeeee⟩

def LowPriceR11B96I57S0P105 : Quote := Quote.make 11 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR11B96I57S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 377 leaves
def LowPriceR11B96I57S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 17497 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc002ec202cbba8000ee0c082e0c0e00bbbb08203bc30e0820bc20c3bb83082e082c203bb080ec20cb830e0c0bb0c3830eee082c30e0c3b820b0c3830eec20b082e082c20bb082c3820b0ee082c20b820b082ec230e0c3bbbc32082c3b0e0c820bc0b820b0e082cbc20bba82082f00f0c20b8308ee830c20b83082eec20b0c3830ee082c0e0bb0c3830ec320cb8320b082ee083c20b820bc20b08e0c3bb082c8232c38320b2e8302380ee0282f082c20b830ec20f0e820b086eeeee⟩

def LowPriceR11B96I57S10P105 : Quote := Quote.make 11 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR11B96I57S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 388 leaves
def LowPriceR11B96I57S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1594 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec00b02ec0cbba800ec0b00b80b0802eee038082ec203b02c20b820b080eee0c20b83082ec20b0c3830ee0380ec30e0c3bbbb0c38302e082c20bbc320820bc0bb820b082e0c3830ec30e0c3bb082c0b820b082ee0c38308ec30e0c3b830e0c3b0c3832ec20b082e082c3bbc20cb20c820bcba8082e0382f020b8082ec3082e0382f082c30e03b820f082ee80e03b082c0e0b823082eec30e0cb0c82e082c20bb082c3832e08c3820bc320bb082c832e820b0c382e0282f0c82c3282309eeeee⟩

def LowPriceR11B96I57S11P105 : Quote := Quote.make 11 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR11B96I57S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 413 leaves
def LowPriceR11B96I57S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 213 125, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00f0302eec00b0ec0bba83002e800e8080eeec0e0c20bb02c20b80e0c0bb0c3820b082eee082c302e0c20bb80e082f082c20b820f082eec20b082e080ec0e0c3bb082c20b830e0c3b0c832ee03830ec30e0c3b80e03b0c3830eec30e0c3b0c832e0c3832c320bbbb0c3832082c3bc20cb820b02e082c20bb082e082c20b820b0ec20bbc320cba800e03b8082ee00a0b80ef082c3082e03b820b0382ec2082f082e0c382f082c20b8230ee823082e0c3b082c20b8230eec230e0cb082e08c3b082e820b082e08f082c2836eeee⟩

def LowPriceR11B96I57S12P105 : Quote := Quote.make 11 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR11B96I57S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 504 leaves
def LowPriceR11B96I57S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2931 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf02c02c202c0bbb0082f030eec02cba800b8080eee0082e023b80a3f0283082ec0e03c20bb02c0b820c3b0380b02eee80b0380ee082c3082e0c23bb082c20b820b0380eec0f082e0c20b83082ef082c20b82082f082ee820b0380ee082c0e0bb0c20b83082ec20b082e082c20bb8308e0c3b082c20b830eeeec20b082e0c380b02ec3202c3bb02c3820cb082ee082c20b820b082ec20b082e082c20bb82082f082e082c23830ef082c20b820f0eec30e0c3b082e0c3832c20bbb03c8320cbc3a820b0382e0282f082c20b8308ec0e0b0c382e082c20bb80e0b0c382ee08c20b82f0c82c20b820b08ec20f08e830e0b082ec20b0e830e0f0c86eeee⟩

def LowPriceR11B96I57S14P105 : Quote := Quote.make 11 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR11B96I57S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 360 leaves
def LowPriceR11B96I57S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 3754 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba803080e00bbc00bb0c820c3b02ee03c0e0c20bb80b0283082ee082c3082e0c20bbbc0b02e082c20bb0832e0c3830ec20b820b0a082c20bbc320cbbba802c0380ee0c0e03bb0380ec3082e0c20bb80e03b0c20b83082eec20b082e082c23b082e082c3820b0ec20bb80e03b0c3830ee082c30e0c3bb0c3832c238320cb0eee802e02808ef0c20b83082ec20f0382e0c23830ef082c3820f0ee83082e0c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR11B96I57S7P105 : Quote := Quote.make 11 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR11B96I57S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 472 leaves
def LowPriceR11B96I58S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 82809 10000, Fr.frac 1 256, Fr.frac 253584573 268435456,
    0xba800c00ee03c080ee0c02e0c203bbbba8003b02c300e80ee0c02e020bbb8203b02c082e0c3b820b0c38302eeee82080ef080ec0e0280ef080ec3082e0c20bb80e0c3b0c20b820b080eeee8082e02c0e0c0bbb00b83082ec203b083c30e0c3ba038302ec20b082e082c0e0c3bbb820b0380ee080ec302e02c20bbb0c20b820b080eec203b0c383082ee0c38302ec0b082e082c203bbb8203b0c38302ee038302ec0b082e082c20c3bbb02c20b820b080eec203b0c38302ee0c38302ec0b082e082c203bbb8203b0c383082ee0c383082ec20b082e082c0e0c3bbb02c20b9c203b0c38302ee79eeeeeeee⟩

def LowPriceR11B96I58S0P105 : Quote := Quote.make 11 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR11B96I58S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 384 leaves
def LowPriceR11B96I58S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 35531 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc002ec202cbba8000ee0082e0c0e03bbb08203bc30e0820bc20c3bb83082e02c203bb080ec20cb830e0c0bb0c380b0eee082c30e0c3b820b0c0b830eec20b082e082c20bb082c3820b0ee082c20b820b082ec20b0e08c3bbbc32082c3b02e0c820bc20b820b0e082c3bc20bba8082f03020b8308ee830c20b83082eec20b0c3830ee082c0e0bb08c23830ec30e0cb830e0b082ee082c20b80a0bc20b08e0c3bb082c8232c38320b0ee8302380ee0282f082c20b830ec20f0e820b086eeeee⟩

def LowPriceR11B96I58S10P105 : Quote := Quote.make 11 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR11B96I58S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 403 leaves
def LowPriceR11B96I58S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 12847 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec200b02ec0cbba800ec0b00b80b0802eee038082ec203b0c20b820b080eee00b83082ec20b0c3830ee082c30e0c3bbbb0c38302e082c20bbc30e0820bc0bb8203b0832e0c3830ec30e0c3bb082c20b820cb082ee0c20b820b082ec0b0e08c3b82308e0c3b0c3830eec320cb082e082c20bbbc20cb20c820bcba8082e0382f00b80ec3082e0282f082c30e03b820b082ee80e03b082c0a0b823082eec30e0c3b0c82e082c20bb082c38232e08c3820bc320bb082c832e820b0c382e0282f0c382c3282309eeeee⟩

def LowPriceR11B96I58S11P105 : Quote := Quote.make 11 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR11B96I58S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 424 leaves
def LowPriceR11B96I58S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2127 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00f0302eec200b0ec0bba83002e800e8080eeec0e0c20bb02c20b80e0c20bb0c0b820b082eee082c0e0c20bb80e082f02c20b820b082eec20b082e082c0e0c3bb080ec20b830e0c3b0c3830eee0380ec30e0c3b80e03b0c3830eec30e0c3b0c3830ee0c3830ec320bbbb0c3830e082c3bc20cb820b082e082c20bb0c832e082c20b820b08ec320bbc32083cba800e03b8082ee020b80ef082c30a03b820b0382ec20b082e0c282f082c20b82308ee823082e03b082c20b82308eec230e0cb082e083c3b082e820b082e08f082c28309eeeee⟩

def LowPriceR11B96I58S12P105 : Quote := Quote.make 11 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR11B96I58S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 371 leaves
def LowPriceR11B96I58S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 15493 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba80080e00bbc00bb0c820c3b02ee03c0e0c0bb80b0283082ee082c3082e0c20bbbc0b02e082c20bb0832e0c3830ec20b820b0ca082c20bbc320cbbba802c0380ee0c0e03bb0380ec20b082e082c20bb80e03b082c20b83082eec20b082e082c20bb082e082c3820b0ec20bb80e03b0c20b830ee0382c30e0c3bb08c3830ec238320cb0eee802e02808ef0c20b83082ec20b0c382e0c2830ef082c3820b0ee83082e0c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR11B96I58S7P105 : Quote := Quote.make 11 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR11B96I58S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 517 leaves
def LowPriceR11B96I59S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 216 25, Fr.frac 1 256, Fr.frac 126578195 134217728,
    0xba80000ee0c080ee0c02e0c203bbbba8003b02c30c0e03ba0c082e020bbb8203b02c3082e0c20bb820b0c20b83082eeee82080ef080ec0e0280ef080ec3082e0c20bb80e0c3b02c203b820b03830eeee8082e02c0e00bbb0c20b83082ec0a03b080ec30e0c3ba0c383082ec20b0c0ba082c30e0c3bbb820b0380ee080ec3082e02c20bbb0c20b820b080eec0e0c3b0c0b80b082ee0c383082ec20b082e082c0e0c3bbb8203b0c38302ee0c38302ec0b082e082c0e0c3bbb082c20b820b03830eec0e0c3b0c383082ee0c383082ec20b082e082c0e0c3bbb80e0c3b0c383082ee0c383082ec20b082e080ec0e0c3bbb082c20b9c0e0c3b0c383082ee79eeeeeeee⟩

def LowPriceR11B96I59S0P105 : Quote := Quote.make 11 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR11B96I59S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 391 leaves
def LowPriceR11B96I59S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 18039 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc002ec202cbba8000ee0082e0c0e03bbb08203bc30e080ec20c3bb83082e02c203bb080ec0f02e830e0c20bb0c3820b0eee082c0e0c3b820b0c0b8308eec20b082e082c20bb082c3820b0ee082c20b820b082ec20b0e082c3bbbc32082c3b02e0c80f0ec20b8320cb0a082c3bc20bba802f030380ee830c20b8082eec20b0c3830ee082c30e0bb082c20b830ec30e0cb830e0b082ee082c20b80a0bc20b082e08c3bb082c3820b2c38320b0ee8302380ee0282f082c20b830ec20f0e820b086eeeee⟩

def LowPriceR11B96I59S10P105 : Quote := Quote.make 11 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR11B96I59S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 409 leaves
def LowPriceR11B96I59S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 12937 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec200b02ec20cbba802c300b80b080eee03802ec203b0c20b820b080eee00b83082ec20b0c3830ee082c30e0c3bbbb0c3830a082c20bbc30e0832c20bb8203b0830ee0c38302ec30e02c3bb082c28320cb082ee02c20b820b082ec20b0e082c3b820b082e0c3b08c3830eec320cb082e0c82c20bbbc20cb20c820bcba802e0382f0380ec3082e0282f082c30e03b820b082ee80e03b082c0a0b823082eec30e0c3b0c382e082c20bb082c38230ee08c3820bc320bb082c8232e820b0c382e0282f0c382c3282309eeeee⟩

def LowPriceR11B96I59S11P105 : Quote := Quote.make 11 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR11B96I59S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 427 leaves
def LowPriceR11B96I59S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 8491 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00f0302eec2080b02ec0bba83002e800e8082eec0e0c20bb02c20b80e0c0bb0c0b820b082eee082c0e0c20bb82082f0c20b83082eec20b082e082c0e0c3bb0830ec20c3b830e0c3b0c3830eee0380ec30e0c3b80e0b0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbb0c380b0a082c0bbc202cb820b082e0832c20bb0c832e0c82c20b820b082ec320cbbc0b2083cba8020b8082ee020b82f082c0a03b820b082ec20b082e0c280ef082c20b82308ee83082e03b082c20b82308eec20b0e0cb082e083c3b082e823082e08f082c28309eeeee⟩

def LowPriceR11B96I59S12P105 : Quote := Quote.make 11 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR11B96I59S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 376 leaves
def LowPriceR11B96I59S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 12801 2000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8008200bbc00bb0c38203b02ee02c0e0c0bb80b03c203ba082c3082e0c20bbbc0b02e082c20bb0832e0c3830ec20cb830e082f0c832ec320cbbba802c0380ee0c0e03bb0380ec20b082e082c20bb80e03b082c20b820b082eec20b082e082c20bb0ca082c23820b0ec20bb80e03b0c20b8308ee0380ec30e0c3bb082c3830ec20b8320cb0eee802e0280ef0c20b83082ec20b0c3830ee0c2830ef0c82c3820b0ee83082e0c20bb0c3830ec320cb830e0b0c3831eeeeeee⟩

def LowPriceR11B96I59S7P105 : Quote := Quote.make 11 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR11B96I59S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 562 leaves
def LowPriceR11B96I60S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 5644 625, Fr.frac 1 256, Fr.frac 126352259 134217728,
    0xba80000ee0c080ee0c02e0c203bbbba8003b02c30c0e03ba0c082e0c20bbb8203b082c3082e0c20bb820b0c20b83082eeee82080ef080ec0e0c20bb0380ec3082e0c203bb830e0c0bb082c0e03b820b0c3830eeee8082e02c0e00bbb0c20b83082ec3082e0c383082ef03830ec30e0c0bb830e080ef02c20b820f080eeee820b03830ee080ec3082e02c203bbb02c20b820b0380eec0e0c3b0c20b820b082ee0c0b83082ec20b080ee080ec30e0c3bbb8203b0c383082ee0c38302ec20b082e082c0e0c3bbb082c20b820b03830eec30e0c3b0c20b80b082ee0c0b80b082ec20b080ee080ec30e0c3bbb80e0c3b0c0b80b082ee0c0b80b082ec20b080ee080ec30e0c3bbb082c207b9c30e1c7b0c0b8709ee79eeeeeeee⟩

def LowPriceR11B96I60S0P105 : Quote := Quote.make 11 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR11B96I60S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 406 leaves
def LowPriceR11B96I60S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 18317 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xc002ec202cbba8002e002e00e03bbb08203bc30e080ec20c3bb83082e02c203bb080ec0f02e830e0c20bb02c3820b02eee082c0e0c3b820b0c0b83082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c3bbbc320832c0bb02e0c3820f0ec20b8320cb0a0c82c3bc20bba802f030380ee8300e8082eec20b0c3830ee082c30e03bb082c20b82308ec230e0c3b830e0cb0c82ee082c20b8308ec20b082e08c3bb082c3820b2c38320b0ee8302380ee0282f082c32830ec20b0e820b086eeeee⟩

def LowPriceR11B96I60S10P105 : Quote := Quote.make 11 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR11B96I60S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 425 leaves
def LowPriceR11B96I60S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 26049 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ec200b02ec202cbba802c300b83080eee0802ec203b0c20b820b080eee038082ec20b03830ee082c30e0c3bbbb0c3830a082c20bbc30e0830ec20bb8203b0830ee0c38302ec30e082c0bbb0832c328320c3b082ee02c20b820b082ec20b082e082c20bb820b082e0c23b082c238230eec30e0cb082e0c832c20bbbc20cb2082c8320bcba802e0382f0280ec3082e0c3b082c30e03b820b082ee80e0b082c308e823082eec30e0c3b0c3832e082c20bb082c23820b0ee08c23832c320bb082c8232e8230c382e0282f08c282c3282309eeeee⟩

def LowPriceR11B96I60S11P105 : Quote := Quote.make 11 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR11B96I60S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 385 leaves
def LowPriceR11B96I60S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 33089 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800200bbc00bb0c38203b082ee02c0e0c0bb80b03c203ba082c3082e02c20bbbc0b02e082c20bb0832e0c3830ec20cb830e082f0c832ec320cbbba802c0380ee0c0e03bb080ec20b082e082c20bb80e03b082c20b820b082eec20b082e082c20bb0ca082c20b820b08ec20bb80e03b082c20b83082ee0380ec30e0c3bb082c38230ec20b830e0cb08eee802e0280ef0c30e83082ec0e0b0c3830ee083c20bb0c82c3820b0ee83082e0c20bb0c3830ec20f0e830e0b0c3831eeeeeee⟩

def LowPriceR11B96I60S7P105 : Quote := Quote.make 11 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR11B96I60S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
