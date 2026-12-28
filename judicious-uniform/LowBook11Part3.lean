module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 419 leaves
def LowPriceR10B96I57S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 379 125, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3c0302ec202cbba80c0802ee0c30380ee02c3082e0c20bbbb02c30e80e0c0bb02c2820b082eec32082c3b0e80b080ee082c30e0c3bb0830ec20cb830e082c20bb0c3830eee0380ec3082e0c20bb830e0c3b082c20b83082eec20b082e082c20bb0c3830ee082c20b820b08ec30e0cbbb082c820b2c820b2082cb0eee80e0380ef0c20f0c20b83082ee820b0c0e0b83082eec0e03b0c3830ee082c30e0bb0c3830ec320b8320b082ee083c20b820bc20b0e0c3bb08c832c820b2e8230c2380ee0282f082c20b830ec230e820b086eeeee⟩

def LowPriceR10B96I57S10P105 : Quote := Quote.make 10 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR10B96I57S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 440 leaves
def LowPriceR10B96I57S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 11081 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbbc00b02ec0cbba8002ec03b0c0b820b0383082eee00b83080eec0e0c20bb082c203b8203b0c3830eee02c20b820b082ec30e0c3b0c20b83082ee0c3830ec308e0c3bbbb082c30e80b02e082c20bb0c820b0eec20b2820c3b0832e0c380b0ec30e0c3bb082c3820b0ee082c20b820b08ec30e0c3b8230e0c3b0c832ec20b0e082c3bb082c820b2ee80380ee020b80ef020b83082ec20f082e0380ef0c382c30e0c3b820f082ee8082e03b082c30e0b820b082eec30e0b082e082c23b08c3832e0c3820bc20bb08c832e820b0c382e0282f0c82c3282309eeeee⟩

def LowPriceR10B96I57S11P105 : Quote := Quote.make 10 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR10B96I57S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 474 leaves
def LowPriceR10B96I57S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14857 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b0202c203bbc00b0ec0bba80f000ee8002e83020b8082eeec02e02c20c0bbb082c20b8302e082c20bb02c0b820b082eee03830ec0b082e082c203bb83082e0380ef082c30e0c3b82082f0c380eeec203b0830ee0c3830ec30e0c3bb0830ec20b830e0c3b0c832ee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c832e0c3832c20bbbb082c2832082c3b082ec32820b0e082c3b082e082c3820b0ec20bb082ee830c082e023b830382ee00a0b80ef0382c23082e0c23b820b0c382ec2082f082e0c382f082c20b8230ee823082e0c3b082c20b830eec320b08e08c3b082e820b082e08f082c2836eeee⟩

def LowPriceR10B96I57S12P105 : Quote := Quote.make 10 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR10B96I57S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 601 leaves
def LowPriceR10B96I57S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 5141 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xf00ec00ec202c03bbb020830ec20bbc02cba800b830380eee0082e023b80a0bf0280b080eec302e0820bc20c3bb02c20b830e02c20bb0c3820b082eee820b0c20b83082ee0380ec0b082e0c20bbb082c0e0c0bb80e03b0c20b83082eec2082f082e082c20b820b082ef0830ec20c3b830e082f0c3830eee80e03b0c20b83082ee0382c308e0c3bb082c20b820b082ec20b082e082c20bb820b082e0c23b082c20b8230eeeec20b082e0c3820b082ec30e082c3bb082c3820cb082ee082c20b8320cb082ec20b082e082c20bb832082f082e082c3830ef082c238230eec320c3b082e0c832c20bbb0832c8320cb2e820b0c20b80ee0c280ef082c20b823082ec30e0b0c382e082c20bb80e0b0c382ee08c20b82f082c20b820b08ec20f0e8320b082ec20b0e830e0f086eeee⟩

def LowPriceR10B96I57S14P105 : Quote := Quote.make 10 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR10B96I57S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 403 leaves
def LowPriceR10B96I57S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 207 40, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800b02c20c0bb0c820c3b02ee80e0203bb0c30e80b028302eec0b02e082c20bb0832e820b0c20b83082ee0380ec20b082e082c20bbb082c2820b082ec32820b082e082c20bb082eeee83080ec30380ee03c302e0c20bbb0380ec20b082e082c20bb80e03b082c20b823082eec20b0e082c3b082e082c38230ec23b80e03b0c23830ee0380ec30e0c3bb0c3832c38320cb0eee8082e02808ef0c0e0b83082ec20f0c382e0c23830ef082c3820f0ee83082e0c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR10B96I57S7P105 : Quote := Quote.make 10 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR10B96I57S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 557 leaves
def LowPriceR10B96I58S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 71117 10000, Fr.frac 1 256, Fr.frac 995597 1048576,
    0x3ba800c00ee03c3080ee03c3082e0c0e03bbbba80203b082c300b8082ee02c3082e0c20bbb80e03b082c3082e0c20bb820b0c20b83082eeee820802ef03802ec302e0380ef0380ec3082e0c20bb830e082f02c203b820b03830eeee83082e02c0e0c0bbb0c20b83082ec0e03b0c30e80b082ee0c383082ec20b080ee082c30e0c3bbb820b03830ee0380ec3082e082c203bbb02c20b820b0380eec0e0c3b0c0b80b082ee0c383082ec20b082e082c0e0c3bbb8203b0c383082ee0c383082ec20b082e082c0e0c3bbb082c20b820b03830eec0e0c3b0c383082ee0c383082ec20b082e082c0e0c3bbb80e0c3b0c0b80b082ee0c0b80b082ec20b080ee080ec30e0c3bbb082c20b9c0e0c3b0c383082ee79eeeeeeee⟩

def LowPriceR10B96I58S0P105 : Quote := Quote.make 10 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR10B96I58S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 432 leaves
def LowPriceR10B96I58S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 3077 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec0302ec202cbba800802ee0c3080ee02c3082e0c20bbbb0380e0c0bbc302e0820bc20c3bb80b080ee082c0e0c0bbb03830ec20cb8302e082c20bb0c380b0eee0380ec3082e02c20bb80e03b082c20b823082eec20b082e082c20bb082c3820b0ee082c20b820b082ec230e0cbbbc32082c3b0e0c820bc0b820b0e082cbc20bba80e082f0c20f0c20b83082ee80b0c0e0b83082eec0e03b0c23830ee082c30e0bb08c3830ec320b8320b082ee083c20b820bc20b08e0c3bb082c832c38320b2e8230c2380ee0282f082c20b830ec230e820b086eeeee⟩

def LowPriceR10B96I58S10P105 : Quote := Quote.make 10 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR10B96I58S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 454 leaves
def LowPriceR10B96I58S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 22309 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xeec200b02ec0cbba8002ec0b00b820b0383082eee00b83080eec0e0c20bb082c203b8203b0c38302eee0c20b820b082ec0e0c3b0c20b83082ee0c3830ec3082e0c3bbbb0c0b80b02e082c20bbc30e0820bc0bb80e0c3b0830ee0c3820b082ec30e0c3bb082c0b820b082ee082c20b820b082ec30e0c3b820b08e0c3b0c3832ec20b08e082c3bbc20cb20c820bcba80380ee020b80ef020b8082ec20f082e0380ef0c382c30e0c3b820f082ee8082e03b082c30e0b820b082eec30e0cb082e082c20bb082c3832e0c3820bc20bb08c832e820b0c382e0282f0c82c3282309eeeee⟩

def LowPriceR10B96I58S11P105 : Quote := Quote.make 10 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR10B96I58S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 483 leaves
def LowPriceR10B96I58S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 14821 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b002f0302eec2080b0ec0bba80f002e8002e83038082eeec02e02c20c3bb082c20c3b8302e082c20bb02c0b820b082eee0380ec0b082e082c203bb8302e0380ef082c0e0c3b82082f0380eeec203b03830ee0c3830ec30e0c3bb0c3830ec20cb830e0c3b0c3830eee0c3830ec308e0c3b830e0c3b0c3830eec30e0c3b0c3832e0c3832c320bbbb0c3830e082c3bc20cb820b082e082c20bb082e082c23820b0ec20bbc320cba830c082e03b830382ee00a0b80ef0382c3082e0c23b820b0382ec2082f082e0c382f082c20b8230ee823082e0c3b082c20b8230eec30e0cb082e08c3b082e823082e08f082c2836eeee⟩

def LowPriceR10B96I58S12P105 : Quote := Quote.make 10 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR10B96I58S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 411 leaves
def LowPriceR10B96I58S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 53383 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba800b0380e0203bbc20c0bb0c3820c3b02ee03c30e03c20bb820b0c20b83082ee0380ec20b082e082c20bbbc0b02e082c20bb0832e0c3820bc20b820b082e082c20bbc320cbbba8080ec30380ee03c3082e0c20bbb0380ec20b082e082c20bb80e03b082c20b820b082eec20b082e082c3b082e082c3820b0ec20bb80e03b08c20b830ee0380ec30e0c3bb08c3832c38320cb0eee8082e02808ef0c0e03b83082ec0e0f0c3830ee0c20b830ef082c3820f0ee83082e0c20bb0c3830ec320cb830e03b0c3831eeeeeee⟩

def LowPriceR10B96I58S7P105 : Quote := Quote.make 10 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR10B96I58S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 599 leaves
def LowPriceR10B96I59S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 3711 500, Fr.frac 1 256, Fr.frac 127239143 134217728,
    0x3ba800c00ee03c3080ee03c302e0c0e03bbbba80203b082c3020b8082ee02c3082e0c20bbb80e03b082c3082e0c20bb8203b0c20b83082eeee820802ef03802ec302e02802ef0380ec3082e02c20bb830e0c0bb082c0e03b820b0c3830eeee83082e02c0e0c20bbb0c20b80b080eec0e03b03820bc30e0c0bba0c0b83082ec20b02830ee080ec30e0c0bbbb820b03830ee0380ec3082e082c203bbb02c20b820b03830eec0e0c3b0c20b820b082ee0c0b80b082ec20b080ee080ec30e0c3bbb8203b0c383082ee0c383082ec20b082e082c0e0c3bbb082c203b820b0c3830eec30e0c3b0c20b80b082ee0c0b80b082ec20b080ee080ec30e0c3bbb80e0c3b0c0b80b082ee0c0b80b082ec20b080ee080ec30e0c0bbbb082c203b9c30e0c3b0c0b80b082ee79eeeeeeee⟩

def LowPriceR10B96I59S0P105 : Quote := Quote.make 10 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR10B96I59S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 445 leaves
def LowPriceR10B96I59S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 31229 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xec0302ec202cbba80002ee0c080ee02c082e0c20bbbb080e0c0bbc302e0820bc20c3bb80b082e082c0e0c0bbb03830ec320c3b80b082e082c20bb02c3820b0eee0380ec3082e0c20bb80e03b082c20b823082eec20b082e082c20bb082c3820b0ee082c20b820b082ec20b0e0c3bbbc32082c3b02e0c820bc20b820b0e082c3bc20bba82082f0c20f0c20b83082ee80b0c0a0b83082eec0e03b0c20b830ee0382c30e0bb082c23830ec320cb830e0b082ee082c20b80a0bc20b08e0c3bb082c8232c38320b0ee830c2380ee0282f082c20b830ec20f0e820b086eeeee⟩

def LowPriceR10B96I59S10P105 : Quote := Quote.make 10 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR10B96I59S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 479 leaves
def LowPriceR10B96I59S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 22449 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xeec200b02ec0cbba8002ec0b00b80b0383082eee00b83080eec0e0c20bb082c203b8203b0c38302eee0c20b80b082ec0e0c3b0c20b80b082ee0c3830ec3082e0c23bbbb0c0b80b082e082c20bbc0b0e0820bc20bb80e0c3b0c830ee02c0b820b082ec0b0e082c3bb082c20b8320cb082ee082c20b820b082ec20b0e082c3b820b082e08c3b0c3830eec320cb082e082c23bbc20cb20c820bcba8080ee02380ef020b8082ec23082e0280ef0c380ec30e0c3b820b082ee808e03b082c30a0b820b082eec30e0c3b0c82e082c20bb082c3832e08c3820bc320bb082c832e820b0c382e0282f0c82c3282309eeeee⟩

def LowPriceR10B96I59S11P105 : Quote := Quote.make 10 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR10B96I59S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 494 leaves
def LowPriceR10B96I59S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 7387 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3b002f0302eec2080b02ec0bba80f002e8002e80380eeec02e02c203bb082c20c3b8302e082c20bb02c20b820b082eee080ec3082e082c20bb830e0282f082c0e03b820b0382eec203b03830ee0c3830ec30e0c20bbb0c3830ec320c3b830e082c0bb0c3830eee0c3830ec20b082e08c23b830e0c3b0c3830eec20b08e08c3b0c3830ee0c3830ec320bbbb03c380b0e082c0bbc20cb820b082e082c20bb0c832e082c20b820b0ec320bbc3208cba830c0e03b830382ee00a0b80ef082c30a0c23b820b0382ec20b0c382e0c282f082c20b8230ee823082e0c3b082c20b8230eec230e0cb082e08c3b082e823082e08f082c2836eeee⟩

def LowPriceR10B96I59S12P105 : Quote := Quote.make 10 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR10B96I59S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 421 leaves
def LowPriceR10B96I59S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 441 80, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8030380e0203bbc20c0bb0c3820c3b02ee03c30e03c20bb820b0c20b83082ee0380ec20b082e082c20bbbc0b02e082c20bb0832e0c3820bc20cb820b082e082c20bbc320cbbba8080ec30380ee03c3082e0c20bbb0380ec20b082e082c20bb80e03b082c20b820b082eec20b082e082c20bb082e082c3820b0ec20bb830e03b082c20b8308ee0380ec30e0c3bb082c3830ec238320cb0eee8082e02808ef0c0a03b830382ec0e03b0c3830ee0c28308ef0c82c3820b0ee80b082e0c20bb0c3830ec320cb830e0b0c3831eeeeeee⟩

def LowPriceR10B96I59S7P105 : Quote := Quote.make 10 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR10B96I59S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 644 leaves
def LowPriceR10B96I60S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 77601 10000, Fr.frac 1 256, Fr.frac 127030925 134217728,
    0x3ba800c00ee03c3080ee03c302e0c0e03bbbba80203b082c300e8082ee02c3082e0c20bbb80e03b082c3082e0c20bb8203b0c20b83082eeee8200bb03802ec302e02802ef03830ec3080ee082c0e03bb830e0c20bb082c0e0c3b8203b0c3830eeee83082e02c0e0c20bbb0c20b80b080eec0a0c3b0c3830ec30e0c20bba0c20b83082ec20b082c20ba0380ec303a0c20bbbb820b038302ee0380ec3082e082c203bbb082c203b820b03830eec30e0c3b02c20b820b082ee0c20b820b082ec20b03830ee0380ec30e0c0bbbb80e03b0c0b80b082ee0c383082ec20b080ee082c30e0c3bbb082c203b8203b0c3830eec30e0c0bb02c20b820b082ee0c20b820b082ec20b03830ee080ec30e0c3bbb830e0c3b0c20b820b082ee0c20b820b082ec20b0830ee03830ec30e0c0bbbb082c207b9c30e1c7b0c20b82709ee79eeeeeeee⟩

def LowPriceR10B96I60S0P105 : Quote := Quote.make 10 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR10B96I60S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 452 leaves
def LowPriceR10B96I60S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 15849 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c0302ec202cbba80002ee0c080ee0c02e0c20bbbb080e00bbc302e0820bc20c3bb80b082e082c0e0c0bbb03830ec320c3b80b082e082c20bb082c3820b0eee080ec3082e0c20bb80e03b082c20b820b082eec20b082e082c20bb082c3820b0ee082c20b820b082ec20b0e082c3bbbc320832c3b02e0c820cbc20b8320b0e082c3bc20bba82082f0c20f0c20b83082ee830c0a0b83082eec0e03b0c20b830ee0382c30e0c3bb082c20b8230ec30e0cb830e0cb082ee082c20b80a0bc20b08e0c3bb082c8232c38320b0ee830c2380ee0c23b082c20b830ec20f0e820b086eeeee⟩

def LowPriceR10B96I60S10P105 : Quote := Quote.make 10 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR10B96I60S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 426 leaves
def LowPriceR10B96I60S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 56983 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8030380e0203bbc200bb0c3820c3b082ee03c30e0c20bb820b0c0e83082ee0380ec20b082e082c20bbbc0b02e082c20bb0832e0c3830ec20cb820b0ca082c20bbc320cbbba8080ec303802ee03c3082e0c20bbb0380ec20b082e082c20bb80e0c3b082c20b820b082eec20b082e082c20bb082e082c23820b0ec20bb830e0c3b082c20b820b082ee0c380ec30e0c3bb082c38230ec20b8320cb0eee8082e020bb0c0a03b830382ec0e03b0c3830ee0c28308ef0c82c3820b0ee80b082e0c20bb0c3830ec320cb830e0b0c3831eeeeeee⟩

def LowPriceR10B96I60S7P105 : Quote := Quote.make 10 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR10B96I60S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 707 leaves
def LowPriceR10B96I61S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 40647 5000, Fr.frac 1 256, Fr.frac 63405413 67108864,
    0x3ba800c00ee03c3080ee03c302e0c0e03bbbba80203b082c300e83082ee082c3082e0c20bbb80e03b082c3082e0c203bb80e03b0c0e03b80b0380eeeee8200bb02802ec3082e03c203bb03830ec20b0380ee082c0e0c3bb8302e0c20bb082c30e0c3b80e03b0c3830eeee83082e02c0e0c20bbb0c20b80b080eec20f080ee0c20b80b082ef0c3830ec3082e02c20bb8302e02830ef082c203b8203b0c3830eeee820b038302ee0380ec3082e082c203bbb082c203b820b03830eec30e0c20bb082c30e820b080eee02c20b820b082ec203b0c3830ee03830ec302e0c20bbbb80e0c3b0c20b80b082ee0c0b83082ec20b080ee080ec30e0c3bbb082c0e0c3b8203b0c38302eec30e0c20bb082c20b820b080eee02c20b820b082ec20b03830ee03830ec30e0c20bbbb830e0c0bb02c20b820b082ee0c20b820b082ec20b03830ee03830ec30e0c20bbbb082c0e1c7b9c30e1c27b082c20b82709ee79eeeeeeee⟩

def LowPriceR10B96I61S0P105 : Quote := Quote.make 10 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR10B96I61S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 476 leaves
def LowPriceR10B96I61S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1287 400, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2c2002ec202cbba8000ee0c080ee0c02e020bbbb08200bbc302e0820bc20c3bb80b082e082c0e0c0bbb03830ec30a02c3b80b082e082c20bb082c0b820b082eee080ec3082e0c20bb80e03b082c20b820b082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b08e082c3bbbc0b20832c0bb02e0c38320cbc20b8320cb0e0c82c3bc20bba82082f0c20b0c20b83082ee830c308e83082eec0e03b08c20b8308ee0382c30e0c3bb082c20b820b08ec230e0cb830e0cb0c82ee082c20b82308ec20b082e08c3bb082c3820b2c38320b0ee830c20b80ee0c23b082c32830ec20b0e820b086eeeee⟩

def LowPriceR10B96I61S10P105 : Quote := Quote.make 10 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR10B96I61S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
