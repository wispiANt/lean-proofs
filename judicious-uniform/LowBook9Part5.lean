module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 553 leaves
def LowPriceR8B96I58S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 15607 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x300c203bbc2080b02ec0cbba802f00e8028082eec20c0bb02c203b80e0c0bb02c20b820b080eeee02c0e0c0bb82082f0c20b83082eec20b080ee082c30e0c3bb03830ec30e0c3b8302e02c20bb082c20b820b082eee0380ec30e0c3b830e03b0c3830eec20b082e082c20bb082c20b820b082ee08c23830ec230e0c3bbbb0830ec30e820b082e082c20bb0c820b2ec20b2830e0c3b0832e0c3820b0ec320cbb082c3820b0ee08c3830ec320cb830e0cb082ec20b0e08cbb082c8232ee83020b8082ee008e80ef082c0e03b820b0382ec0e082f0c380ee0c23830ef0c3830ec30e0b820f082ee823082e0c23b082c20b820b08eec20b082e08c3b0c82e0c823c23b0c832e80e0b0c382e0c3b082c3282309eeeee⟩

def LowPriceR8B96I58S11P105 : Quote := Quote.make 8 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR8B96I58S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 589 leaves
def LowPriceR8B96I58S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10437 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x3bb0200ec202c0bbbc2080b0ec0bba820380ef00b0383082ee80b02c20f03830ee820b082c0e03b820b0380eeeec0b082e038302ec302e082c20bbb0830ec20c3b820b082e0830ec20c3bb082c0b820b082eee02c20b820b080eec203b0c3830ee0c3830ec30e0c0bbb82082f0c3830ee082c20b83082ef0c3830ec308e0c3b830e082f0c3830eeec30e0c3b0c3830ee02c0b820b082ec30e0c3bb0c830ec20b830e0c3b082ee08c3830ec30e0c3b830e0c3b0c382ec320cb082e082c20bbbb082c283202c3b082ec32820b0e082c3b082e08c832c20bb082ee820b0382c20b082e0c20bb820b0c2382ee0c308e80ef0c23830ec20b082e0c3b820b0c382ec20f082e082f08c3832e820b082e0c3b082c23832ec20b0e0c3b082e82308e03b08c2836eeee⟩

def LowPriceR8B96I58S12P105 : Quote := Quote.make 8 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR8B96I58S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 528 leaves
def LowPriceR8B96I58S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 7353 2000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0c0bbba8000bb00ec0e03c20c3bb02c3820c3b02ee8080ee02c02e0c20bbb02c0e0c3b8203b0c20b80b082eec20f02e082c3820b0ef082e80e0c0bb082c20b820b082ee0c20b83082ec20b082e082c20bbb082c3820b0ec20b820b0e082c3b082eeee802f00e8080eec203b0c0e03b830380eee03820bc20b0380ee083c0e03bbb0c20b83082ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b0e082c3b08e082c38230ec3b83082e0c3b082c20b8230ee0c3830ec30e0c3bb0c832c38320cb0eee830380ee0c0e03bb082c30e0c3b820b0c380eec30e082f0c3830ee08c20b830ef082c3820f0ee820b0380ee08c20bb0c3830ec320cb830e0b0c3831eeeeeee⟩

def LowPriceR8B96I58S7P105 : Quote := Quote.make 8 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR8B96I58S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 879 leaves
def LowPriceR8B96I59S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 12727 2500, Fr.frac 1 256, Fr.frac 64285711 67108864,
    0xbba80030802ee80b0c0f038302ee820b0c0e03b80b0c20b83082eeeee8302c0e00bb0380ec20b0c20b83080eee080ec30380ee0c0e03bbb830e0c20bb0380ec30380ee082c0e03bb80e0c3b082c0e03b820b0380eeeee80e0203bb00b83082ec3080ee0c20b83082ef0c38302ec20b0c3830ee082c30e0c3bb83082e02830ef0380ec30e0c3b830e0c3b0c38302eeee80b0380ee080ec302e02c20bbb02c203b820b03830eec302e0c20bb082c3082e820b0c2830eee02c20b820b082ec0e03b0c383082ee0c3830ec3082e082c20bbbb8203b0c0b83082ee0c383082ec20b080ee082c30e0c3bbb082c0e0c3b8203b0c38302eec302e0c20bb082c20b820b03830eee082c20b820b080eec203b0c3830ee0c3830ec302e02c20bbbb830e0c0bb02c20b820b082ee0c20b820b082ec20b03830ee03830ec30e0c20bbbb080ec30e0c3b80e0c3b0c0b83082eec302e02c20bb082c20b820b080eee082c20b820b080eec203b0c3830ee0c3830ec302e02c20bbbb830e0c20bb082c20b820b080eee082c20b820b080eec203b0c3830ee0c3830ec3082e082c20bbbb080ec30e0c3b9c302e02c20bb082c20b820b081eee79eeeeeeee⟩

def LowPriceR8B96I59S0P105 : Quote := Quote.make 8 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR8B96I59S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 545 leaves
def LowPriceR8B96I59S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 21709 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc00b02ec202cbba800ec30383080eee080ec203b0c20b80b080eee03830ec20b03830ee082c30e0c3bbbb080ec0f02e8302e082c20bb082c20b820c3b082eec32080bc3b0e8203b0c38302ee0c383082ec20b082e082c20bbb0c380b0ec320cb820b02e082c20bb0c832ee02c20b820b082ec20b082e082c20bb820b082e08c20bb082c20b820b082eec20b082e082c20bb0c832e082c38230ec320cbbb082c820b2c820b208cb2ee8082e00e80ef0380ec3082e0382f082c30e0c3b820f0382ee80e03b082c308e03b820b082eec308e0c3b08c3830ee0c382c30e0bb0c3832c20b820b08ee083c20b820bc230e0c3bb0c832c820b2e820b0c20b830ee0c23b082c23830ec230e820b086eeeee⟩

def LowPriceR8B96I59S10P105 : Quote := Quote.make 8 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR8B96I59S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 570 leaves
def LowPriceR8B96I59S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3137 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x300c203bbc2080b02ec0cbba80f00e8028082eec200bb02c203b80e0c0bb02c20b820b080eeee02c0e0c0bb82082f0c20b83082eec0b082e082c0e0c3bb03830ec30e0c0bb8302e02c20bb082c20b820b082eee0380ec30e0c3b80e03b0c3830eec20b082e082c20bb082c20b820b082ee08c20b830ec20b08e0c3bbbb0830ec0f0e820b082e0832c20bb0c820b0eec20b2830e0c3b0c832e082c3820b0ec320cbb082c3820b0ee082c38230ec320cb830e0c3b0c82ec20b0e082c3bb082c820b2ee8020b8082ee00e80ef082c0e03b820b0382ec0e082f0c380ee0c20b830ef0c3830ec30e0cb820f082ee823082e0c23b082c20b820b082eec320b082e08c3b0c832e0c3823c20bb0c832e80e0b0c382e0c3b0c82c3282309eeeee⟩

def LowPriceR8B96I59S11P105 : Quote := Quote.make 8 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR8B96I59S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 541 leaves
def LowPriceR8B96I59S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 2373 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0c0bbba8000bb00ec0e03c20c3bb02c3820c3b02ee8080ee02c02e0c20bbb02c0e0c3b8203b0c20b80b082eec20f02e082c3820b0ef0832e80e0c0bb082c20b820b082ee0c20b83082ec20b082e082c20bbb082c3820b0ec20b820b0e082c3b082eeee802f00e8080eec203b0c0e03b830380eee03820bc20b0380ee083c0e03bbb0c20b83082ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b0e082c3b082e082c3820b0ec3b83082e0c20bb082c20b820b082ee0c3830ec230e0c3bb0c3832c38320cb0eee80380ee0c0e03bb082c308e0c3b820b0c380eec30e082f0c3830ee082c20b8308ef0c82c3820f0ee820b0380ee08c20bb0c3830ec320cb830e0b0c3831eeeeeee⟩

def LowPriceR8B96I59S7P105 : Quote := Quote.make 8 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR8B96I59S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 949 leaves
def LowPriceR8B96I60S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 53259 10000, Fr.frac 1 256, Fr.frac 128399225 134217728,
    0xbba80030802ee80b0c3038302ee80b0c03a03b80b0c20b83082eeeee8302c0e00bb0380ec20b0c20b830380eee080ec30380ee0c0e03bbb8302e0c20bb0380ec20b0380ee082c0e03bb830e0c3b082c0e03b820b0c3830eeeee80e0203bb00b83082ec3080ee0c30e83082ef0c383082ec20b0c3830ee080ec30e0c3bb83082e083c203bb03830ec30e0c3b830e0c3b0c0b83082eeee80b0380ee082c3082e0c20bbb082c203b820b03830eec3082e0c20bb0c38203bc20b082e082c203bba082c20b820b080eec0e0c3b0c30e83082ee0c38302ec20b082e082c20bbbb8203b0c20b80b082ee0c383082ec20b080ee082c30e0c3bbb082c0e0c3b80e03b0c383082eec3082e02c20bb082c203b820b0c3830eee082c20b820b0380eec0e0c3b0c38302ee0c3830ec0b082e082c20bbbb830e0c0bb082c20b820b080eee02c20b820b082ec203b0c3830ee03830ec302e02c20bbbb080ec30e0c3b830e0c3b0c20b80b082eec3082e082c20bb082c20b820b03830eee082c20b820b03830eec0e0c3b0c3830ee0c3830ec3082e082c20bbbb8302e02c20bb082c20b820b03830eee082c20b820b03830eec0e0c3b0c3830ee0c38302ec3082e082c20bbbb03871ec30e1c7b9c3082e09c27b082c20b827039ee79eeeeeeee⟩

def LowPriceR8B96I60S0P105 : Quote := Quote.make 8 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR8B96I60S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 562 leaves
def LowPriceR8B96I60S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 22017 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc200b02ec202cbba800ec30383080eee080ec20b0c20b80b080eee0380ec20b03830ee082c30e0c3bbbb080ec0f02e8302e082c20bb082c20b820c3b082eec320820bc3b0e8203b0c38302ee0c383082ec20b082e082c20bbb0c380b02ec320cb820b082e082c20bb0c3830eee0c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b082e082c20bb0c3832e082c20b820b0ec320cbbb082c820b2c2820b2082cb0eee8082e00e80ef080ec30e082f082c30e0c3b820b0382ee80e03b082c30a0c3b820b082eec3082e0c3b082c23830ee0c3830ec30e0cbb0c3830ec20b8320b082ee082c20b8320bc20b0e0c3bb0c832c820b2e820b0c20b80ee0c23b082c23830ec230e820b086eeeee⟩

def LowPriceR8B96I60S10P105 : Quote := Quote.make 8 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR8B96I60S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 562 leaves
def LowPriceR8B96I60S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 9813 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0bbba8003b00ec0e03c20c3bb02c3820c3b02ee8080ee0c02e0c20bbb02c0a0c3b8203b0c20b80b082eec20b02e082c2820b0ef0832e80e0c0bb082c20b820b082ee0c20b83082ec20b0830ee080ec30e0c3bbb082c3820b082ec20b820b082e082c23b082eeee802f00e8082ec203b0c0e03b830380eee03820bc20b0380ee082c0e03bbb0c20b83082ec0e03b0c3832e0382c320bb80b082e0c20bb082c20b820b082eec20b0e082c3b082e082c3820b0ec23b83082e0c20bb082c20b820b082ee0c23830ec20b08e0c3bb08c3832c38320cb0eee80380ee0c0e03bb082c303a0c3b820b0c380eec30e0c3b0c3830ee082c3283082ef0c82c3820b0ee820b0380ee08c20bb0c3830ec320cb830e0b0c3831eeeeeee⟩

def LowPriceR8B96I60S7P105 : Quote := Quote.make 8 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR8B96I60S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1035 leaves
def LowPriceR8B96I61S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 27913 5000, Fr.frac 1 256, Fr.frac 256434291 268435456,
    0xbba80030802ee80b0c3038302ee80b0c03a03b80b020b83082eeeee802c0e00bb0380ec20b0c203b830380eee0380ec30380ee082c0e03bbb8302e0c20bb0380ec20b0380ee082c0e0c3bb830e0c3b082c30e0c3b820b0c3830eeeee80e0203bb00b83082ec0b080ee0c30e83082ef0c0b83082ec203b0c3830ee0380ec30e0c3bb80b082e082c0e03bb0c3830ec30e0c20bb830e0c3b0c20b820b082eeee80b0380ee082c3082e0c20bbb082c0e03b820b038302eec30c3a02c20bb0c0b83082ec20b080ee082c0e0c3bba082c20b820b0380eec30a0c3b03830ec30e0c3ba0c383082ec20b0c3a082c203bbbb80e03b0c20b80b082ee0c383082ec20b080ee082c30e0c0bbbb082c30e0c3b80e0c3b0c20b80b082eec0b082e082c20bb082c0e0c3b80e03b0c3830eee082c203b820b03830eec30e0c3b0c0b80b082ee0c383082ec20b082e082c20bbbb830e0c20bb082c20b820b080eee02c20b820b082ec203b0c3830ee0c3830ec302e02c20bbbb03830ec30e0c0bb830e0c3b02c20b820b082eec0b082e082c20bb082c0e03b8203b0c3830eee082c203b8203b0c3830eec30e0c3b0c383082ee0c383082ec20b082e082c20bbbb83082e082c20bb082c20b820b03830eee082c20b820b03830eec0e0c3b0c38302ee0c38302ec0b082e082c20bbbb0c3871ec30e1c27b9c20b082e09c27b082c203b8271c79ee79eeeeeeee⟩

def LowPriceR8B96I61S0P105 : Quote := Quote.make 8 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR8B96I61S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 570 leaves
def LowPriceR8B96I61S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2233 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc200b02ec202cbba802c0383080eee080ec0b0c0b83082ee0380ec20b0380ee082c30e0c3bbbb082c0f02e8302e082c20bb082c20b820c3b0832eec0b20820bc3b0e8203b0c38302ee0c383082ec20b082e082c20bbb0c3820b082ec320c3b820b082e082c20bb02c3820b0eee0c20b80b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b082e082c20bb082c3830ee082c20b820b08ec320cbbb082c820b2c2820b2082cb0eee8082e0280ef080ec0e082f082c30e0c3b820b0382ee80e03b082c30a0c3b820b082eec3082e0c3b082c20b8230ee0c3830ec30e0c3bb08c3830ec320b8320b082ee082c20b8320bc20b0e0c3bb08c832c3820b2e820b0c20b80ee0c23b082c23830ec230e820b086eeeee⟩

def LowPriceR8B96I61S10P105 : Quote := Quote.make 8 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR8B96I61S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 586 leaves
def LowPriceR8B96I61S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 65 16, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0bbba8003b00ec0e03c20c3bb02c3820c3b02ee8080ee0c0e0c20bbb02c0a0c3b8203b0c20b80b082eec20b02e082c2820b0ef0832e80e0c0bb082c20b820b082ee0c20b83082ec20b0c3830ee0380ec30e0c3bbb082c20b820b082ec20b820b082e082c20bb082eeee802f00e8082ec203b0c0e03b830380eee03820bc20b0380ee082c0e03bbb0c20b80b082ec0e03b0c3830ee0380ec30e0cbb820b082e082c20bb0382c320b820b082eec20b08e082c3b082e082c3820b0ec20bb823082e0c20bb082c20b820b082ee0c20b830ec20b08e08c3bb082c3830ec38320cb0eee80380ee0c0e03bb082c303a0c23b820b0c380eec30e0c3b0c3830ee082c32823082ef0c82c3820b0ee820b0380ee08c20bb0c3830ec320cb830e0b0c3831eeeeeee⟩

def LowPriceR8B96I61S7P105 : Quote := Quote.make 8 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR8B96I61S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 582 leaves
def LowPriceR8B96I62S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2831 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc200b02ec202cbba802c038080eee080ec0b00b83082ee0380ec20b0380ee082c0e0c3bbbb082c0b02e8302e02c20bb082c30e820c3b0832eec0b0e0832c3b02e8203b0c38302ee0c38302ec20b082e082c20bbb0c3820b082ec30e02c3b820b082e082c20bb082c3820b0eee0c20b80b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b082e082c20bb082c3820b0ee082c20b820b082ec230e0cbbb082c2820b0ec2820b0e082cb0eee802e0280ef082c0e0c3b082c30e0c3b820b0382ee80e0b082c23082e820b082eec23082e0c23b082c20b82308ee0c3830ec30e0c3bb082c3830ec320b830e0b082ee082c20b82308ec20b08e0c3bb082c832c38320b0ee820b0c20b80ee0c23b082c2830ec230e820b086eeeee⟩

def LowPriceR8B96I62S10P105 : Quote := Quote.make 8 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR8B96I62S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 600 leaves
def LowPriceR8B96I62S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 42093 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0bbba8003b00ec0e0c20c3bb02c3820c3b082ee8080ee0c0e0c20bbb02c3082e8203b0c20b80b082eec20b02e0c820bc20bb0832e80e0c0bb082c20b820b080eee0c20b83082ec20b0c3830ee0380ec30e0c3bbb082c20b820b082ec32820cb082e0c832c20bb082eeee80f028082ec20b0c203b830380eee0380ec20b0380ee082c0e03bbb0c20b820b082ec0e0c3b0c3830ee0c3830ec30e0c3bb820b082e082c20bb0c380ec30e0cb820b082eec320b082e082c23b082e082c3820b0ec20bb820b082e08c20bb082c20b820b082ee0c20b8308ec20b082e08c3bb082c38230ec38320cb0eee80380ee0c0e03bb082c20f0380ee820b0c3830eec30e0c3b0c3830ee0c3820bc30e0bb0c82c3820b0ee820b0380ee08c23b0c23830ec20f0e830e0b0c3831eeeeeee⟩

def LowPriceR8B96I62S7P105 : Quote := Quote.make 8 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR8B96I62S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
