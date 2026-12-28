module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 150 leaves
def LowPriceR23B72I38S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 9679 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2a8002e00e020bbb0820b0a080ec20bbc202cba80f02c0f080ee820b0c20b83082eec302e082c20bb0c832e0c3820bc320bb082c8232e82302382e03823f082c23832c32820f09eeeee⟩

def LowPriceR23B72I38S12P110 : Quote := Quote.make 23 (Fr.frac 19 17) (Fr.frac 13 11) LowPriceR23B72I38S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 205 leaves
def LowPriceR23B72I38S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 6363 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a80f0283028082eec0b02e0802f082ec0b02e082c20bbb082082cbc0ba82082f02c0e03b820f0380eee0c082e0b808e3f082c20b820b082ec2082f082e820b082e08c20bb082c20b820b082eec20b0e083c3b082e80e08f0c382e083f082c2836eeee⟩

def LowPriceR23B72I38S14P110 : Quote := Quote.make 23 (Fr.frac 19 17) (Fr.frac 13 11) LowPriceR23B72I38S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 146 leaves
def LowPriceR23B72I39S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 60107 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8000bb00b82082f0802f082eec0b2080b2cba800e8082ec0e03b082c20b820b082ee03820bc20b08e0c3bb083c8320bc3a8082e03823f082c20b8308ec20f2820f0836eeeee⟩

def LowPriceR23B72I39S11P110 : Quote := Quote.make 23 (Fr.frac 13 11) (Fr.frac 5 4) LowPriceR23B72I39S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 153 leaves
def LowPriceR23B72I39S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 9747 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x32a800a00e020bbb00b820830ef080f0eec2082cba80f0c0f080ee820b0c20b83082eec0b082e082c20bb02c8232e0c23820bc320bb0823ca8302382e03823f082c23832c32820f09eeeee⟩

def LowPriceR23B72I39S12P110 : Quote := Quote.make 23 (Fr.frac 13 11) (Fr.frac 5 4) LowPriceR23B72I39S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 203 leaves
def LowPriceR23B72I39S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 6321 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a80f0283028082eec0b0a03802f082ec0b02e082c20bbb082082f02ec0ba8208f02c203b8230382ee0c082e0b80e3f082c20b820b082ec30e082f0832e820b082e08c20bb082c20b820b082eec20b0e0823c3b0a80e08f0c382e08f082c2836eeee⟩

def LowPriceR23B72I39S14P110 : Quote := Quote.make 23 (Fr.frac 13 11) (Fr.frac 5 4) LowPriceR23B72I39S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 111 leaves
def LowPriceR23B72I40S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 215157 10000, Fr.frac 1 256, Fr.frac 241686867 268435456,
    0x3ba8000e03ba803080ee802f0c0a0c20bb80e0802ef02c0e0c0bb80e0c203bb082c0e0c0bb830e02c203bb081ec0e1c7b9eeeeeeee⟩

def LowPriceR23B72I40S0P110 : Quote := Quote.make 23 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR23B72I40S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 128 leaves
def LowPriceR23B72I40S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8647 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80080802eec0b0a0c3820b082ec20bba803020b8082ee0c082e03bb0820bc20b820b08e08c3bc320ba80f020b808ec32082f08e80e08f0c3831eeeeee⟩

def LowPriceR23B72I40S10P110 : Quote := Quote.make 23 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR23B72I40S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 152 leaves
def LowPriceR23B72I40S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 7617 1250, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8000bb00b82082f03802f082eec0b20820b2c3ba800e8082ec0e03b082c20b820b082ee03820bc20b082e0c3bb0820bc38320bc3a8082e0382f082c20b8308ec20f2820f0836eeeee⟩

def LowPriceR23B72I40S11P110 : Quote := Quote.make 23 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR23B72I40S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 161 leaves
def LowPriceR23B72I40S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1569 400, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2f02ea800a00e020bbb0c0b8208302ef0802f0eec2082cba80f0c0f080ee830c20b8082eec0b082e082c20bb082c3820b0ee0c23820bc320bb0820bca8302382e0382f082c23832c32820f09eeeee⟩

def LowPriceR23B72I40S12P110 : Quote := Quote.make 23 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR23B72I40S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 206 leaves
def LowPriceR23B72I40S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 784 625, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a80f0283028082eec0b0a03802f082ec0b082e082c20bbb082082f02ec20ba820f0c203b830382ee0c08e0b823f082c20b820b082ec30e082f0c3830ee820b082e0c20bb082c20b820b082eec20b082e0823c23b0ca80e08f0c382e08f082c2836eeee⟩

def LowPriceR23B72I40S14P110 : Quote := Quote.make 23 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR23B72I40S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 97 leaves
def LowPriceR23B72I40S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 31711 2000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xa0c30a082c20bbba8003820bc0e03b082e03820bc20bba8020f0c3830ee82082f082c20b8208f0c383086eeeeeee⟩

def LowPriceR23B72I40S7P110 : Quote := Quote.make 23 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR23B72I40S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 120 leaves
def LowPriceR23B72I41S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 226861 10000, Fr.frac 1 256, Fr.frac 7525353 8388608,
    0x3ba8000e03ba80303802ee802f0c0f03830ee80e0802ef02c0e0c20bb80e02c203bb080ec0e0c20bb8302e02c203bb081ec0e1c27b9eeeeeeee⟩

def LowPriceR23B72I41S0P110 : Quote := Quote.make 23 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR23B72I41S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 128 leaves
def LowPriceR23B72I41S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 44129 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80080802eec0b0a02c0b820b082ec20bba80020b8082ee0c082e03bb0820bc20b820b082e08c3bc320cba80f02808ec320b082e80e08f0c2831eeeeee⟩

def LowPriceR23B72I41S10P110 : Quote := Quote.make 23 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR23B72I41S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 152 leaves
def LowPriceR23B72I41S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 30867 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8000bb00b82082f038202f082eec0b20c820b0ec3ba8028082ec0e03b082c20b820b082ee0382c20b082e0c3bb0820bc382320bc23a8082e082f082c28308ec20b0e820f0836eeeee⟩

def LowPriceR23B72I41S11P110 : Quote := Quote.make 23 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR23B72I41S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 170 leaves
def LowPriceR23B72I41S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 19713 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2f02ea800a00e020bbb02c0b820383082ef0c82082f02eec0b2082cba830c3080ee8300e8082eec20b082e082c20bb082c3820b0ee08c23830ec230e0bb0c820bca8302382e0382f082c2832c32820f09eeeee⟩

def LowPriceR23B72I41S12P110 : Quote := Quote.make 23 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR23B72I41S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 210 leaves
def LowPriceR23B72I41S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1243 1000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c02f2a80f0283028082eec0b03a00b80b082ec20b082e080ec20c3bbb0c82082f082ec20ba820f0c20b83082ee008e0b823f082c0e820b082ec30e0c3b0c3830ee820b082e0c20bb082c32820b082eec20b082e082c23b0ca8208f0c382e08f082c28236eeee⟩

def LowPriceR23B72I41S14P110 : Quote := Quote.make 23 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR23B72I41S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 103 leaves
def LowPriceR23B72I41S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 164367 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3a0c30a082c20bbba8003820bc0e03b0c832e03820bc20bba80c20b08c3830ee82082f082c0f0e8208f0c383086eeeeeee⟩

def LowPriceR23B72I41S7P110 : Quote := Quote.make 23 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR23B72I41S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 132 leaves
def LowPriceR23B72I42S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 9509 400, Fr.frac 1 256, Fr.frac 239878853 268435456,
    0xbba8000e03ba80303802ee802f02c0f038302ee80e0c20bb082c302e0c203bb80e02c203bb080ec30e02c203bb8302e02c20c3bb081ec30e1c27b9eeeeeeee⟩

def LowPriceR23B72I42S0P110 : Quote := Quote.make 23 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR23B72I42S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 134 leaves
def LowPriceR23B72I42S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 90053 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80080802eec20b0a02c0b820b082ec20cbba80020b8082ee0c082e03bb03820bc20b820b082e082c3bc320cba80f00e8082ec320b082e80e08f0c2831eeeeee⟩

def LowPriceR23B72I42S10P110 : Quote := Quote.make 23 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR23B72I42S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 160 leaves
def LowPriceR23B72I42S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 25 4, Fr.frac 54039747 268435456, Fr.nat 0,
    0x302ea8000bb00b82082f00b82082f082eec20b202c820b0ec0bba8028082ec0e03b082c20b820b082ee0382c20b082e0c23bb0820bc382320cbc20ba8082e082f082c28308ec20b0e820f086eeeee⟩

def LowPriceR23B72I42S11P110 : Quote := Quote.make 23 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR23B72I42S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 178 leaves
def LowPriceR23B72I42S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 19793 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2f02ea800a00e020bbb02c0b80e0383082ef0c382082f082eec0b20832cba8303080ee83028082eec20b082e082c20bb082c20b820b08ee08c20b830ec230e0cbb0c820bca8302382e0382f082c2830ec23282309eeeee⟩

def LowPriceR23B72I42S12P110 : Quote := Quote.make 23 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR23B72I42S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 222 leaves
def LowPriceR23B72I42S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 6151 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c02f2a80f0283028082eec0b0c0ba00b80b082ec20b082e0830ec20c3bbb02c3820832f082ec20cba820f0c20b83082ee00e0b823f082c0e820b082ec30e0c3b082c38230ee823082e0c23b082c30e820b082eec320cb082e082c20bb0ca8208f0c382e08f0c82c28236eeee⟩

def LowPriceR23B72I42S14P110 : Quote := Quote.make 23 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR23B72I42S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 108 leaves
def LowPriceR23B72I42S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 85269 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3a0c30a082c20bbba8003820bc0e03b0c832e03820bc320bba80c203b082c238230ee82082f082c0f02e8203b0c38309eeeeeee⟩

def LowPriceR23B72I42S7P110 : Quote := Quote.make 23 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR23B72I42S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 145 leaves
def LowPriceR23B72I43S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 249527 10000, Fr.frac 1 256, Fr.frac 119441909 134217728,
    0xbba8000e00bba8030383082ee8082f02c0f038302ee80e0c20bb080ec30c3a02c203bb8302e02c203bb080ec302e02c203bb8302e082c0e0c3bb081ec302e1c27b9eeeeeeee⟩

def LowPriceR23B72I43S0P110 : Quote := Quote.make 23 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR23B72I43S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 141 leaves
def LowPriceR23B72I43S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 45929 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80080802eec20b0a02c20b820b082ec20cbba80020b8082ee0c082e023bb03820bc320b820b082e082c23bc2320cba80f00e8082ec30e0b082e80e08f08c2831eeeeee⟩

def LowPriceR23B72I43S10P110 : Quote := Quote.make 23 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR23B72I43S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 166 leaves
def LowPriceR23B72I43S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3952 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8000bb00b82082f0c0b82082f082eec20b202c820b02ec20bba8028082ec203b082c20b820b082ee0382c20b082e0c23bb0820bc20b820b20cbc20ba8082e08f082c28308ec20b0e820f086eeeee⟩

def LowPriceR23B72I43S11P110 : Quote := Quote.make 23 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR23B72I43S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 182 leaves
def LowPriceR23B72I43S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 39707 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xc02f02ea800a00e020bbb02c0b80e00b83082ef02c0b82082f082eec0b20832cba8303082e83028082eec20b082e082c20bb082c20b820b082ee0c20b830ec20b0e0cbb08c820bc3a80382e0382f082c2830ec23282309eeeee⟩

def LowPriceR23B72I43S12P110 : Quote := Quote.make 23 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR23B72I43S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 241 leaves
def LowPriceR23B72I43S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 12157 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec02f02ea80f0283028082eec0b03c0ba00b80b082ec20b082e0830ec30e02c0bbbb02c0b8320c830ef0832ec202cba820f0c20b83082ee020b823f082c0e820b082ec3082e0c3b082c20b82308ee83082e023b082c30e820b082eec230e0cb082e082c20bb08ca820f0c382e08f0c82c28236eeee⟩

def LowPriceR23B72I43S14P110 : Quote := Quote.make 23 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR23B72I43S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 113 leaves
def LowPriceR23B72I43S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 177081 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xba0c30a082c20cbbba8003820bc0e03b0c832e03820bc320bba80c203b082c20b820b0ee82082f082c20f02e8203b0c38309eeeeeee⟩

def LowPriceR23B72I43S7P110 : Quote := Quote.make 23 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR23B72I43S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 159 leaves
def LowPriceR23B72I44S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 65631 2500, Fr.frac 1 256, Fr.frac 118909841 134217728,
    0xbba8000e020bba80300b83080eee8082f02c202f0c383080eee80e0c203bb080ec30c3a082c0a0c3bb8302e02c203bb080ec3082e082c0e0c3bb83082e082c0e0c0bbb039c3082e79eeeeeeee⟩

def LowPriceR23B72I44S0P110 : Quote := Quote.make 23 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR23B72I44S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 146 leaves
def LowPriceR23B72I44S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 93689 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80080802eec20b0a02c20b820b082ec32082cbba80020b8082ee0c082e023bb03820bc320cb820b082e082c20bbc20b20cba80f00e8082ec30e0b082e80e08f08c2836eeeee⟩

def LowPriceR23B72I44S10P110 : Quote := Quote.make 23 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR23B72I44S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 175 leaves
def LowPriceR23B72I44S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6393 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8000bb00b82082f0c0b82082f082eec20b0a082c3820b082ec20bba8028082ec203b082c20b820b082ee0382c20b082e08c23bb0c820bc20b820b0e08cbc20ba8082e08f082c28308ec20b0e820f0c86eeeee⟩

def LowPriceR23B72I44S11P110 : Quote := Quote.make 23 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR23B72I44S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 186 leaves
def LowPriceR23B72I44S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 39787 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea800a00e020bbb02c20b80e00b83082ef02c0b82082f082eec20b20c820b2cba8303082e8028082eec20b082e082c20bb082c20b820b082ee0c20b80ec20b08e0cbb083c820bc3a80382e08f082c2830ec23282309eeeee⟩

def LowPriceR23B72I44S12P110 : Quote := Quote.make 23 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR23B72I44S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 249 leaves
def LowPriceR23B72I44S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 11997 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec02f02ea80f0283028082eec0b03c0ba00b80b082ec20b082e03830ec302e082c20bbbb02c0b830e0c3820b0ef0832ec2082cba830c20b8082ee020b823f02c283082ec3082e0c3b082c20b820b082ee83082e023b082c30e820b082eec20b0e08c3b082e0c82c20bb083ca820f0382e08f0c82c28236eeee⟩

def LowPriceR23B72I44S14P110 : Quote := Quote.make 23 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR23B72I44S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 123 leaves
def LowPriceR23B72I44S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 184073 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xa80000ba0c30a080ec20cbbba8003820bc0e03b0c832e03820bc320cbba80c0e03b082c20b820b082ee82082f082c20f082e80e03b0c38309eeeeeee⟩

def LowPriceR23B72I44S7P110 : Quote := Quote.make 23 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR23B72I44S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 172 leaves
def LowPriceR23B72I45S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 138493 5000, Fr.frac 1 256, Fr.frac 236678999 268435456,
    0xbba8000e0203bba803020b830380eee8082f02c203b0c0b80b080eee80e0c203bb080ec2082f0c380f080eee83082e02c0e03bb03830ec0b082e082c0e0c0bbb83082e082c0e0c0bbb039c0b082e79eeeeeeee⟩

def LowPriceR23B72I45S0P110 : Quote := Quote.make 23 (Fr.frac 5 3) (Fr.frac 23 13) LowPriceR23B72I45S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 151 leaves
def LowPriceR23B72I45S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 95541 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80080802eec203b0a02c20b8203b0832ec0b2082cbba80020b8082ee0082e023bb0c3820bc320cb820b082e082c20bbc20b208cba8300e8082ec230e0b082e80e08f08c2836eeeee⟩

def LowPriceR23B72I45S10P110 : Quote := Quote.make 23 (Fr.frac 5 3) (Fr.frac 23 13) LowPriceR23B72I45S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 181 leaves
def LowPriceR23B72I45S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 64593 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f032ea8003b00b82082f0c0b82082f080eeec20cb0a082c0b820cb082ec20bba8028082ec203b082c20b820b082ee0382c20b082e08c20bbb0c820bc20b820b0e08cbc20ba8082e08f082c0e8308ec20b0e820f0c86eeeee⟩

def LowPriceR23B72I45S11P110 : Quote := Quote.make 23 (Fr.frac 5 3) (Fr.frac 23 13) LowPriceR23B72I45S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 193 leaves
def LowPriceR23B72I45S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2489 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea800a00e020bbb02c20b802e020b83082ef02c20b82082f082eec20b202c820b2c3ba830082e8028082eec0b082e082c20bb082c20b820b082ee0c20b80ec20b082e0c3bb0823c8320bc3a80382e08f082c2830ec23282309eeeee⟩

def LowPriceR23B72I45S12P110 : Quote := Quote.make 23 (Fr.frac 5 3) (Fr.frac 23 13) LowPriceR23B72I45S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 135 leaves
def LowPriceR23B72I45S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 95803 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea80000ba0c0b0a080ec20cbbba80038203bc0e020bb082c820b2e023820bc320cbba80c0e03b082c20b820b082ee82082f080ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR23B72I45S7P110 : Quote := Quote.make 23 (Fr.frac 5 3) (Fr.frac 23 13) LowPriceR23B72I45S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 202 leaves
def LowPriceR23B72I46S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 7963 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f032ea800a00e020bbb02c203b802e020b83082ef082c20b82082f0832eec20b2082c820b0ec20bba830082e802808eec3082e0c20bb082c20b820b082ee0c20b80ec20b082e08c3bb0820bc38320bc23a80382e08f082c28308ec23282309eeeee⟩

def LowPriceR23B72I46S12P110 : Quote := Quote.make 23 (Fr.frac 23 13) (Fr.frac 47 25) LowPriceR23B72I46S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 282 leaves
def LowPriceR23B72I46S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2907 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec02f02ea80f0283028082eec20b00bc0ba00b80b082ec20b08302ee03830ec0b082e082c20bbbb082c20b802f02e082c20b820b082ef02c82082f0eec0b2082cba83020b8082ee020b823f0c283082ec308e0c3b082c20b820b082ee808e03b082c30e823082eec20b082e082c20bb082c832e0c382c20bb0823ca8230382e08f08c282c328236eeee⟩

def LowPriceR23B72I46S14P110 : Quote := Quote.make 23 (Fr.frac 23 13) (Fr.frac 47 25) LowPriceR23B72I46S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 273 leaves
def LowPriceR23B72I47S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 155763 5000, Fr.frac 1 512, Fr.frac 250697901 268435456,
    0xbba80002e00e03bba800b03082e80b0383082eee803b082c203b0c203b820b03830eee80e0c203bb02802ec0e0c0bb0c20b8203b03830eee83082e082c0e0c0bbb0383082ec30e080ef0c20b8203b03830eee80b080ee082c30e0c20bbb0c383082ec20b0c0ba080ec302e02c20bbb820b080ee080ec30e0c20bbb1c79c2709e79eeeeeeeee⟩

def LowPriceR23B72I47S0P110 : Quote := Quote.make 23 (Fr.frac 47 25) (Fr.nat 2) LowPriceR23B72I47S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 168 leaves
def LowPriceR23B72I47S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 49663 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x302eea80080802eec200bb02ca082c20b8203b0c830eec20b2082cbba80028082ee0082e020bbb0c38308ec20b0e082c3b820b0ca082c20bbc20b2082cba8300e8082ec2308e0cb082e80e0b08c2836eeeee⟩

def LowPriceR23B72I47S10P110 : Quote := Quote.make 23 (Fr.frac 47 25) (Fr.nat 2) LowPriceR23B72I47S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 190 leaves
def LowPriceR23B72I47S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 32903 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00b2ea8003b020b82082f0c20b820b080eeec202c3b0a082c20b8320c3b082ec20cbba802802ec20b082c30e820b082ee082c20b082e08c20bbb0c3830ec20b820b0a082c3bc320ba808e08f08c0e8082ec320b08e820b0c286eeeee⟩

def LowPriceR23B72I47S11P110 : Quote := Quote.make 23 (Fr.frac 47 25) (Fr.nat 2) LowPriceR23B72I47S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 209 leaves
def LowPriceR23B72I47S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 39759 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f00b2ea800a00e020bbb02c20c0bb802e0283082ef082c20b820c3b0830eeec20cb0a082c3820b02ec20bba830082e802808eec3082e0c20bb082c30e820b082ee0c20b80ec20b082e08c23bb082c382320bc20ba8082e08f082c2808ec20b0e82309eeeee⟩

def LowPriceR23B72I47S12P110 : Quote := Quote.make 23 (Fr.frac 47 25) (Fr.nat 2) LowPriceR23B72I47S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 283 leaves
def LowPriceR23B72I47S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 571 500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec02f02ea80f0283028082eec20b00bc20ba00b83082ec20b08302ee03830ec20b082e082c20bbbb080ec20b820b082e082c2820b082ef082c3820b082eec20b2082cba83020b808ee023823f028082ec30e03b082c20b823082ee808e0b082c30e823082eec20b082e082c20bb082c28232e08c382c320bb0820bca8230382e08f08c282c328236eeee⟩

def LowPriceR23B72I47S14P110 : Quote := Quote.make 23 (Fr.frac 47 25) (Fr.nat 2) LowPriceR23B72I47S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 148 leaves
def LowPriceR23B72I47S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 208731 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea80000ba00b0ca080ec32082cbbba8008203bc02e020bb082c820b2e0c20b83082ec20b208cbba80c02e020bb082c32820b082ee8203b0280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR23B72I47S7P110 : Quote := Quote.make 23 (Fr.frac 47 25) (Fr.nat 2) LowPriceR23B72I47S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 291 leaves
def LowPriceR23B72I48S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 332237 10000, Fr.frac 1 512, Fr.frac 249932605 268435456,
    0xbba0002e00e00bbba003bc0b03080ee80b020b83082eee03802e0c203bbc203b02c0e03b8203b0c38302eee0c203b83082e082c0e0c0bbbc30e0c0bb02c203b8203b0c38302eee083c20c3b820b080ee080ec30e0c20bbbc30e0c20bb02c20b820c3b0c3830eee080bc0e0c3b820b0380ee080ec302e02c20bbbc30e02c20bb02c20b820c3b0c3830eee7bbbbbbba⟩

def LowPriceR23B72I48S0P110 : Quote := Quote.make 23 (Fr.nat 2) (Fr.frac 49 23) LowPriceR23B72I48S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 149 leaves
def LowPriceR23B72I48S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 218531 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea0000ba00b0ca080ec32082cbbba008203bc02e020bb082c820b2e0c20b83082ec20b2082cbba08203bc082e020bb0380ec32820b082ee0c20b80e0bc20b082e083c20dbbbbbba⟩

def LowPriceR23B72I48S7P110 : Quote := Quote.make 23 (Fr.nat 2) (Fr.frac 49 23) LowPriceR23B72I48S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
