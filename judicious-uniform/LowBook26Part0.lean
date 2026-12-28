module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 142 leaves
def LowPriceR25B72I38S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 20671 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2a80202020bbb082080ef0832ec202cba8303080ee830c20b8082eec302e02c20bb0c820b2e08c20b820bc320cbb0820bca8302382e023823f082c20b830ec32820f09eeeee⟩

def LowPriceR25B72I38S12P110 : Quote := Quote.make 25 (Fr.frac 19 17) (Fr.frac 13 11) LowPriceR25B72I38S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 200 leaves
def LowPriceR25B72I38S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 13367 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a80f02808082eec30a08302ec302e082c20bbb08082f02ec0ba820f0c20b830382ee0c082e03b808e0bf02c20b820b082ec2082f0832e820b082e08c20bb082c20b820b082eec20b02e0820bc3b0a808e082f08c2382e0383f0c82c28236eeee⟩

def LowPriceR25B72I38S14P110 : Quote := Quote.make 25 (Fr.frac 19 17) (Fr.frac 13 11) LowPriceR25B72I38S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 157 leaves
def LowPriceR25B72I39S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10411 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ea800a02020bbb00b82080ef080f0eec2082cba8303080ee83020b8082eec3082e082c20bb082c3820b0ee08c20b820bc230e0cbb0820bca8302382e023823f082c20b830ec32820f09eeeee⟩

def LowPriceR25B72I39S12P110 : Quote := Quote.make 25 (Fr.frac 13 11) (Fr.frac 5 4) LowPriceR25B72I39S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 206 leaves
def LowPriceR25B72I39S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1661 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a80f02808082eec0b0a083082ec0b02e082c20bbb082082f02ec20ba820f0c20b83082ee0c082e0b808e3f02c20b820b082ec0e082f0c830ee820b082e08c20bb082c20b820b082eec20b082e0820bc23b0ca80e08f08c2382e0383f0c82c28236eeee⟩

def LowPriceR25B72I39S14P110 : Quote := Quote.make 25 (Fr.frac 13 11) (Fr.frac 5 4) LowPriceR25B72I39S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 105 leaves
def LowPriceR25B72I40S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 240391 10000, Fr.frac 1 256, Fr.frac 239504239 268435456,
    0x3ba8000e03ba80080ee802f0c3080ee820802ef02c0e0c0bb80e0c203bb02c0e0c0bb830e02c203bb082c0e1c7b9eeeeeeee⟩

def LowPriceR25B72I40S0P110 : Quote := Quote.make 25 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR25B72I40S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 126 leaves
def LowPriceR25B72I40S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 9397 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8008080eec0b0a03820b082ec20bba80038082ee0c082e03bb0820bc20b820b082e082c23bc320cba80f028082ec320b082e80e08f08c2831eeeeee⟩

def LowPriceR25B72I40S10P110 : Quote := Quote.make 25 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR25B72I40S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 151 leaves
def LowPriceR25B72I40S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 2627 400, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8003b00b8082f080f082eec0b20820b2c3ba8028082ec203b082c20b820b082ee0382c20b082e0c23bb0820bc3820b20cbc20ba8082e083f082c28308ec20b0e80e08f0c836eeeee⟩

def LowPriceR25B72I40S11P110 : Quote := Quote.make 25 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR25B72I40S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 161 leaves
def LowPriceR25B72I40S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 10477 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2f02ea800a02020bbb00b820802ef0802f02eec2082cba8303082e83028082eec3082e082c20bb082c3820b0ee08c20b830ec20b0e0cbb0c820bca8302382e023823f082c2830ec232820f09eeeee⟩

def LowPriceR25B72I40S12P110 : Quote := Quote.make 25 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR25B72I40S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 202 leaves
def LowPriceR25B72I40S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2639 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a80f02808082eec0b0a083082ec0b02e082c20bbb082082f082ec20ba80f0c20b83082ee008e0b80e3f02c2820b082ec30e0c3b0c3830ee820b082e0c20bb082c30e820b082eec20cb082e082c20bb0ca80e08f08c2382e0383f0c82c28236eeee⟩

def LowPriceR25B72I40S14P110 : Quote := Quote.make 25 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR25B72I40S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 94 leaves
def LowPriceR25B72I40S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 87683 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xa00a082c20bbba80080bc203b0832e03820bc20bba8020b08c23830ee82082f02c30e8208f0c383086eeeeeee⟩

def LowPriceR25B72I40S7P110 : Quote := Quote.make 25 (Fr.frac 5 4) (Fr.frac 41 31) LowPriceR25B72I40S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 113 leaves
def LowPriceR25B72I41S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 50327 2000, Fr.frac 1 256, Fr.frac 119282221 134217728,
    0x3ba8000e03ba800380ee802f0c0f0830ee820802ef02c0e0c20bb80e0c203bb082c0e0c20bb830e02c203bb081ec0e1c27b9eeeeeeee⟩

def LowPriceR25B72I41S0P110 : Quote := Quote.make 25 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR25B72I41S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 130 leaves
def LowPriceR25B72I41S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 95907 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8008080eec0b0a0c0b820b082ec20cbba80038082ee0082e03bb0820bc20b820b082e082c23bc320cba80f00e8082ec30e0b082e80e08f08c2831eeeeee⟩

def LowPriceR25B72I41S10P110 : Quote := Quote.make 25 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR25B72I41S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 157 leaves
def LowPriceR25B72I41S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 66543 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8003b00b8082f0380f082eec0b20c820b0ec0bba8028082ec203b082c20b820b082ee0382c20b082e08c23bb0820bc3820b20cbc20ba8082e082f082c0e8308ec20b0e80e08f0c836eeeee⟩

def LowPriceR25B72I41S11P110 : Quote := Quote.make 25 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR25B72I41S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 168 leaves
def LowPriceR25B72I41S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 42133 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2f02ea800a02020bbb0c0b820802ef082082f02eec0b20832cba8303082e8028082eec3082e082c20bb082c20b820b082ee08c20b830ec20b08e0cbb0c820bca802382e0382f082c2830ec232820f09eeeee⟩

def LowPriceR25B72I41S12P110 : Quote := Quote.make 25 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR25B72I41S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 210 leaves
def LowPriceR25B72I41S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 13087 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c02f2a80f02808082eec0b0a0383082ec0b082e082c20c3bbb0c82082f082ec20ba80f020b83082ee008e0b823f02c2820b082ec30e0c3b0c3820b0ee823082e0c20bb082c30e820b082eec320cb082e0c82c20bb0ca80e08f08c2382e08f08c82c28236eeee⟩

def LowPriceR25B72I41S14P110 : Quote := Quote.make 25 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR25B72I41S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 101 leaves
def LowPriceR25B72I41S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 22723 1250, Fr.frac 11165237 268435456, Fr.nat 0,
    0xa00a082c20bbba80080bc0e03b0c832e03820bc320bba8020b082c23830ee82082f082c0f02e8208f0c383086eeeeeee⟩

def LowPriceR25B72I41S7P110 : Quote := Quote.make 25 (Fr.frac 41 31) (Fr.frac 7 5) LowPriceR25B72I41S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 124 leaves
def LowPriceR25B72I42S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 263751 10000, Fr.frac 1 256, Fr.frac 237563915 268435456,
    0x3ba8000e03ba8003802ee802f0c0f038302ee80e00bb082c0e0c203bb80e0c203bb080ec30e02c203bb8302e02c20c3bb081ec30e1c27b9eeeeeeee⟩

def LowPriceR25B72I42S0P110 : Quote := Quote.make 25 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR25B72I42S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 136 leaves
def LowPriceR25B72I42S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 97859 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8008080eec0b0a0c0b820b082ec202cbba80038082ee0082e03bb03820bc20cb820b082e082c20bbc20b20cba80f00e8082ec30e0b082e80e08f08c2831eeeeee⟩

def LowPriceR25B72I42S10P110 : Quote := Quote.make 25 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR25B72I42S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 164 leaves
def LowPriceR25B72I42S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 539 80, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8003b00b8082f03802f082eec20b202c820b02ec20bba8028082ec20b082c20b820b082ee0382c20b082e08c20bbb0820bc20b820b208cbc20ba8082e08f082c0e83082ec20b0e80e0f0c836eeeee⟩

def LowPriceR25B72I42S11P110 : Quote := Quote.make 25 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR25B72I42S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 177 leaves
def LowPriceR25B72I42S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 42317 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2f02ea800a02020bbb0c0b82038082ef0c382082f082eec0b20832cba830082e8028082eec3082e082c20bb082c20b820b082ee0c20b830ec20b08e08c3bb083c820bc3a802382e0382f082c28308ec232820f09eeeee⟩

def LowPriceR25B72I42S12P110 : Quote := Quote.make 25 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR25B72I42S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 227 leaves
def LowPriceR25B72I42S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 6481 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c02f0ea80f028028082eec0b00ba0383082ec0b082e080ec20c3bbb02c3820832f082ec202cba83020b83082ee00e0b823f0c2820b082ec30e0c3b082c20b820b082ee83082e0c20bb082c30e820b082eec0b0e08c3b082e0c82c20bb083ca8208f08c2382e08f08c82c28236eeee⟩

def LowPriceR25B72I42S14P110 : Quote := Quote.make 25 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR25B72I42S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 106 leaves
def LowPriceR25B72I42S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 94271 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3a030a082c20cbbba80080bc0e03b0c832e03820bc320bba8020b082c20b8230ee82082f082c0f02e8203b0c383086eeeeeee⟩

def LowPriceR25B72I42S7P110 : Quote := Quote.make 25 (Fr.frac 7 5) (Fr.frac 43 29) LowPriceR25B72I42S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 137 leaves
def LowPriceR25B72I43S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 276913 10000, Fr.frac 1 256, Fr.frac 59124147 67108864,
    0xbba8000e00bba803038082ee802f02c0f038302ee80e020bb082c303a02c203bb802e02c203bb080ec302e02c203bb8302e02c20c3bb081ec302e1c27b9eeeeeeee⟩

def LowPriceR25B72I43S0P110 : Quote := Quote.make 25 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR25B72I43S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 143 leaves
def LowPriceR25B72I43S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 99819 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8008080eec20b0a02c0b820b082ec32082cbba80038082ee0082e03bb03820bc320cb820b082e082c20bbc20b208cba8300e8082ec230e0b082e80e08f08c28309eeeeee⟩

def LowPriceR25B72I43S10P110 : Quote := Quote.make 25 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR25B72I43S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 168 leaves
def LowPriceR25B72I43S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6817 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2ea8003b00b8082f00b802f082eec20b0a02c3820b082ec20bba8028082ec20b082c20b820b082ee082c20b082e08c20bbb0820bc20b820b0e08cbc20ba8082e08f082c0e83082ec20b0e80e0f0c836eeeee⟩

def LowPriceR25B72I43S11P110 : Quote := Quote.make 25 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR25B72I43S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 181 leaves
def LowPriceR25B72I43S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 21231 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2f02ea800a02020bbb02c0b82038082ef02c0b82082f082eec0b2080b2cba830082e8028082eec3082e0c20bb082c20b820b082ee0c20b8308ec20b082e08c3bb083c8320bc3a80382e0382f082c28308ec232820f09eeeee⟩

def LowPriceR25B72I43S12P110 : Quote := Quote.make 25 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR25B72I43S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 235 leaves
def LowPriceR25B72I43S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 12823 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c02f02ea80f028028082eec0b00ba0383082ec20b082e080ec0e02c0bbbb02c0b820c80b0ef0832ec202cba83020b8082ee020b823f0c283082ec30e0c3b082c20b820b082ee83082e023b082c308e820b082eec20b0e082c3b082e0c382c20bb083ca8208f0c2382e08f08c282c28236eeee⟩

def LowPriceR25B72I43S14P110 : Quote := Quote.make 25 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR25B72I43S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 113 leaves
def LowPriceR25B72I43S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 195727 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xba030a082c20cbbba80080bc0e03b0c832e03820bc320cbba80203b082c20b820b08ee82082f082c20f082e8203b0c383086eeeeeee⟩

def LowPriceR25B72I43S7P110 : Quote := Quote.make 25 (Fr.frac 43 29) (Fr.frac 11 7) LowPriceR25B72I43S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 146 leaves
def LowPriceR25B72I44S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 145671 5000, Fr.frac 1 256, Fr.frac 235355551 268435456,
    0xbba8000e020bba80300b83080eee802f02c0f0383082ee80e020bb080ec30c3a02c0a03bb802e02c203bb080ec3082e082c203bb83082e082c0e0c3bb039c3082e79eeeeeeee⟩

def LowPriceR25B72I44S0P110 : Quote := Quote.make 25 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR25B72I44S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 146 leaves
def LowPriceR25B72I44S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 10179 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8008080eec20b0a02c20b820b0832ec32082cbba80038082ee0082e023bb03820bc320cb820b082e082c20bbc20b208cba8300e8082ec230e0b082e80e08f08c28309eeeeee⟩

def LowPriceR25B72I44S10P110 : Quote := Quote.make 25 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR25B72I44S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 172 leaves
def LowPriceR25B72I44S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 34463 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x302ea800b00b8082f00b802f082eec20b0a082c0b820b082ec20bba8028082ec20b082c20b820b082ee082c20b082e08c20bbb0c820bc20b820b08e082cbc20ba808e08f082c0e83082ec320b0e80e0f0c86eeeee⟩

def LowPriceR25B72I44S11P110 : Quote := Quote.make 25 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR25B72I44S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 186 leaves
def LowPriceR25B72I44S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 21281 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2f02ea800a0200bbb02c20b80e038082ef02c0b82082f082eec20b20c820b2c3ba80082e8028082eec3082e0c20bb082c20b820b082ee0c20b808ec20b082e08c3bb0820bc38320bc3a80382e08f082c28308ec20b2820f09eeeee⟩

def LowPriceR25B72I44S12P110 : Quote := Quote.make 25 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR25B72I44S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 257 leaves
def LowPriceR25B72I44S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 12667 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec02f02ea80f028028082eec0b0c0ba0383082ec20b082e080ec30e02c20bbbb02c0b830e02c3820b082ef080f2ec2082cba83020b8082ee020b823f0c283082ec30e0c3b082c20b820b082ee83082e023b082c308e820b082eec20b082e082c20bb0c832e08c382c20bb0823ca820f0c2382e08f08c282c328236eeee⟩

def LowPriceR25B72I44S14P110 : Quote := Quote.make 25 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR25B72I44S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 120 leaves
def LowPriceR25B72I44S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 50843 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xba030a082c20cbbba800820bc0e03b082c820b2e03820bc320cbba80203b082c20b820b082ee82082f082c20f082e80e03b0c383086eeeeeee⟩

def LowPriceR25B72I44S7P110 : Quote := Quote.make 25 (Fr.frac 11 7) (Fr.frac 5 3) LowPriceR25B72I44S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 209 leaves
def LowPriceR25B72I45S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 307317 10000, Fr.frac 1 512, Fr.frac 15668629 16777216,
    0xbba8000e0203bba80300e830380eee802f02c203b0c0b80b080eee80e020bb080ec2082f0c380f080eee8302e02c203bb0380ec3082e082c0e0c0bbb83082e082c0e0c0bbb038302ec0b082e082c0e0c3bb80b082e082c0e0c0bbb039c0b082e79eeeeeeeee⟩

def LowPriceR25B72I45S0P110 : Quote := Quote.make 25 (Fr.frac 5 3) (Fr.frac 23 13) LowPriceR25B72I45S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 153 leaves
def LowPriceR25B72I45S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 12973 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0xeea8008080eec203b0a02c20b820b0832ec0b2082cbba80028082ee0082e023bb03830ec30e0c3b820b0ca082c20bbc20b2082cba8300e8082ec2308e0cb082e80e08f08c28309eeeeee⟩

def LowPriceR25B72I45S10P110 : Quote := Quote.make 25 (Fr.frac 5 3) (Fr.frac 23 13) LowPriceR25B72I45S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 172 leaves
def LowPriceR25B72I45S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 34821 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea800b00b802f00b80b082eec20b0a082c0b820cb082ec20bba802802ec20b082c0e820b082ee082c20b082e08c20bbb0c3830ec20b820b0a082c3bc20ba80e08f082c0e83082ec320b08e80e0f0c86eeeee⟩

def LowPriceR25B72I45S11P110 : Quote := Quote.make 25 (Fr.frac 5 3) (Fr.frac 23 13) LowPriceR25B72I45S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 186 leaves
def LowPriceR25B72I45S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 8523 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2f02ea800a0200bbb02c20b80e028082ef02c20b820b082eec20b202c820b0ec0bba80082e802808eec3082e0c20bb082c32820b082ee0c20b80ec20b082e08c23bb082c382320bc20ba80382e08f082c28308ec20b282309eeeee⟩

def LowPriceR25B72I45S12P110 : Quote := Quote.make 25 (Fr.frac 5 3) (Fr.frac 23 13) LowPriceR25B72I45S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 129 leaves
def LowPriceR25B72I45S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 105791 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2a80000ba030a082c202cbbba800820bc0e00bb082c820b2e020b80ec20b20cbba800e03b082c32820b082ee82082f080ec20b082e80e0b0c283086eeeeeee⟩

def LowPriceR25B72I45S7P110 : Quote := Quote.make 25 (Fr.frac 5 3) (Fr.frac 23 13) LowPriceR25B72I45S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 192 leaves
def LowPriceR25B72I46S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 42621 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb032ea800a0200bbb02c20b80e028082ef02c20b820b0832eec32082c820b02ef082ea80082e802808eec3082e0c20bb082c30e820b082ee0c20b80ec20b082e08c23bb082c23820b20cbc20ba8082e08f082c28308ec20b0e82309eeeee⟩

def LowPriceR25B72I46S12P110 : Quote := Quote.make 25 (Fr.frac 23 13) (Fr.frac 47 25) LowPriceR25B72I46S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 272 leaves
def LowPriceR25B72I46S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2461 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec0b02ea80f028028082eec0b03c0ba0383082ec20b080ee080ec3082e082c20bbbb082c20b80b02e082c2820b082ef02c3820b082eec2082f2a83020b808ee020b823f028082ec0e03b082c20b820b082ee808e03b082c308e820b082eec20b082e082c20bb082c2820b0ee08c2382c320bb0820bca82302382e08f08c282c328236eeee⟩

def LowPriceR25B72I46S14P110 : Quote := Quote.make 25 (Fr.frac 23 13) (Fr.frac 47 25) LowPriceR25B72I46S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 251 leaves
def LowPriceR25B72I47S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 17339 500, Fr.frac 1 512, Fr.frac 249233327 268435456,
    0xeea80002e00e03bba8030082e8303802eee80b02c203b0c20b820b03830eee80e020bb0280ec0e0c3b0c20b820b03830eee83082e02c0e03bb038302ec30e080ef0c0b820b03830eee80b082e082c0e0c20bbb0c383082ec20b0c0ba080ec303a0c20bbb820b080ee080ec30e0c20bbb1c79c2709e79eeeeeeeee⟩

def LowPriceR25B72I47S0P110 : Quote := Quote.make 25 (Fr.frac 47 25) (Fr.nat 2) LowPriceR25B72I47S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 167 leaves
def LowPriceR25B72I47S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 26959 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2eea8008080eec02e02c20b8203b0380b0eef02c82082f2ea8002802ee0082e023bb03830ec20b082e082c23b820b08c3a082c20bbc20b2082cba800e8082ec20b082e0c3b082e80e0b082c28309eeeeee⟩

def LowPriceR25B72I47S10P110 : Quote := Quote.make 25 (Fr.frac 47 25) (Fr.nat 2) LowPriceR25B72I47S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 184 leaves
def LowPriceR25B72I47S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 14191 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb00b2ea800b00b802f00b80b080eeec02f02e082c20b820c3b082ef080f2ea8080ec20b082c0e820b082ee082c20b082e08c20bbb02c38230ec320b820b0a082c23bc320cba80e0f08c08e8082ec2320b082e80e0b0c286eeeee⟩

def LowPriceR25B72I47S11P110 : Quote := Quote.make 25 (Fr.frac 47 25) (Fr.nat 2) LowPriceR25B72I47S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 200 leaves
def LowPriceR25B72I47S12P110Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 42579 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xb00b2ea800a0200bbb02c203b80e028082ef082c20b8203b0830eeec0f2082c0b820b082ef082ea80082e80280eec082e0c20bb082c30e820b082ee020b80ec20b082e08c23bb082c20b820b208cbc20ba8082e08f082c28308ec20b0e82309eeeee⟩

def LowPriceR25B72I47S12P110 : Quote := Quote.make 25 (Fr.frac 47 25) (Fr.nat 2) LowPriceR25B72I47S12P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 278 leaves
def LowPriceR25B72I47S14P110Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 12101 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec0b02ea80f028028082eec0b03c0ba0383082ec20b080ee080ec3082e082c20bbbb082c20b80b082e082c2820b082ef082c0b820b082eec20832f0ea83020b808ee023823f028082ec0e03b082c20b823082ee80e0b082c308e823082eec20b082e082c20bb082c2820b08ee08c2382c230e0bb0c820bc3a82302382e08f08c282c2328236eeee⟩

def LowPriceR25B72I47S14P110 : Quote := Quote.make 25 (Fr.frac 47 25) (Fr.nat 2) LowPriceR25B72I47S14P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 142 leaves
def LowPriceR25B72I47S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 14386 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea800300b82082f0c82082f2eea800203bc02e020bb082c820b2e020b83082ec20b2082cbba800e00bb0382c32820b082ee8203b0280ec20b082e80e0b0c283086eeeeeee⟩

def LowPriceR25B72I47S7P110 : Quote := Quote.make 25 (Fr.frac 47 25) (Fr.nat 2) LowPriceR25B72I47S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 274 leaves
def LowPriceR25B72I48S0P110Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 73899 2000, Fr.frac 1 512, Fr.frac 124204611 134217728,
    0xeea0002e00e00bbba00bc303080ee80b020b83082eee0380e020bbc203b0c203b820b0c38302eee0c20b83082e082c0e0c0bbbc0e0c0bb02c203b8203b0c3830eee03c20c3b80b080ee082c30e0c20bbbc30e0c20bb02c20b8203b0c3830eee080bc0e0c3b820b080ee080ec302e02c20bbbc30e02c20bb02c20b8203b0c3830eee7bbbbbbba⟩

def LowPriceR25B72I48S0P110 : Quote := Quote.make 25 (Fr.nat 2) (Fr.frac 49 23) LowPriceR25B72I48S0P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 143 leaves
def LowPriceR25B72I48S7P110Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 240783 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea0000b82082f0c82082f2eea008203bc02e020bb082c820b2e020b83082ec20b2082cbba0203bc02e020bb0380ec232820b082ee0c20b80e0bc20b082e083c20dbbbbbba⟩

def LowPriceR25B72I48S7P110 : Quote := Quote.make 25 (Fr.nat 2) (Fr.frac 49 23) LowPriceR25B72I48S7P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
