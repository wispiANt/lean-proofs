module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 190 leaves
def LowPriceR20B80I42S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 33629 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c0f2a8002e02c082e082c20c0bbbb02c0b820b0a0c3820b02ec20cbbc202cba80e083f082c2082f0c20b83082ee820b082c20b820b082eec20b082e082c23b0c832e08c3820bc20bb0c832e820f0c2382e03823f08c82c2820f09eeeee⟩

def LowPriceR20B80I42S12P108 : Quote := Quote.make 20 (Fr.frac 21 19) (Fr.frac 43 37) LowPriceR20B80I42S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 228 leaves
def LowPriceR20B80I42S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 11409 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a8083f002e80b02820b038082eeec0b082e02c0b82082f0830eec0b02e0832c20bbb08202cbc3a80e082f082c3082e0c20bb82082f0c20b80eee08c3082e0b808e3f082c20b820b082ec30e082f082e820b082e08c20bb082c20b8230eec20b20cb0e8208f082e08f082c836eeee⟩

def LowPriceR20B80I42S14P108 : Quote := Quote.make 20 (Fr.frac 21 19) (Fr.frac 43 37) LowPriceR20B80I42S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 194 leaves
def LowPriceR20B80I43S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 33833 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f2a8002e02c082e082c0e0c0bbbb02c0b820b0a0c3820b082ec20cbbc202cba80e083f082c2082f0c20b83082ee820b082c0a0b823082eec20b082e082c20bb0c832e08c3820bc20bb08c832e8230c2382e0382f08c382c3282309eeeee⟩

def LowPriceR20B80I43S12P108 : Quote := Quote.make 20 (Fr.frac 43 37) (Fr.frac 11 9) LowPriceR20B80I43S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 235 leaves
def LowPriceR20B80I43S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2833 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a803f002e80b02820b038082eeec0b082e02c0b82082f0830eec20b082e0830ec20bbb0832082cbc0ba80e082f082c3082e0c20bb8208f0c20b80eee08c082e0b80a3f082c20b820b082ec30e082f0c82e820b082e08c20bb082c20b82308eec20b208cb08e8208f082e08f082c2836eeee⟩

def LowPriceR20B80I43S14P108 : Quote := Quote.make 20 (Fr.frac 43 37) (Fr.frac 11 9) LowPriceR20B80I43S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 156 leaves
def LowPriceR20B80I44S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 14481 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8000b800ba0c0a0c20bbbc0b0a02c0b820cb082ec20bba802c20b0c20b83082ee0823c3082e0c3bb082c2820b08ec2820b0e0cb08ee80e082f0c20b8308ec208f0e80e08f0c3831eeeeee⟩

def LowPriceR20B80I44S10P108 : Quote := Quote.make 20 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR20B80I44S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 184 leaves
def LowPriceR20B80I44S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 5189 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8020200bbb0c0b820b02c0ba038082ec20b0a082c20bbbc0b20c820b2cba80082e8020b808eec3082e0c20bb082c20b820b082ee0c23820bc20b08e0c3bb0c832c820b2e80382e0382f082c20b830ec232820f086eeeee⟩

def LowPriceR20B80I44S11P108 : Quote := Quote.make 20 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR20B80I44S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 205 leaves
def LowPriceR20B80I44S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 8503 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8002e02c082e082c0e0c0bbbb02c0b820b0ca02c0b820b082ec3202cbbc2082cba80e08f082c2082f0c20b83082ee820b082c0a0b823082eec20b082e082c20bb082c832e08c3820bc320bb082c832e8230c2382e0382f08c382c3282309eeeee⟩

def LowPriceR20B80I44S12P108 : Quote := Quote.make 20 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR20B80I44S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 251 leaves
def LowPriceR20B80I44S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 11243 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c32a803f002e80b00e820b038082eeec20b0830ee02c20b82082f0830eec20b082e0c830ec20cbbb080b2082c3bc0ba82082f082c3082e0c20bb8208f0c20b80eee08c082e0b80a3f082c0a03b820b082ec20b0e082f0c832e820b082e08c20bb082c20b82308eec20b0e08cb082e8208f082e08f082c2836eeee⟩

def LowPriceR20B80I44S14P108 : Quote := Quote.make 20 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR20B80I44S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 149 leaves
def LowPriceR20B80I45S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 35549 2000, Fr.frac 1 256, Fr.frac 122346627 134217728,
    0x3bba80002e80280eee803038302ee82080ef02c03a0c203bb80e028082ef080ec30e0c203bb8302e02c20c3bb080ec30e02c203bb8302e082c0e0c3bb081ec30e1c27b9eeeeeeee⟩

def LowPriceR20B80I45S0P108 : Quote := Quote.make 20 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR20B80I45S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 162 leaves
def LowPriceR20B80I45S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 73753 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8000b800ba0c0a0c20bbbc20b0a02c0b820c3b082ec20bba802c20b0c20b83082ee0823c3082e0c23bb082c2820b082ec2820b0e08cb082ee80e082f0c20b8308ec3208f0e80e08f0c3836eeeee⟩

def LowPriceR20B80I45S10P108 : Quote := Quote.make 20 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR20B80I45S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 186 leaves
def LowPriceR20B80I45S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 52501 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8020200bbb0c0b820b02c0ba038082ec20b0a082c20bbbc0b20c820b2cba80082e8020b80eec3082e0c20bb082c20b820b082ee0c23820bc20b08e0c3bb082c832c8320b2e80382e0382f082c20b830ec232820f086eeeee⟩

def LowPriceR20B80I45S11P108 : Quote := Quote.make 20 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR20B80I45S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 216 leaves
def LowPriceR20B80I45S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 8541 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80082e02c082e082c0e0c20bbbb02c0b820c3b02ca02c20b820b082ec0b2082cbbc32082cba80e0f082c2082f0c20b83082ee820b082c0a0b823082eec20b082e082c20bb082c38232e08c23820bc320bb082c8232e82302382e0382f08c382c3282309eeeee⟩

def LowPriceR20B80I45S12P108 : Quote := Quote.make 20 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR20B80I45S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 265 leaves
def LowPriceR20B80I45S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 11143 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb00ec02f2a80f002e80b00e820b038082eeec20b080b02ee02c20b82082f038302eec20b082e0c380b02ec320c3bbb0c820b2082c3bc20ba82082f082c3082e0c20bb820f02380eee0c08e0b823f082c0a03b820b0382ec20b082e0c82f0c3832e820b082e08c23b082c20b820b08eec20b0e08c3b082e8208f082e08f082c2836eeee⟩

def LowPriceR20B80I45S14P108 : Quote := Quote.make 20 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR20B80I45S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 127 leaves
def LowPriceR20B80I45S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 132431 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc3a00ec0b082e080ec20cbbba803080ec30e0c3b0c832e80e03b082c2820b08eee80f02c0e082f082c3830ee82082f082c20cb80e08f0c38309eeeeeee⟩

def LowPriceR20B80I45S7P108 : Quote := Quote.make 20 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR20B80I45S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 154 leaves
def LowPriceR20B80I46S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 93249 5000, Fr.frac 1 256, Fr.frac 243978607 268435456,
    0x3bba80002e80280eee8030383082ee82080ef02c03a0c203bb80e0c203bb080ec302e02c203bb8302e02c20c3bb080ec302e02c203bb8302e082c0e0c0bbb081ec302e1c27b9eeeeeeee⟩

def LowPriceR20B80I46S0P108 : Quote := Quote.make 20 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR20B80I46S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 166 leaves
def LowPriceR20B80I46S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 75107 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8000b800ba0c0a0c20bbbc20b0a082c0b820c3b082ec20bba802c20b0c20b83082ee0823c3082e0c23bb082c2820b082ec32820b08e08c3b082ee80e082f0c20b8308ec3208f0e80e08f0c3836eeeee⟩

def LowPriceR20B80I46S10P108 : Quote := Quote.make 20 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR20B80I46S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 193 leaves
def LowPriceR20B80I46S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 53093 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8020203bb02c0b820b02c0ba038082ec20b0a082c20bbbc20b202c820b0ec3ba80082e8020b80eec3082e0c20bb082c20b820b082ee0c20b820bc20b082e0c3bb082c8232c8320b2e80382e0382f082c20b830ec232820f086eeeee⟩

def LowPriceR20B80I46S11P108 : Quote := Quote.make 20 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR20B80I46S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 224 leaves
def LowPriceR20B80I46S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 34289 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80080ee02c082e082c0e020bbbb02c0b820c0bb02c3a082c20b820b082ec20b0a082c3bbc0b2082cba820f082c2082f0c20b83082ee820b082c0a0b83082eec20b082e082c20bb082c3820b0ee08c23820bc320bb082c8232e82302382e0382f08c2382c3282309eeeee⟩

def LowPriceR20B80I46S12P108 : Quote := Quote.make 20 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR20B80I46S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 277 leaves
def LowPriceR20B80I46S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1103 1000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec02f2a80f002e80b00e80b038082eeec203b080b02ee02c20b82082f038302eec20b082e0c3820b082ec30e082c3bbb02c820b0a082c20bbc20ba82082f082c082e020bb820f02382ee0c08e0b823f082c0a03b820b0382ec20b082e0c282f082c3830ee820b082e0c23b082c20b820b08eec20b082e083c3b082e820f082e08f082c2836eeee⟩

def LowPriceR20B80I46S14P108 : Quote := Quote.make 20 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR20B80I46S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 143 leaves
def LowPriceR20B80I46S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 136859 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xea8000c0ba00ec0b082e0380ec20cbbba8030280ec302e0c23b0c832e80e03b082c32820b082eee80f02c0e082f082c3820b0ee80e082f082c320cb80e03b0c38309eeeeeee⟩

def LowPriceR20B80I46S7P108 : Quote := Quote.make 20 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR20B80I46S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 168 leaves
def LowPriceR20B80I47S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 194649 10000, Fr.frac 1 256, Fr.frac 243221581 268435456,
    0x3bba80002e80280eee800b00b83080eee82080ef02c202f0c383082ee80e0c203bb080ec3082e02c203bb8302e02c0e0c3bb080ec302e082c203bb83082e082c0e0c0bbb03871ec302e09c27b9eeeeeeee⟩

def LowPriceR20B80I47S0P108 : Quote := Quote.make 20 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR20B80I47S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 168 leaves
def LowPriceR20B80I47S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 76477 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8000b800ba0c0a0c20bbbc20b0a082c20b820c3b082ec20cbba802c20b0c20b83082ee082c3082e0c23bb082c32820b082ec32820b08e08c3b082ee80e082f0c0e83082ec320b08e80e08f0c2836eeeee⟩

def LowPriceR20B80I47S10P108 : Quote := Quote.make 20 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR20B80I47S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 192 leaves
def LowPriceR20B80I47S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 53663 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8020203bb02c20b820b02c20ba038082ec20b0a082c20bbbc20b202c820b0ec3ba80082e80280eec3082e0c20bb082c20b820b082ee0c20b80ec20b082e08c3bb082c820b2c8320b2e8082e0382f082c2830ec20b2820f086eeeee⟩

def LowPriceR20B80I47S11P108 : Quote := Quote.make 20 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR20B80I47S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 227 leaves
def LowPriceR20B80I47S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6877 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80080ee02c082e02c0e020bbbb02c20b820c0bb02c0ba082c20b820b082ec20b0a082c20bbbc0b20832cba820f082c20b0c20b83082ee820b082c30e83082eec20b082e082c20bb082c23820b0ee08c23830ec2320bb082c820b2e82302382e0382f08c282c3282309eeeee⟩

def LowPriceR20B80I47S12P108 : Quote := Quote.make 20 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR20B80I47S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 288 leaves
def LowPriceR20B80I47S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 5453 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3b002ec02f2a80f002e80b00e80b02802eeec203b080b082ee02c20b8203b0c383082eec203b0832e02c0b820b082ec0b0e082c20bbbb02c3820b0a0832c20bbc20ba82082f082c082e020bb8230382ee0c08e0b823f082c3082e820b0382ec20b082e08c23b082c238230ee820b082e0c23b082c32820b08eec320b082e082c3b082e820f082e08f082c2836eeee⟩

def LowPriceR20B80I47S14P108 : Quote := Quote.make 20 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR20B80I47S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 147 leaves
def LowPriceR20B80I47S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 70767 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea8000c0ba00ec0b082e0380ec20cbbba8030280ec3082e0c20bb0c832e80e03b082c32820b082eee80f02c0e03b082c23820b0ee80e082f082c20f02e80e03b0c38309eeeeeee⟩

def LowPriceR20B80I47S7P108 : Quote := Quote.make 20 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR20B80I47S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 175 leaves
def LowPriceR20B80I48S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 101789 5000, Fr.frac 1 256, Fr.frac 242418297 268435456,
    0x3bba800082e00e0fba800b020b83080eee82080ef082c202f0c380f080eee80e0c203bb080ec3082e082c0e0c3bb83082e02c0e0c0bbb03830ec3082e082c0e0c3bb83082e082c0e0c0bbb039c3082e79eeeeeeee⟩

def LowPriceR20B80I48S0P108 : Quote := Quote.make 20 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR20B80I48S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 173 leaves
def LowPriceR20B80I48S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 9733 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8000b80f00b80a00ebec20c3b0a082c20b830e0c3b0832ec20cbba802c20b0c20b83082ee082c3082e0c20bbb0c3832820b082ec20b082e082c3bc320cba80e08f0c0e83082ec320b082e80e08f0c2836eeeee⟩

def LowPriceR20B80I48S10P108 : Quote := Quote.make 20 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR20B80I48S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 196 leaves
def LowPriceR20B80I48S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 13553 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8020203bb02c203b80e038082ef02c20b820b0a082c30ebec20b2082c3820b0ec0bba80082e80280eec082e0c20bb082c20b820b082ee0c20b80ec20b082e08c3bb08820b2c2320bc23a8082e0382f082c28308ec20b0e820f086eeeee⟩

def LowPriceR20B80I48S11P108 : Quote := Quote.make 20 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR20B80I48S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 225 leaves
def LowPriceR20B80I48S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 34453 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80080ee02c082e02c0e00bbbb02c20b80f082e082c20b820b082ef082c0b820b0a082c2bec0b20832cba80f082c20b0c20b83082ee820b08c0e83082eec20b082e082c20bb082c20b820b08ee082c20b830ec230e0bb082c20bca8302382e082f082c282c3282309eeeee⟩

def LowPriceR20B80I48S12P108 : Quote := Quote.make 20 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR20B80I48S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 298 leaves
def LowPriceR20B80I48S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1077 1000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3b002ec02f02ea80f002e80b00e80b0280eeec200bb080b082ee02c20b8203b0c383082eec20c3b0830ee02c20b820b082ec20b082e082c20bbbb02c0b830e0c832f0820bec20cba8208f082c082e03b8230382ee00e0b823f082c3082e820b082ec20b082e08c20bb082c20b82308ee820b082e0c23b082c32820b082eec320cb082e082c23b0ca820f082e08f082c2836eeee⟩

def LowPriceR20B80I48S14P108 : Quote := Quote.make 20 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR20B80I48S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 151 leaves
def LowPriceR20B80I48S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 293 20, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea8000c0ba00ec20b082e03802ec320cbbba8030280ec0e03bc3082e0c20bb0c832e0c23820bc32082fba8302c0e03b082c20b820b0ee80e082f082c20f02e80e03b0c38309eeeeeee⟩

def LowPriceR20B80I48S7P108 : Quote := Quote.make 20 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR20B80I48S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 192 leaves
def LowPriceR20B80I49S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 213317 10000, Fr.frac 1 256, Fr.frac 241564385 268435456,
    0x3bba800082e0c0e03bba800b020b830380eee82080ef082c2082f0c0b80b080eee802e0c203bb0380ec0b0c0ba082c0e0c0bbb83082e082c0e0c0bbb038302ec0b082e082c0e0c0bbb80b082e080ec0e0c0bbb039c0b082e79eeeeeeee⟩

def LowPriceR20B80I49S0P108 : Quote := Quote.make 20 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR20B80I49S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 176 leaves
def LowPriceR20B80I49S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 15853 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x32ea8000b80f00b83080eeec20c0bb0a082c20b830e0c3b0c832ec3202cbba80c0b0c20b83082ee082c3082e0c20bbb0c23820bc320cb820b082e082c23bc320cba8208f0c0e83082ec320b082e80e08f0c2836eeeee⟩

def LowPriceR20B80I49S10P108 : Quote := Quote.make 20 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR20B80I49S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 205 leaves
def LowPriceR20B80I49S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 54737 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f032ea8020203bb02c203b80e038082ef02c20b82082f0c3830eeec20cb0a082c3820cb082ec20bba8002e80280eec082e0c20bb082c20b820b082ee020b80ec20b082e08c23bb0c820bc2382320cbc20ba8082e082f082c28308ec20b0e820f086eeeee⟩

def LowPriceR20B80I49S11P108 : Quote := Quote.make 20 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR20B80I49S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 227 leaves
def LowPriceR20B80I49S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 34489 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8000ba02c082e02c0e00bbbb082c20cb802f082e082c20b820b082ef082c20b82082f082eec20b20c80b2cba80f02c20b020b83082ee820b0c0e83082eec20b082e082c20bb082c20b820b082ee082c20b830ec230e0cbb0c820bc3a8302382e08f082c282c3282309eeeee⟩

def LowPriceR20B80I49S12P108 : Quote := Quote.make 20 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR20B80I49S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 309 leaves
def LowPriceR20B80I49S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 10621 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb0302ec02f02ea80f002e80b00e80b0280eeec200bb020bc20ba02c20b820b0c383082eec20c0bb080b02ee082c20b820b082ec20b082e082c20bbbb082c0b80f0e082c3820b0ef0832ec202cba8208f082c0e03b83082ee00e0b823f082c3082e820b082ec20b082e08c20bb082c20b820b08ee823082e023b082c30e820b082eec20b0e0cb082e082c23b0ca823082e08f082c2836eeee⟩

def LowPriceR20B80I49S14P108 : Quote := Quote.make 20 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR20B80I49S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 157 leaves
def LowPriceR20B80I49S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 151799 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea8000c0ba00ec20b082e03802ec3202cbbba803020b80e03bc3082e0c20bb082c8232e0c20b820bc320cbba8302c0e03b082c20b820b08ee80e082f080ec20f02e80e03b0c38309eeeeeee⟩

def LowPriceR20B80I49S7P108 : Quote := Quote.make 20 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR20B80I49S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 217 leaves
def LowPriceR20B80I50S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 22407 1000, Fr.frac 1 256, Fr.frac 240654911 268435456,
    0x3bba800c080ee0c0e03bba800b0c203b80b03830eee8200bb080ec2082f0c20b820b03830eee802e0c203bb03802ec0b0c0ba082c303a0c20bbb83082e082c0e0c0bbb038302ec20b080ee080ec30e0c20bbb80b080ee080ec30e0c20bbb0c39c20b081ee79eeeeeeee⟩

def LowPriceR20B80I50S0P108 : Quote := Quote.make 20 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR20B80I50S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 185 leaves
def LowPriceR20B80I50S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 16137 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xb0eea8000b8300b83080eeec20c0bb0ca082c20b830e0c0bb0c832ec32082cbba80c0b0c20b83082ee082c3082e0c20bbb083c20b830e0bc320cb820b082e082c23bc2320cba8208f0c0e8082ec30e0b082e80e0b0c2836eeeee⟩

def LowPriceR20B80I50S10P108 : Quote := Quote.make 20 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR20B80I50S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 207 leaves
def LowPriceR20B80I50S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 27619 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00b2ea802020bb02c203b80e038082ef082c20b82082f0c3830eeec202cb0a082c0b8320cb082ec20bba800e80282ec082e020bb082c20b820b082ee020b80ec20b082e08c23bb0c820bc20b820b20cbc20ba8082e08f082c28308ec20b0e820b086eeeee⟩

def LowPriceR20B80I50S11P108 : Quote := Quote.make 20 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR20B80I50S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 227 leaves
def LowPriceR20B80I50S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 34493 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8000ba0c082e0c0e00bbbb080ec20c3b802f082e082c20b820b082ef082c20b830e082f082eec20b202c820b2cba80f0c20b020b808ee830c0e8082eec20b082e082c20bb082c20b820b082ee082c20b830ec20b0e0cbb08c820bc3a8302382e08f082c282c3282309eeeee⟩

def LowPriceR20B80I50S12P108 : Quote := Quote.make 20 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR20B80I50S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 168 leaves
def LowPriceR20B80I50S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 78751 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea8000c0ba00ec20b082e038082ec32082cbbba80300b802e020bbc3082e0c20bb082c820b2e0c20b80e0bc320cbba802c082e020bb082c20b820b082ee80e03b0380ec20f082e80e03b0c38309eeeeeee⟩

def LowPriceR20B80I50S7P108 : Quote := Quote.make 20 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR20B80I50S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 231 leaves
def LowPriceR20B80I51S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 17233 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c00ef032ea8000ba0c082e0c0e03bbb080ec202c0bb802f082e082c20b820b082ef082c20b830e082f0c832eec20b202c820b2c3ba830c20b00b80ee830c0e8082eec20b082e082c20bb082c20b820b082ee082c20b830ec20b08e0cbb083c820bc3a80382e08f082c282c23282309eeeee⟩

def LowPriceR20B80I51S12P108 : Quote := Quote.make 20 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR20B80I51S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 334 leaves
def LowPriceR20B80I51S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 643 625, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00b02ec02f02ea80f002e80b00e83080eeec200bb0820bc20c3ba02c20b820b03830eec0e0c20bb0c0b820b082ee082c20b820b082ec20b082e082c20bbbb0830ec20b82082f082e082c20b820b082ef02c820f0eec0b2082cba820f0c0e0b83082ee020b82f082c30e820b082ec20b082e08c20bb082c20b820b082ee83082e03b082c30e823082eec20b082e08c3b0c82e0c82c20bb083ca823082e08f082c2836eeee⟩

def LowPriceR20B80I51S14P108 : Quote := Quote.make 20 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR20B80I51S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 209 leaves
def LowPriceR20B80I52S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 83607 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x300b02eea8000b8300b83080eeec202c0bb02ca082c20cb8302e02c20bb02c3820b0eec20b2082cbba803020b83082ee082c3082e0c20bbb082c20b830a0c3bc20b0e08c3b820b082e082c20bbc20b208cba820f0c08e8082ec230e0b082e80e0b08c2836eeeee⟩

def LowPriceR20B80I52S10P108 : Quote := Quote.make 20 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR20B80I52S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 227 leaves
def LowPriceR20B80I52S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 56161 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00b2ea80200bb02c200bb80e03802ef082c203b82082f0c380b082eeec202c3b0a0832c20b830e082c3b082ec20bba800e8082ec082e020bb082c30a0c3b820b0c382ee02380ec20b082e08c20bbb08c3820bc20b820b0e08cbc20ba8082e08f082c0e8308ec20b0e820b086eeeee⟩

def LowPriceR20B80I52S11P108 : Quote := Quote.make 20 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR20B80I52S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 237 leaves
def LowPriceR20B80I52S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6881 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c002ef00b2ea8000ba0c082e0c203bbb080ec202c0bb80f082e082c20b820b082ef082c20b830e0832f0c830eeec20cb2082c820b0ec0bba830c30380ee8300e8082eec20b082e082c20bb0c82c20b820b082ee08c20b830ec20b08e0c3bb0823c3820bc3a80382e08f082c280ec23282309eeeee⟩

def LowPriceR20B80I52S12P108 : Quote := Quote.make 20 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR20B80I52S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
