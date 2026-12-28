module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 183 leaves
def LowPriceR18B80I41S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 30339 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c0f2a802c082e080ec0b082e082c0e0c0bbbb02c3820b0a0c830ec20bbc20cba8082e03823f0380ec0e082f0c20b8308ee80e03b082c20b823082eec20b0e0c3b082e0c820bc23b082e820f0c382e03823f0c82c282309eeeee⟩

def LowPriceR18B80I41S12P108 : Quote := Quote.make 18 (Fr.frac 41 39) (Fr.frac 21 19) LowPriceR18B80I41S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 225 leaves
def LowPriceR18B80I41S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2129 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a80383f002e8203b02c0e820b00b80b082eeec0b082e02c0b82082f0832ec0b0e082c20bbb0820cbca802e0382f0380ec20b082e082c20bb80e082f08c20b830eee08c3082e0b80e0bf082c20b820b082ec2082f082e820b082e08c3b082c3832ec320b2820f08e08f0c9eeee⟩

def LowPriceR18B80I41S14P108 : Quote := Quote.make 18 (Fr.frac 41 39) (Fr.frac 21 19) LowPriceR18B80I41S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 190 leaves
def LowPriceR18B80I42S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 15267 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f2a802c080ee080ec0b082e082c0e0c20bbbb02c0b820b0a0c3820b0ec20bbc20cba8082e0383f0380ec0e082f02c20b8308ee80e0b082c20b823082eec20b0e08c3b082e0c820bc20bb082e820f0c382e0382f0c82c282309eeeee⟩

def LowPriceR18B80I42S12P108 : Quote := Quote.make 18 (Fr.frac 21 19) (Fr.frac 43 37) LowPriceR18B80I42S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 234 leaves
def LowPriceR18B80I42S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 423 400, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a80383f002e8203b02c02e820b0c20b80b082eeec20b082e02c20b82082f0830eec20b02e082c20bbb0820cbc3a80e082f0380ec20b082e082c20bb82082f0c20b80eee08c3082e0b80a3f082c20b820b082ec32082f082e820b082e08c23b082c3832ec320cb0e820f082e08f08c9eeee⟩

def LowPriceR18B80I42S14P108 : Quote := Quote.make 18 (Fr.frac 21 19) (Fr.frac 43 37) LowPriceR18B80I42S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 196 leaves
def LowPriceR18B80I43S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 30707 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f2a80c080ee080ec0b082e082c30e0c20bbbb02c0b820b0a02c3820b02ec20bbc202cba802e0383f0380ec0e082f082c20b83082ee80e0b082c20b823082eec20b08e08c3b082e0c820bc20bb0c82e820f0c382e0382f0c82c282309eeeee⟩

def LowPriceR18B80I43S12P108 : Quote := Quote.make 18 (Fr.frac 43 37) (Fr.frac 11 9) LowPriceR18B80I43S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 239 leaves
def LowPriceR18B80I43S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 10493 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3b02c2a80383f002e8203b02c02e820b0c20b80b082eeec20b0832e082c20b82082f0830eec20b082e0832c20bbb083202cbc3a80e082f082c20b082e082c20bb8208f0c20b80eee08c08e0b823f082c20b820b082ec30e082f082e820b082e0c23b082c23832ec2320cb0e820f082e08f08c836eeee⟩

def LowPriceR18B80I43S14P108 : Quote := Quote.make 18 (Fr.frac 43 37) (Fr.frac 11 9) LowPriceR18B80I43S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 167 leaves
def LowPriceR18B80I44S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 16103 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea800b00b830c0ba082c30a02c20bbbc20b0e02c3820cb082ec20bba80280ec20b082c20b820b082ee0820bc3082e0c3bb082c2820b0ec282320cb0ee8082e082f0c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR18B80I44S10P108 : Quote := Quote.make 18 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR18B80I44S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 183 leaves
def LowPriceR18B80I44S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 11649 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e00e020bbb02c0b8203b02c0ba00b83082ec20b0a082c20bbbc0b20c832cba8303082e8020b808eec3082e0c20bb082c20b820b08ee0c23820bc230e0cbb082c820b2e80382e0382f08c23830ec32820f086eeeee⟩

def LowPriceR18B80I44S11P108 : Quote := Quote.make 18 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR18B80I44S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 210 leaves
def LowPriceR18B80I44S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 30857 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80c0802ee080ec0b082e082c302e0c20bbbb02c0b820c3b0ca082c0b820b082ec320cbbc202cba802e0383f080ec0e082f082c20b83082ee80e0b082c20b823082eec20b082e082c3b0c82e0c3820bc20bb0c832e8230382e0382f0c82c282309eeeee⟩

def LowPriceR18B80I44S12P108 : Quote := Quote.make 18 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR18B80I44S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 251 leaves
def LowPriceR18B80I44S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 26 25, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00ec32a80383f002e820b02c302e820b0c20b83082eeec203b080b0ee082c20b82082f0c3830eec20b082e0c830ec20bbb080b2082cbc0ba80e082f082c20b082e08c20bb8208f0c20b80eee08c08e0b823f082c20b820b082ec30e082f082e820b082e0c23b082c23832ec20b20cb0e820f082e08f08c836eeee⟩

def LowPriceR18B80I44S14P108 : Quote := Quote.make 18 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR18B80I44S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 159 leaves
def LowPriceR18B80I45S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 153649 10000, Fr.frac 1 256, Fr.frac 246952489 268435456,
    0x3bba800082e80280eee80f00f0383082ee82080ef02c03a0c203bb80e0c203bb080ec302e02c203bb8302e02c0e0c3bb080ec302e02c203bb8302e082c0e0c0bbb0871ec30e1c27b9eeeeeeee⟩

def LowPriceR18B80I45S0P108 : Quote := Quote.make 18 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR18B80I45S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 167 leaves
def LowPriceR18B80I45S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 32803 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea800b00b80c0ba082c30a02c20bbbc20b0a082c0b820cb082ec20bba80280ec20b082c20b820b082ee0820bc3082e0c3bb082c2820b0ec282320cb0ee808e082f0c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR18B80I45S10P108 : Quote := Quote.make 18 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR18B80I45S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 187 leaves
def LowPriceR18B80I45S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 9427 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e00e020bbb02c20b8203b02c0ba00b83082ec20b0a082c20bbbc0b20c820b2cba830082e8020b808eec3082e0c20bb082c20b820b082ee0c23820bc230e0cbb0c82c820b2e80382e0382f08c23830ec32820f086eeeee⟩

def LowPriceR18B80I45S11P108 : Quote := Quote.make 18 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR18B80I45S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 211 leaves
def LowPriceR18B80I45S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 30981 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80c0802ee080ec0b080ee082c302e0c20bbbb02c0b820c3b0ca082c20b820b082ec320cbbc2082cba80e083f082c0e082f082c20b83082ee820b082c20b823082eec20b082e082c23b0c832e0c3820bc20bb08c832e8230382e082f0c82c282309eeeee⟩

def LowPriceR18B80I45S12P108 : Quote := Quote.make 18 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR18B80I45S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 261 leaves
def LowPriceR18B80I45S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2059 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002ec02f2a80383f002e820b02c302e820b020b83082eeec200bb080b02ee082c20b80e082f0c38302eec20b082e0c380b0ec20cbbb0c820b2082cbc0ba80e082f082c3082e0c20bb820f0c2382ee08c08e0b823f082c0a0b820b082ec30e082f0c82e820b082e0c23b082c20b830eec20b20cb08e823082e08f08c2836eeee⟩

def LowPriceR18B80I45S14P108 : Quote := Quote.make 18 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR18B80I45S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 139 leaves
def LowPriceR18B80I45S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 115641 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xea8000c0ba0802ec20b082e03830ec20bbba800b0280ec30e0c3b0c82e80e03b082c2820b0eee802f02c0e082f082c3830ee80e082f082c20cb80e03b0c38309eeeeeee⟩

def LowPriceR18B80I45S7P108 : Quote := Quote.make 18 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR18B80I45S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 174 leaves
def LowPriceR18B80I46S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 40041 2500, Fr.frac 1 256, Fr.frac 30787477 33554432,
    0x203bba800080ee800e80eee8300f00b83080eee82080ef082c30c3a02c0a03bb80e0c203bb080ec302e02c203bb8302e02c0e0c0bbb0830ec302e02c203bb83082e082c0e0c0bbb03871ec302e09c27b9eeeeeeee⟩

def LowPriceR18B80I46S0P108 : Quote := Quote.make 18 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR18B80I46S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 175 leaves
def LowPriceR18B80I46S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 66809 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x302ea800b00b80c0ba082c30a02c20bbbc20cb0a082c0b820c3b082ec20bba8080ec20b082c20b820b082ee0820bc23082e0c3bb082c2820b08ec2820b0e0cb08ee80e082f08c20b8308ec208f0e80e08f0c836eeeee⟩

def LowPriceR18B80I46S10P108 : Quote := Quote.make 18 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR18B80I46S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 196 leaves
def LowPriceR18B80I46S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 5957 1250, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e00e020bbb02c20b8203b082c20ba020b83082ec20b0a082c20bbbc20b202c820b2cba830082e8020b808eec3082e0c20bb082c20b820b082ee0c23820bc230e0cbb0c832c820b2e80382e0382f082c20b830ec232820f086eeeee⟩

def LowPriceR18B80I46S11P108 : Quote := Quote.make 18 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR18B80I46S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 221 leaves
def LowPriceR18B80I46S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 777 250, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80c0802ee080ec0b080ee082c302e0c20bbbb02c20b8202c0bb02c3a082c20b820b082ec0b2082cbbc32082cba80e08f082c0e082f0c20b83082ee820b082c20b823082eec20b082e082c20bb08c832e0c3820bc20bb082c832e8230382e082f0c82c3282309eeeee⟩

def LowPriceR18B80I46S12P108 : Quote := Quote.make 18 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR18B80I46S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 279 leaves
def LowPriceR18B80I46S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 10179 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb0302ec02f2a80383f002e820b02c302e820b020b83082eeec20c0bb080b02ee082c20b80e082f0c380b082eec20cb082e0c3820b082ec320cbbb02c820b2082c3bc20ba80e082f082c3082e0c20bb820f02382ee0c08e0b823f082c30a03b820b082ec20b0e082f0c82e820b082e0c23b082c20b8230eec20b0e08cb082e823082e08f08c2836eeee⟩

def LowPriceR18B80I46S14P108 : Quote := Quote.make 18 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR18B80I46S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 146 leaves
def LowPriceR18B80I46S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 119523 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea8000c0ba0802ec20b082e03830ec20cbbba800b0280ec30e0c3b0c832e80e03b082c2820b08eee802f082c0e082f082c38230ee80e082f082c320cb80e03b0c38309eeeeeee⟩

def LowPriceR18B80I46S7P108 : Quote := Quote.make 18 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR18B80I46S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 188 leaves
def LowPriceR18B80I47S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 168309 10000, Fr.frac 1 256, Fr.frac 122804119 134217728,
    0x3bba800082e800e80eee8300f020b83080eee82080ef082c30c3a02c0a0c3bb802e0c203bb080ec3082e082c0e0c3bb83082e082c0e0c0bbb03830ec3082e082c0e0c3bb83082e080ec0e0c0bbb03871ec3082e09c27b9eeeeeeee⟩

def LowPriceR18B80I47S0P108 : Quote := Quote.make 18 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR18B80I47S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 180 leaves
def LowPriceR18B80I47S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 68033 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3032ea80300b80c0ba02c30a02c20bbbc20c3b0a082c20b8320c3b082ec20bba8080ec20b082c20b820b082ee0820bc23082e0c23bb082c2820b082ec2820b0e0cb08ee80e082f08c20b8308ec208f0e80e08f0c3836eeeee⟩

def LowPriceR18B80I47S10P108 : Quote := Quote.make 18 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR18B80I47S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 199 leaves
def LowPriceR18B80I47S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 48161 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8002e02020bbb02c203b8203b082c20ba020b83082ec20b0a082c20bbbc20b202c820b2c3ba80082e8020b808eec3082e0c20bb082c20b820b082ee0c23820bc20b08e0cbb08c832c820b2e80382e0382f082c20b830ec232820f086eeeee⟩

def LowPriceR18B80I47S11P108 : Quote := Quote.make 18 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR18B80I47S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 232 leaves
def LowPriceR18B80I47S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1947 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80c0802ee082c0b080ee082c302e0c20bbbb082c20b80a02c20bb02c3a082c20b820b082ec20b0a082c3bbc0b2082cba80e08f082c2082f0c20b83082ee820b082c20b823082eec20b082e082c20bb082c38232e08c3820bc20bb082c832e8230382e082f08c382c3282309eeeee⟩

def LowPriceR18B80I47S12P108 : Quote := Quote.make 18 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR18B80I47S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 299 leaves
def LowPriceR18B80I47S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2513 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb0302ec02f2a82083f0302e820b02c302e820b020b83082eeec20c0bb0820b082ee082c203b80e082f0c0b80b082eec20c3b0832e02c0b820b082ec30e082c3bbb02c3820b0a082c20bbc20ba80e082f082c3082e0c20bb8230382ee0c08e0b823f082c30a03b820b082ec20b082e082f0c3832e820b082e0c23b082c20b8230eec20b0e08cb082e823082e08f082c2836eeee⟩

def LowPriceR18B80I47S14P108 : Quote := Quote.make 18 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR18B80I47S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 152 leaves
def LowPriceR18B80I47S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 61819 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea8000c0ba0802ec20b082e03830ec20cbbba800b0280ec3082e0c23b0c832e80e03b082c32820b082eee802f082c0e082f082c3820b0ee80e082f082c320cb80e03b0c38309eeeeeee⟩

def LowPriceR18B80I47S7P108 : Quote := Quote.make 18 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR18B80I47S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 197 leaves
def LowPriceR18B80I48S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 88049 5000, Fr.frac 1 256, Fr.frac 122437087 134217728,
    0x3bba800080ee800e802eee80c0b0c20b830380eee820802ef080ec2082f0c0b80f080eee802e0c203bb0380ec3082e082c0e0c0bbb83082e082c0e0c0bbb038302ec0b082e082c0e0c3bb80b082e080ec30e0c20bbb039c0b082e79eeeeeeee⟩

def LowPriceR18B80I48S0P108 : Quote := Quote.make 18 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR18B80I48S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 181 leaves
def LowPriceR18B80I48S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 69273 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3032ea80300b80c0ba02c30a0c20bbbc20c3b0a082c20b830e0c3b082ec20cbba8080ec20b082c20b820b082ee082c23082e0c23bb082c2820b082ec32820b0e08cb082ee80e082f08c0e8308ec320b0e80e08f0c2836eeeee⟩

def LowPriceR18B80I48S10P108 : Quote := Quote.make 18 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR18B80I48S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 203 leaves
def LowPriceR18B80I48S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 24323 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f032ea800e0200bbb02c20c3b8203b082c20ba020b83082ec20b0ca082c20bbbc20cb2082c820b0ec3ba80082e802808eec3082e0c20bb082c20b820b082ee0c20b80ec20b08e0c3bb082c8232c8320b2e80382e0382f082c2830ec232820f086eeeee⟩

def LowPriceR18B80I48S11P108 : Quote := Quote.make 18 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR18B80I48S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 234 leaves
def LowPriceR18B80I48S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 15599 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec02f02ea80c0802ee082c3080ee082c02e0c20bbbb080ec20cb830a02c20bb082c0ba082c20b820b082ec20b0a082c3bbc0b20832cba80e08f082c20b0c20b83082ee820b082c30e83082eec20b082e082c20bb082c38232e08c2382c320bb082c8232e8230382e08f08c282c3282309eeeee⟩

def LowPriceR18B80I48S12P108 : Quote := Quote.make 18 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR18B80I48S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 309 leaves
def LowPriceR18B80I48S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9913 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00f02ec02f0ea82083f0302e820b02c302e820b0283082eeec20c0bb02820b082ee082c203b80e0c3b0c0b80b082eec20c0bb0830ee082c20b820b082ec20b0e082c3bbb02c0b820b0a0832c20bbc20ba82082f082c3082e020bb8230382ee0c0e0b823f082c23082e820b082ec20b082e0c3b082c3830ee820b082e0c3b082c282308eec20b082e08c3b082e823082e08f082c2836eeee⟩

def LowPriceR18B80I48S14P108 : Quote := Quote.make 18 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR18B80I48S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 163 leaves
def LowPriceR18B80I48S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 128027 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea80003c0ba0802ec20b082e038302ec320cbbba800b02802ec3082e0c20bb0c832e8082e020bb082c32820b082eee802f082c08e03b082c3820b0ee80e082f080ec20f0e80e03b0c38309eeeeeee⟩

def LowPriceR18B80I48S7P108 : Quote := Quote.make 18 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR18B80I48S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 215 leaves
def LowPriceR18B80I49S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 184657 10000, Fr.frac 1 256, Fr.frac 244093589 268435456,
    0x3bba800080ee800e8082eee80c0b0c203b80b03830eee8200bb080ec2082f0c20b80b03830eee802e02c203bb038302ec0b0c0ba082c30e0c20bbb83082e082c0e0c0bbb038302ec0b080ee080ec30e0c0bbb80b080ee080ec30e0c20bbb0c39c0b082e79eeeeeeee⟩

def LowPriceR18B80I49S0P108 : Quote := Quote.make 18 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR18B80I49S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 188 leaves
def LowPriceR18B80I49S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 70529 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xf00b2ea80300b80c0ba02c0a0c20bbbc202c3b0a082c20b830e0c3b0832ec20cbba8080ec20b082c20b820b082ee082c20b082e0c23bb082c32820b082ec32820b08e08c3b082ee80e082f08c0e83082ec320b0e80e0b0c2836eeeee⟩

def LowPriceR18B80I49S10P108 : Quote := Quote.make 18 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR18B80I49S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 209 leaves
def LowPriceR18B80I49S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4911 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f032ea800e0200bbb02c20c0bb8203b082c20ba020b83082ec20b0c3a082c20bbbc20cb2082c3820b0ec0bba80082e80280eec3082e0c20bb082c20b820b082ee0c20b80ec20b082e0c3bb082c820b2c28320b2e80382e0282f082c2830ec232820b086eeeee⟩

def LowPriceR18B80I49S11P108 : Quote := Quote.make 18 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR18B80I49S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 241 leaves
def LowPriceR18B80I49S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1951 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec02f02ea80c0802ee082c3080ee082c02e0c20bbbb0830ec20cb830a082c20bb082c0ba082c20b820b082ec20b0a082c20bbbc20b20832cba80e0f082c20b0c20b83082ee820b082c30e83082eec20b082e082c20bb082c23820b0ee08c2382c320bb082c8232e8230382e08f08c282c3282309eeeee⟩

def LowPriceR18B80I49S12P108 : Quote := Quote.make 18 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR18B80I49S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 318 leaves
def LowPriceR18B80I49S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4881 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00f02ec02f02ea82083f0c302e820b0c02e820b028082eeec20c0bb0c2820b082ee082c20c3b80e03b0c20b83082eec0e02c0bb0c80b02ee082c20b820b082ec20b082e082c20bbbb082c0b820cb0a0c832c20bbc20cba8208f082c082e023b8230382ee020b823f082c3082e820b082ec20b082e0c23b082c23830ee823082e03b082c282308eec320b082e082c3b082e823082e08f082c2836eeee⟩

def LowPriceR18B80I49S14P108 : Quote := Quote.make 18 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR18B80I49S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 172 leaves
def LowPriceR18B80I49S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 66371 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea80003c0ba002ec20b082e0383082ec320cbbba800b028082ec3082e0c20bb0c832e8082e020bb0280ec32820b082eee802f082c082e0c20bb082c23820b0ee80e03b0380ec20f02e80e03b0c38309eeeeeee⟩

def LowPriceR18B80I49S7P108 : Quote := Quote.make 18 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR18B80I49S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 231 leaves
def LowPriceR18B80I50S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 48531 2500, Fr.frac 1 256, Fr.frac 243261921 268435456,
    0x3bba800080ee800e8082eee80c0b0c0e03b80b038302eee8200bb080ec0e082f0c20b820b03830eee802e02c203bb038302ec20b0c20ba080ec303a0c20bbb83082e082c0e0c20bbb0c383082ec20b080ee080ec30e0c20bbb820b080ee080ec30e0c20bbb0c39c20b081ee79eeeeeeee⟩

def LowPriceR18B80I50S0P108 : Quote := Quote.make 18 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR18B80I50S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 196 leaves
def LowPriceR18B80I50S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 71809 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xf00b0eea80300b800ba02c0a0c20bbbc202c0bb0ca082c20b830e02c3b0c832ec320cbba802c20b082c20b820b082ee082c20b082e0c20bbb0c832c32820b082ec32820b082e082c3b082ee80e08f08c0e83082ec320b08e80e0b0c2836eeeee⟩

def LowPriceR18B80I50S10P108 : Quote := Quote.make 18 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR18B80I50S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 214 leaves
def LowPriceR18B80I50S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 24777 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00b2ea800e0200bbb02c20c0bb8203b082c20ba020b83082ec20b0c3a082c20bbbc202cb0a082c3820cb02ec20bba80082e80280eec3082e0c20bb082c20b820b082ee0c20b80ec20b082e0c3bb082c820b2c28320b2e8082e08f082c2830ec20b0e820b086eeeee⟩

def LowPriceR18B80I50S11P108 : Quote := Quote.make 18 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR18B80I50S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 243 leaves
def LowPriceR18B80I50S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6241 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec00ef032ea800802ee02c3080ee082c02e0c20bbbb0830ec202c3b830a082c20bb082c20ba082c20b820b082ec20b0a082c20bbbc20b20c832cba820f082c20b0c20b83082ee820b08c0e83082eec20b082e082c20bb082c20b820b0ee08c2382c320bb082c820b2e830382e08f08c282c3282309eeeee⟩

def LowPriceR18B80I50S12P108 : Quote := Quote.make 18 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR18B80I50S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 332 leaves
def LowPriceR18B80I50S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 24 25, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f02ea8208f0c302e820b0c02e820b028082eeec20c20bb0c2820b082ee082c20c3b80e03b0c20b83082eec30e02c20bb0c3820b082ee082c20b820b082ec20b082e082c20bbbb0832c0b8320cb0a082c3820b0ec20bbc20cba8208f082c082e03b83082ee020b82f082c3082e820b082ec20b082e0c23b082c20b8230ee823082e03b082c282308eec320cb082e082c23b082e823082e08f082c2836eeee⟩

def LowPriceR18B80I50S14P108 : Quote := Quote.make 18 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR18B80I50S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 177 leaves
def LowPriceR18B80I50S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 68907 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea80003c0ba00ec20b082e0383082ec320cbbba800b028082ec3082e082c20bb082c832e8082e020bb0c280ec3280e0b082eee80f082c082e0c20bb082c20b820b0ee80e03b0380ec20f02e80e0b0c38309eeeeeee⟩

def LowPriceR18B80I50S7P108 : Quote := Quote.make 18 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR18B80I50S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 258 leaves
def LowPriceR18B80I51S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 10229 500, Fr.frac 1 256, Fr.frac 242373991 268435456,
    0x3bba800c080ee0c0e0c20bbba80c03b0c0e03b820b0c0b83082eee8200bb080ec0e0c0bb02c203b8203b0c38302eee8082e02c203bb0383082ec30e080ef02c20b8202f0c3830eee80b080ee082c0e0c20bbb0c0b83082ec20b02830ee03830ec302e02c20bbb820b080ee080ec302e02c20bbb1c79c27039e79eeeeeeee⟩

def LowPriceR18B80I51S0P108 : Quote := Quote.make 18 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR18B80I51S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
