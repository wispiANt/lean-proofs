module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 187 leaves
def LowPriceR21B80I42S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3509 1000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xc32a8002e02c02e02c203bbb02c0b820b0a0c380b02ec20cbbc202cba80e08f082c2082f0c20b83082ee820b082c0a0b820b082eec20b082e082c20bb0c832e08c3820bc20bb08c832e820f0c2382e03823f08c382c32820f09eeeee⟩

def LowPriceR21B80I42S12P108 : Quote := Quote.make 21 (Fr.frac 21 19) (Fr.frac 43 37) LowPriceR21B80I42S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 233 leaves
def LowPriceR21B80I42S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1179 1000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a803f0280b0280b0802eeec0b082e0c0b82082f080eec0b02e0832c20bbb0832082cbc0ba82082f082c3082e0c20bb82082f0c20b808eee08c3082e03b808e0bf082c20b820b082ec30e082f082e820b082e082c20bb082c20b820b08eec20b208cb08e80e08f0c82e08f082c2836eeee⟩

def LowPriceR21B80I42S14P108 : Quote := Quote.make 21 (Fr.frac 21 19) (Fr.frac 43 37) LowPriceR21B80I42S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 195 leaves
def LowPriceR21B80I43S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3531 1000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f2a8002e02c02e02c203bbb02c0b820b0a0c3820b082ec320cbbc2082cba80e0f082c2082f0c20b83082ee820b082c0a0b823082eec20b082e082c20bb082c832e08c23820bc320bb082c832e8230c2382e0382f08c382c32820f09eeeee⟩

def LowPriceR21B80I43S12P108 : Quote := Quote.make 21 (Fr.frac 43 37) (Fr.frac 11 9) LowPriceR21B80I43S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 235 leaves
def LowPriceR21B80I43S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2929 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a80f00e80b0280b0802eeec0b082e0c0b82082f0830eec20b082e0830ec20bbb080b2082cbc0ba82082f082c3082e0c20bb8208f0c20b80eee08c082e0b80a3f082c20b820b082ec30e082f0c832e820b082e08c20bb082c20b820b08eec20b0e08cb082e80e08f0c82e08f082c2836eeee⟩

def LowPriceR21B80I43S14P108 : Quote := Quote.make 21 (Fr.frac 43 37) (Fr.frac 11 9) LowPriceR21B80I43S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 157 leaves
def LowPriceR21B80I44S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 19073 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8000b803a0c0a020bbbc0b0a02c0b820cb082ec20bba802c20b0c20b83082ee083c3082e0c23bb082c2820b082ec2820b0e08cb082ee80e082f0c20b808ec3208f0e80e08f0c3831eeeeee⟩

def LowPriceR21B80I44S10P108 : Quote := Quote.make 21 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR21B80I44S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 184 leaves
def LowPriceR21B80I44S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 13607 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0xf02ea8020203bb00b820b0c0ba03802ec20b0a082c20bbbc0b20c820b2cba80082e8020b80eec3082e0c20bb082c20b820b082ee0c20b820bc20b082e0c3bb082c832c8320b2e80382e0382f082c20b830ec232820f0836eeeee⟩

def LowPriceR21B80I44S11P108 : Quote := Quote.make 21 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR21B80I44S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 206 leaves
def LowPriceR21B80I44S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 35503 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8002e02c082e02c200bbbb02c0b820b0ca02c0b820b082ec32082cbbc2082cba820f082c2082f0c20b83082ee820b082c0a0b823082eec20b082e082c20bb082c820b2e082c23820bc320bb082c8232e82302382e0382f08c2382c3282309eeeee⟩

def LowPriceR21B80I44S12P108 : Quote := Quote.make 21 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR21B80I44S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 245 leaves
def LowPriceR21B80I44S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 11629 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c32a80f00e80b0280b0802eeec0b082e02c0b82082f0830eec20b082e0830ec20cbbb080b2082c3bc0ba82082f082c082e0c20bb820f020b80eee0c082e0b80a3f082c203b820b0382ec20b082e0c82f0c3832e820b082e08c20bb082c20b820b08eec20b0e083c3b082e80e08f0c82e08f082c2836eeee⟩

def LowPriceR21B80I44S14P108 : Quote := Quote.make 21 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR21B80I44S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 141 leaves
def LowPriceR21B80I45S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 94969 5000, Fr.frac 1 256, Fr.frac 243571405 268435456,
    0x3bba80002e80280eee803038302ee8080ef02c03a0c203bb80e028082ef082c0e0c20bb8302e02c203bb080ec30e0c20bb8302e02c0e0c3bb081ec30e1c27b9eeeeeeee⟩

def LowPriceR21B80I45S0P108 : Quote := Quote.make 21 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR21B80I45S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 164 leaves
def LowPriceR21B80I45S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 15543 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8000b803a0c0a020bbbc20b0a02c0b820c3b082ec20bba802c20b0c20b83082ee083c3082e0c23bb082c2820b082ec32820b08e08c3b082ee80e082f0c20b8082ec32082f0e80e08f0c3831eeeeee⟩

def LowPriceR21B80I45S10P108 : Quote := Quote.make 21 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR21B80I45S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 186 leaves
def LowPriceR21B80I45S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 55077 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8020203bb0c0b820b02c0ba03802ec20b0a082c20bbbc0b20c820b2c3ba80082e80380eec082e0c20bb082c20b820b082ee0c20b820bc20b082e0c3bb082c8232c8320b2e8082e0382f082c20b8308ec20f2820f086eeeee⟩

def LowPriceR21B80I45S11P108 : Quote := Quote.make 21 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR21B80I45S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 215 leaves
def LowPriceR21B80I45S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 35667 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8002e02c082e02c200bbbb02c0b8203b02ca02c20b820b082ec0b2082c3bbc32082cba820f082c2082f0c20b83082ee820b082c0a0b823082eec20b082e082c20bb082c3820b0ee082c23820bc320bb082c8232e82302382e0382f082c2382c3282309eeeee⟩

def LowPriceR21B80I45S12P108 : Quote := Quote.make 21 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR21B80I45S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 270 leaves
def LowPriceR21B80I45S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 11531 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb00ec02f2a80f002e80b0280b0802eeec20b08302ee02c20b82082f0830eec20b082e0c380b02ec320c3bbb0c820b0a082c20bbc20ba82082f082c082e020bb820f02380eee0c08e0b823f082c0a03b820b0382ec20b082e0c2832f082c3830ee820b082e08c20bb082c20b820b082eec20b082e083c3b082e8208f0c82e08f082c2836eeee⟩

def LowPriceR21B80I45S14P108 : Quote := Quote.make 21 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR21B80I45S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 127 leaves
def LowPriceR21B80I45S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 70427 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x3a00ec0b082e080ec20cbbba80080ec30e0c3b0c832e80e03b082c32820b082eee80f02c0e082f082c3830ee82082f082c20cb80e08f0c38309eeeeeee⟩

def LowPriceR21B80I45S7P108 : Quote := Quote.make 21 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR21B80I45S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 150 leaves
def LowPriceR21B80I46S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 99671 5000, Fr.frac 1 256, Fr.frac 121413113 134217728,
    0x3bba80002e80280eee8030383082ee8080ef02c0f038302ee80e0c203bb080ec302e02c203bb8302e02c203bb080ec302e02c203bb8302e082c0e0c3bb081ec30e1c27b9eeeeeeee⟩

def LowPriceR21B80I46S0P108 : Quote := Quote.make 21 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR21B80I46S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 162 leaves
def LowPriceR21B80I46S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 39571 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8000b803a0c0a020bbbc20b0a082c0b820c3b082ec20cbba80c0b0c20b83082ee082c3082e0c23bb082c2820b082ec32820b082e08c3b082ee80e082f0c0e8082ec320b08e80e08f0c2836eeeee⟩

def LowPriceR21B80I46S10P108 : Quote := Quote.make 21 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR21B80I46S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 188 leaves
def LowPriceR21B80I46S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 27851 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8020203bb0c0b820b02c0ba03802ec20b0a082c20bbbc20b202c820b0ec3ba80082e80280eec082e0c20bb082c20b820b082ee0c20b80ec20b082e08c3bb082c820b2c8320b2e8082e0382f082c28308ec20b2820f086eeeee⟩

def LowPriceR21B80I46S11P108 : Quote := Quote.make 21 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR21B80I46S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 219 leaves
def LowPriceR21B80I46S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 7161 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8002e02c082e02c200bbbb02c0b8203b02c3a02c20b820b082ec20b0a082c0bbbc0b2082cba80f082c20b0c20b83082ee820b082c308e83082eec20b082e082c20bb082c23820b0ee082c20b830ec2320bb082c820b2e82302382e0382f082c282c3282309eeeee⟩

def LowPriceR21B80I46S12P108 : Quote := Quote.make 21 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR21B80I46S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 278 leaves
def LowPriceR21B80I46S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 11421 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec02f2a80f002e80b0280b080eeec20b080b02ee02c20b820b038302eec20b082e0c3820b082ec30e082c3bbb02c820b0a0832c20bbc20ba82082f082c082e020bb8230382ee0c08e0b823f082c3082e820b0382ec20b082e083c20bb082c38230ee820b082e08c20bb082c32820b082eec320b082e082c23b082e8208f0c82e08f082c2836eeee⟩

def LowPriceR21B80I46S14P108 : Quote := Quote.make 21 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR21B80I46S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 133 leaves
def LowPriceR21B80I46S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 9096 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0xba00ec0b082e080ec20cbbba80080ec3082e0c23b0c832e80e03b082c32820b082eee8302c0e03b082c23820b0ee82082f082c20f0e80e03b0c38309eeeeeee⟩

def LowPriceR21B80I46S7P108 : Quote := Quote.make 21 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR21B80I46S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 158 leaves
def LowPriceR21B80I47S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 10403 500, Fr.frac 1 256, Fr.frac 60509243 67108864,
    0x3bba80002e020bba80300b83080eee82080ef02c202f038302ee80e0c203bb080ec302e02c203bb8302e02c20c3bb080ec302e02c203bb83082e082c0e0c0bbb0871ec302e1c27b9eeeeeeee⟩

def LowPriceR21B80I47S0P108 : Quote := Quote.make 21 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR21B80I47S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 161 leaves
def LowPriceR21B80I47S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 16117 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8000b830383082eec20b0a082c20b820c3b0832ec20cbba80c0b0c20b83082ee082c3082e0c20bbb0c3820bc320cb820b082e082c3bc320cba8208f0c0e8082ec320b082e80e08f0c2836eeeee⟩

def LowPriceR21B80I47S10P108 : Quote := Quote.make 21 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR21B80I47S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 186 leaves
def LowPriceR21B80I47S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3519 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea8020203bb0c0b8203802ef02c20b82082f0830eeec20b202c820b0ec0bba8002e80280eec082e0c20bb082c20b820b082ee020b80ec20b082e08c23bb0820bc382320bc23a8082e0382f082c28308ec20b0e820f086eeeee⟩

def LowPriceR21B80I47S11P108 : Quote := Quote.make 21 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR21B80I47S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 218 leaves
def LowPriceR21B80I47S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 35913 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8003a02c082e02c200bbbb02c20b80f02e082c20b820b082ef02c0b82082f082eec0b20832cba80f082c20b020b83082ee820b08c0e83082eec20b082e082c20bb082c20b820b08ee082c20b830ec230e0cbb0c820bca8302382e0382f082c282c3282309eeeee⟩

def LowPriceR21B80I47S12P108 : Quote := Quote.make 21 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR21B80I47S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 282 leaves
def LowPriceR21B80I47S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 5649 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec02f2a80f002e80b0283080eeec203b00bc0ba02c20b820b038302eec20b0832e0c0b820b082ec0b0e082c20bbbb02c38320c832f082ec20cba8208f082c02e023b8230382ee008e0b823f082c3082e820b0382ec20b082e083c20bb082c20b820b08ee820b082e0c23b082c30e820b082eec320cb082e082c23b0ca8208f0c382e08f082c2836eeee⟩

def LowPriceR21B80I47S14P108 : Quote := Quote.make 21 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR21B80I47S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 141 leaves
def LowPriceR21B80I47S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 150469 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xea8000c0ba00ec0b082e0380ec320cbbba8000b80e03bc3082e0c20bb0c832e0c3820bc320cbba8302c0e03b082c23820b0ee82082f082c20f02e80e03b0c38309eeeeeee⟩

def LowPriceR21B80I47S7P108 : Quote := Quote.make 21 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR21B80I47S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 170 leaves
def LowPriceR21B80I48S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 217489 10000, Fr.frac 1 256, Fr.frac 241199619 268435456,
    0x3bba80002e0203bba800b020b83080eee82080ef02c202f0c383080eee80e0c203bb080ec3082e082c0e0c3bb8302e02c0e0c3bb03830ec3082e082c0e0c3bb83082e082c0e0c0bbb039c3082e79eeeeeeee⟩

def LowPriceR21B80I48S0P108 : Quote := Quote.make 21 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR21B80I48S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 166 leaves
def LowPriceR21B80I48S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 82041 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea8000b8300b83082eec203b0a082c20b80e0c3b0832ec320cbba80c0b0c20b83082ee082c3082e0c20bbb0c3820bc320cb820b082e082c23bc320cba8208f0c0e8082ec320b082e80e08f0c2836eeeee⟩

def LowPriceR21B80I48S10P108 : Quote := Quote.make 21 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR21B80I48S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 192 leaves
def LowPriceR21B80I48S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 28441 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea802020bb0c20b8203802ef02c20b82082f0830eeec20b2082c3820b02ec20bba800e80280eec082e020bb082c20b820b082ee020b80ec20b082e08c23bb0c820bc23820b20cbc20ba8082e082f082c28308ec20b0e820f086eeeee⟩

def LowPriceR21B80I48S11P108 : Quote := Quote.make 21 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR21B80I48S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 216 leaves
def LowPriceR21B80I48S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 3599 1000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8003a0c082e0c203bbb02c20b80f02e082c20b820b082ef082c0b82082f082eec0b20832cba80f02c20b020b8082ee820b0c0e83082eec20b082e082c20bb082c20b820b082ee082c20b830ec20b0e0cbb0c820bca8302382e0382f082c2832c3282309eeeee⟩

def LowPriceR21B80I48S12P108 : Quote := Quote.make 21 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR21B80I48S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 294 leaves
def LowPriceR21B80I48S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 11163 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb002ec02f02ea80f002e80b0283080eeec203b00bc0ba02c20b820b038302eec203b0830ee02c20b820b082ec20b082e082c20bbbb02c0b830e0c820b0ef0832ec20cba8208f082c0e03b830382ee00e0b823f082c3082e820b082ec20b082e083c20bb082c20b820b08ee820b082e0c23b082c30e820b082eec20b0e0cb082e082c23b0ca820f0c382e08f082c2836eeee⟩

def LowPriceR21B80I48S14P108 : Quote := Quote.make 21 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR21B80I48S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 148 leaves
def LowPriceR21B80I48S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 15573 1000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea8000c0ba00ec0b0ca03802ec320cbbba8000b80e03bc3082e0c20bb082c8232e0c20b820bc320cbba802c0e03b082c20b820b0ee80e082f082c20f02e80e03b0c38309eeeeeee⟩

def LowPriceR21B80I48S7P108 : Quote := Quote.make 21 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR21B80I48S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 186 leaves
def LowPriceR21B80I49S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 227811 10000, Fr.frac 1 256, Fr.frac 120154819 134217728,
    0x3bba800082e00e03bba800b020b830380eee82080ef082c2082f0c0b80b080eee80e0c203bb080ec30c3a082c0e0c0bbb83082e082c0e0c0bbb038302ec0b082e082c0e0c0bbb80b082e082c0e0c0bbb039c0b082e79eeeeeeee⟩

def LowPriceR21B80I49S0P108 : Quote := Quote.make 21 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR21B80I49S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 176 leaves
def LowPriceR21B80I49S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 83511 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x32ea8000b8300b83082eec20c0bb0a082c20b80e0c0bb0c832ec32082cbba80c3020b83082ee082c3082e0c20bbb0c20b80e0bc320cb820b082e082c23bc2320cba820f0c0e8082ec30e0b082e80e08f08c2836eeeee⟩

def LowPriceR21B80I49S10P108 : Quote := Quote.make 21 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR21B80I49S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 196 leaves
def LowPriceR21B80I49S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 11487 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f032ea80020bb0c203b820802ef02c20b82082f0c3830eeec20cb0a082c3820cb082ec20bba800e8082ec082e020bb082c20b820b082ee020b80ec20b082e08c23bb0c820bc20b820b20cbc20ba8082e08f082c28308ec20b0e820f086eeeee⟩

def LowPriceR21B80I49S11P108 : Quote := Quote.make 21 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR21B80I49S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 220 leaves
def LowPriceR21B80I49S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 9009 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8003a0c082e0c203bbb02c20cb80f082e082c20b820b082ef082c20b82082f082eec20b20c820b2cba830c20b020b808ee830c0e8082eec20b082e082c20bb082c20b820b082ee082c20b830ec20b08e0cbb08c820bc3a8302382e08f082c2830ec23282309eeeee⟩

def LowPriceR21B80I49S12P108 : Quote := Quote.make 21 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR21B80I49S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 302 leaves
def LowPriceR21B80I49S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1377 1250, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3b002ec02f02ea80f002e80b0283080eeec203b00bc0ba02c20b820b038302eec20c3b080b02ee02c20b820b082ec20b082e082c20bbbb082c0b80f0e082c3820b0ef0832ec202cba820f0c0e03b83082ee00e0b823f082c3082e820b082ec20b082e08c20bb082c20b820b082ee823082e023b082c30e820b082eec20b0e08c3b082e0c82c20bb08ca820f0382e08f082c2836eeee⟩

def LowPriceR21B80I49S14P108 : Quote := Quote.make 21 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR21B80I49S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 154 leaves
def LowPriceR21B80I49S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 161333 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea8000c0ba02c0b0ca03802ec3202cbbba8000b80e03bc3082e0c20bb082c820b2e0c20b80e0bc320cbba802c0e03b082c20b820b082ee80e082f080ec20f082e80e03b0c38309eeeeeee⟩

def LowPriceR21B80I49S7P108 : Quote := Quote.make 21 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR21B80I49S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 207 leaves
def LowPriceR21B80I50S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 239201 10000, Fr.frac 1 256, Fr.frac 119680957 134217728,
    0x3bba800082e0c0e03bba800b0203b830380eee8200bb082c2082f0c20b80b03830eee802e0c203bb0380ec0b0c0ba082c30a0c20bbb83082e082c0e0c0bbb038302ec0b080ee080ec30e0c20bbb80b080ee080ec30e0c20bbb0c39c20b081ee79eeeeeeee⟩

def LowPriceR21B80I50S0P108 : Quote := Quote.make 21 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR21B80I50S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 184 leaves
def LowPriceR21B80I50S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 42501 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x30eea8000b830383082eec20c0bb0ca082c20b80e0c0bb0c832ec0b2082cbba803020b83082ee082c3082e0c20bbb083c20b830e03bc2320cb820b082e082c20bbc20b20cba820f0c0e8082ec230e0b082e80e0b08c2836eeeee⟩

def LowPriceR21B80I50S10P108 : Quote := Quote.make 21 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR21B80I50S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 202 leaves
def LowPriceR21B80I50S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 57963 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00b2ea8000bb0c203b82080ef02c20b82082f0c3830eeec202cb0a082c0b8320cb082ec20bba800e8082ec082e020bb082c30e0cb820b082ee02380ec20b082e08c23bb0c820bc20b820b20cbc20ba8082e08f082c30e8308ec20b0e820b086eeeee⟩

def LowPriceR21B80I50S11P108 : Quote := Quote.make 21 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR21B80I50S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 222 leaves
def LowPriceR21B80I50S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 36049 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8003a0c082e0c203bbb082c20c3b80f082e082c20b820b082ef082c20b830e082f0832eec20b202c820b2c3ba830c0b0380ee8300e8082eec20b082e082c20bb082c20b820b082ee082c20b830ec20b08e0cbb083c820bc3a802382e08f082c2830ec23282309eeeee⟩

def LowPriceR21B80I50S12P108 : Quote := Quote.make 21 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR21B80I50S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 162 leaves
def LowPriceR21B80I50S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 20917 1250, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea8000c0ba02c0b0ca03802ec32082cbbba8000b80e00bbc3082e0c20bb082c820b2e0c20b80e0bc2320cbba802c082e020bb082c20b820b082ee80e03b0380ec20f082e80e03b0c38309eeeeeee⟩

def LowPriceR21B80I50S7P108 : Quote := Quote.make 21 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR21B80I50S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 236 leaves
def LowPriceR21B80I51S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 9007 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c00ef00b2ea8003a0c082e0c203bbb080ec202c0bb80f082e082c20b820b082ef082c20b830e082f0c832eec20cb2082c820b0ec3ba830c30380ee8300e8082eec20b082e082c20bb082c20b820b082ee082c20b830ec20b082e08c3bb0823c38320bc3a80382e08f082c2830ec23282309eeeee⟩

def LowPriceR21B80I51S12P108 : Quote := Quote.make 21 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR21B80I51S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 335 leaves
def LowPriceR21B80I51S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2137 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3b0302ec02f02ea80f002e80b0283082eec200bb020bc20c3ba02c20b820b0380eec20c0bb0c0b820b082ee02c20b820b082ec20b082e082c20bbbb0830ec20b82082f082e082c20b820b082ef02c82082f0eec0b2082cba820f0c20b83082ee020b823f082c30e820b082ec20b082e08c20bb082c20b820b082ee83082e03b082c30e820b082eec20b082e082c23b0c832e0c382c20bb083ca8230382e08f0c82c28236eeee⟩

def LowPriceR21B80I51S14P108 : Quote := Quote.make 21 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR21B80I51S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 198 leaves
def LowPriceR21B80I52S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 44029 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xb02eea8000b8038082eec20c0bb02ca082c20cb80e0c20bb02c3820b0eec20b2082cbba803020b8082ee0c3082e0c20bbb082c20b830a0c3bc20b0e082c3b80e0b082e082c20bbc20b208cba80f008e8082ec230e0cb082e80e0b08c2836eeeee⟩

def LowPriceR21B80I52S10P108 : Quote := Quote.make 21 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR21B80I52S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 223 leaves
def LowPriceR21B80I52S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 29467 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00b2ea8000bb0c200bb82080ef02c20b82082f0c380b082eeec202c0bb0a082c20b830e082c3b082ec20bba8028082ec02e020bb082c30a0c3b820b0c382ee02380ec20b082e082c20bbb082c3820bc20b820b08e08cbc20ba8082e08f082c30e8308ec20b0e820b0c86eeeee⟩

def LowPriceR21B80I52S11P108 : Quote := Quote.make 21 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR21B80I52S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 244 leaves
def LowPriceR21B80I52S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 35971 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c00ef00b2ea8003a0c082e0203bbb080ec202c0bb80f082e082c20b820b082ef082c20b830e0830ef0c3830eeec20cb2082c3820b0ec20bba83030380ee800e8082eec20b082e082c20bb0c382c20b820b082ee08c20b8308ec20b082e08c3bb0820bc38320bc23a80382e08f082c2830ec23282309eeeee⟩

def LowPriceR21B80I52S12P108 : Quote := Quote.make 21 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR21B80I52S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 343 leaves
def LowPriceR21B80I52S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 10501 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb0302ec032f02ea80f002e80b0283082eec200bb020bc20c3ba02c20b820b0380eec0e0c0bb02c0b820b082ee02c20b820b082ec20b082e082c20bbbb080b0ec20cb82082f082e082c20b820b082ef082c382082f082eec0b2082cba8230c20b8082ee020b82f082c0e823082ec20b082e0c23b082c20b820b082ee83082e03b082c308e823082eec20b082e082c20bb082c832e08c382c20bb0823ca8230382e08f0c82c28236eeee⟩

def LowPriceR21B80I52S14P108 : Quote := Quote.make 21 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR21B80I52S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
