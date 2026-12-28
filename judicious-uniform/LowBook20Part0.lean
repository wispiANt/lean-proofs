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
def LowPriceR19B80I42S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 32111 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f2a80c02e080ec3082e082c0e0c0bbbb02c0b820b0a0c3820b0ec20bbc202cba802e0383f080ec0e082f0c20b83082ee80e0b082c20b823082eec20b082e082c3b082e0c3820bc20bb0c82e820f0c2382e0382f0c82c282309eeeee⟩

def LowPriceR19B80I42S12P108 : Quote := Quote.make 19 (Fr.frac 21 19) (Fr.frac 43 37) LowPriceR19B80I42S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 230 leaves
def LowPriceR19B80I42S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2751 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a80383f002e820b0c0e820b00b83082eeec0b082e02c0b82082f0830eec20b02e0832c20bbb08202cbc3a80e082f082c0b082e082c20bb82082f0c20b80eee08c3082e0b80a3f082c20b820b082ec32082f082e820b082e08c23b082c238232ec2320cb0e820f082e08f08c836eeee⟩

def LowPriceR19B80I42S14P108 : Quote := Quote.make 19 (Fr.frac 21 19) (Fr.frac 43 37) LowPriceR19B80I42S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 194 leaves
def LowPriceR19B80I43S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 32301 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f2a80082e082c3082e082c0e0c20bbbb02c0b820b0a02c3820b082ec20cbbc202cba80e083f082c0e082f0c20b83082ee820b082c20b823082eec20b082e082c23b0c832e0c3820bc20bb0c832e820f0c2382e0382f0c82c282309eeeee⟩

def LowPriceR19B80I43S12P108 : Quote := Quote.make 19 (Fr.frac 43 37) (Fr.frac 11 9) LowPriceR19B80I43S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 236 leaves
def LowPriceR19B80I43S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 437 400, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb02c2a8083f002e820b0c0e820b00b83082eeec20b082e02c20b82082f0830eec20b082e0830ec20bbb0832082cbc0ba80e082f082c3082e08c20bb8208f0c20b80eee08c082e0b80a3f082c20b820b082ec30e082f082e820b082e08c23b082c20b8230eec20b20cb0e820f082e08f08c836eeee⟩

def LowPriceR19B80I43S14P108 : Quote := Quote.make 19 (Fr.frac 43 37) (Fr.frac 11 9) LowPriceR19B80I43S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 159 leaves
def LowPriceR19B80I44S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 17111 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80300b800ba02c0a0c20bbbc20b0a02c3820cb082ec20bba8080ec20b02c20b820b082ee0820bc3082e0c3bb082c2820b0ec2820b0e0cb0ee80e082f0c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR19B80I44S10P108 : Quote := Quote.make 19 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR19B80I44S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 184 leaves
def LowPriceR19B80I44S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 616 125, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea800e0200bbb02c0b820b02c0ba00b83082ec20b0a082c20bbbc0b20c80b2cba830082e8020b808eec3082e0c20bb082c20b820b082ee0c23820bc230e0cbb0c82c820b2e80382e0382f082c20b830ec232820f086eeeee⟩

def LowPriceR19B80I44S11P108 : Quote := Quote.make 19 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR19B80I44S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 204 leaves
def LowPriceR19B80I44S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6493 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80080ee082c3082e082c0e0c20bbbb02c0b820c3b0ca02c0b820b082ec320cbbc2082cba80e083f082c2082f0c20b83082ee820b082c20b823082eec20b082e082c20bb0c832e0c3820bc20bb08c832e8230c2382e0382f08c82c282309eeeee⟩

def LowPriceR19B80I44S12P108 : Quote := Quote.make 19 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR19B80I44S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 245 leaves
def LowPriceR19B80I44S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 5417 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xb00ec32a8083f002e820b0c0e820b00b83082eeec20b0830ee02c20b82082f03830eec20b082e0c830ec20bbb080b2082cbc0ba80e082f082c3082e0c20bb8208f0c20b80eee08c08e0b823f082c20b820b082ec30e082f0c82e820b082e08c23b082c20b8230eec20b208cb08e820f082e08f082c2836eeee⟩

def LowPriceR19B80I44S14P108 : Quote := Quote.make 19 (Fr.frac 11 9) (Fr.frac 9 7) LowPriceR19B80I44S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 154 leaves
def LowPriceR19B80I45S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 165631 10000, Fr.frac 1 256, Fr.frac 122910137 134217728,
    0x3bba800082e80280eee8303038302ee82080ef02c03a0c203bb80e028082ef080ec302e02c203bb8302e02c20c3bb080ec30e02c203bb8302e082c0e0c0bbb081ec30e1c27b9eeeeeeee⟩

def LowPriceR19B80I45S0P108 : Quote := Quote.make 19 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR19B80I45S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 164 leaves
def LowPriceR19B80I45S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 17429 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80300b800ba02c0a0c20bbbc20b0a082c0b820cb082ec20bba8080ec20b02c20b820b082ee0820bc3082e0c3bb082c2820b08ec2820b0e0cb08ee80e082f0c20b8308ec208f0e80e08f0c836eeeee⟩

def LowPriceR19B80I45S10P108 : Quote := Quote.make 19 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR19B80I45S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 187 leaves
def LowPriceR19B80I45S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3116 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea800e0200bbb02c0b820b02c0ba00b83082ec20b0a082c20bbbc0b20c820b2cba80082e8020b808eec3082e0c20bb082c20b820b082ee0c23820bc20b08e0cbb0c832c820b2e80382e0382f082c20b830ec232820f086eeeee⟩

def LowPriceR19B80I45S11P108 : Quote := Quote.make 19 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR19B80I45S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 213 leaves
def LowPriceR19B80I45S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 32603 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80080ee082c3082e082c0e0c20bbbb02c0b820c3b0ca082c20b820b082ec32082cbbc32082cba80e08f082c2082f0c20b83082ee820b082c20b823082eec20b082e082c20bb082c832e08c3820bc20bb082c832e82302382e0382f08c382c3282309eeeee⟩

def LowPriceR19B80I45S12P108 : Quote := Quote.make 19 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR19B80I45S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 265 leaves
def LowPriceR19B80I45S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2683 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3b002ec02f2a8083f002e820b0c0e820b00b83082eeec203b080b02ee082c20b82082f0c38302eec20b082e0c380b0ec20cbbb0c820b2082c3bc0ba80e082f082c3082e0c20bb820f0c2380eee0c08e0b823f082c0a03b820b082ec20b0e082f0c832e820b082e08c23b082c20b8230eec20b0e08cb082e820f082e08f082c2836eeee⟩

def LowPriceR19B80I45S14P108 : Quote := Quote.make 19 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR19B80I45S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 136 leaves
def LowPriceR19B80I45S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 124041 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2a8000c0ba00ec0b082e0380ec20cbbba8030280ec30e0c3b0c832e80e03b082c2820b08eee802f02c0e082f082c3830ee80e082f082c20cb80e08f0c38309eeeeeee⟩

def LowPriceR19B80I45S7P108 : Quote := Quote.make 19 (Fr.frac 9 7) (Fr.frac 23 17) LowPriceR19B80I45S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 165 leaves
def LowPriceR19B80I46S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 86317 5000, Fr.frac 1 256, Fr.frac 122568231 134217728,
    0x3bba800082e800e80eee8300f0383080eee82080ef02c30c3a02c203bb80e0c203bb080ec302e02c203bb8302e02c0e0c3bb080ec302e02c203bb83082e082c0e0c0bbb0871ec302e1c27b9eeeeeeee⟩

def LowPriceR19B80I46S0P108 : Quote := Quote.make 19 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR19B80I46S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 169 leaves
def LowPriceR19B80I46S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 70997 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80300b800ba02c0a0c20bbbc20b0a082c0b820c3b082ec20bba8080ec20b02c20b820b082ee0820bc3082e0c23bb082c2820b082ec2820b0e08cb08ee80e082f0c20b8308ec208f0e80e08f0c3836eeeee⟩

def LowPriceR19B80I46S10P108 : Quote := Quote.make 19 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR19B80I46S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 195 leaves
def LowPriceR19B80I46S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 50413 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea800e0200bbb02c20b820b02c20ba00b83082ec20b0a082c20bbbc20b202c820b2c3ba80082e8020b808eec3082e0c20bb082c20b820b082ee0c23820bc20b08e0c3bb082c832c820b2e80382e0382f082c20b830ec232820f086eeeee⟩

def LowPriceR19B80I46S11P108 : Quote := Quote.make 19 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR19B80I46S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 224 leaves
def LowPriceR19B80I46S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 16357 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea80080ee02c3082e082c0e0c20bbbb02c0b820c0bb02c3a082c20b820b082ec20b2082c3bbc0b2082cba80e08f082c2082f0c20b83082ee820b082c20b823082eec20b082e082c20bb082c38232e08c23820bc320bb082c8232e82302382e0382f08c382c3282309eeeee⟩

def LowPriceR19B80I46S12P108 : Quote := Quote.make 19 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR19B80I46S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 277 leaves
def LowPriceR19B80I46S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 10617 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002ec02f2a8083f002e820b0c0e820b00b8082eeec200bb080b02ee082c20b82082f0c383082eec20b082e0c3820b082ec320c3bbb02c820b0a082c0bbc20ba82082f082c3082e0c20bb820f02382ee0c08e0b823f082c0a03b820b082ec20b082e082f0c3832e820b082e0c23b082c20b82308eec20b0e08c3b082e820f082e08f082c2836eeee⟩

def LowPriceR19B80I46S14P108 : Quote := Quote.make 19 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR19B80I46S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 144 leaves
def LowPriceR19B80I46S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 64087 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea8000c0ba00ec20b082e03830ec20cbbba8030280ec302e0c3b0c832e80e03b082c2820b08eee802f02c0e082f082c3820b0ee80e082f082c320cb80e03b0c38309eeeeeee⟩

def LowPriceR19B80I46S7P108 : Quote := Quote.make 19 (Fr.frac 23 17) (Fr.frac 47 33) LowPriceR19B80I46S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 177 leaves
def LowPriceR19B80I47S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 90707 5000, Fr.frac 1 256, Fr.frac 122205997 134217728,
    0x3bba800082e80280eee800b00b83080eee82080ef082c202f0c383080eee80e0c203bb080ec3082e082c0e03bb8302e02c0e0c3bb03830ec3082e082c20c3bb83082e082c0e0c0bbb03871ec302e09c27b9eeeeeeee⟩

def LowPriceR19B80I47S0P108 : Quote := Quote.make 19 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR19B80I47S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 172 leaves
def LowPriceR19B80I47S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 72293 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2ea80300b800ba02c0a0c20bbbc20c3b0a082c20b8320c3b082ec20cbba802c20b02c20b820b082ee082c3082e0c23bb082c2820b082ec32820b08e08cb082ee80e082f0c0e8308ec320b0e80e08f0c2836eeeee⟩

def LowPriceR19B80I47S10P108 : Quote := Quote.make 19 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR19B80I47S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 195 leaves
def LowPriceR19B80I47S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1019 200, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea800e0200bbb02c203b820b02c20ba00b83082ec20b0a082c20bbbc20b202c820b0ec3ba80082e80280eec3082e0c20bb082c20b820b082ee0c20b80ec20b082e0c3bb082c8232c8320b2e80382e0382f082c2830ec232820f086eeeee⟩

def LowPriceR19B80I47S11P108 : Quote := Quote.make 19 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR19B80I47S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 226 leaves
def LowPriceR19B80I47S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 82 25, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea800802ee02c3082e082c02e0c20bbbb02c20b80a02c20bb02c3a082c20b820b082ec20b0a082c3bbc0b2082cba80e0f082c20b0c20b83082ee820b082c30e83082eec20b082e082c20bb082c3820b0ee08c2382c320bb082c8232e82302382e082f08c282c3282309eeeee⟩

def LowPriceR19B80I47S12P108 : Quote := Quote.make 19 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR19B80I47S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 289 leaves
def LowPriceR19B80I47S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 10491 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002ec02f2a808f002e820b0c0e820b028082eeec200bb080b082ee082c20b8203b0c383082eec20c3b0832e02c0b820b082ec0b0e082c3bbb02c3820b0a082c20bbc20ba82082f082c3082e020bb8230382ee0c08e0b823f082c3082e820b082ec20b082e08c23b082c3830ee820b082e0c23b082c282308eec20b082e082c3b082e820f082e08f082c2836eeee⟩

def LowPriceR19B80I47S14P108 : Quote := Quote.make 19 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR19B80I47S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 149 leaves
def LowPriceR19B80I47S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 1657 125, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea8000c0ba00ec20b082e038302ec20cbbba8030280ec3082e0c20bb0c832e80e03b082c32820b082eee802f02c0e03b082c3820b0ee80e082f082c20f0e80e03b0c38309eeeeeee⟩

def LowPriceR19B80I47S7P108 : Quote := Quote.make 19 (Fr.frac 47 33) (Fr.frac 3 2) LowPriceR19B80I47S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 185 leaves
def LowPriceR19B80I48S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 94871 5000, Fr.frac 1 256, Fr.frac 121821569 134217728,
    0x3bba800082e800e802eee800b020b830380eee82080ef082c2082f0c0b80f080eee802e0c203bb080ec3082e082c0e0c3bb83082e082c0e0c0bbb03830ec3082e082c0e0c3bb80b082e080ec0e0c0bbb039c3082e79eeeeeeee⟩

def LowPriceR19B80I48S0P108 : Quote := Quote.make 19 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR19B80I48S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 178 leaves
def LowPriceR19B80I48S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 73607 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x32ea8000b800ba0c0a0c20bbbc20c3b0a082c20b830e0c3b0832ec20cbba802c20b02c20b820b082ee082c23082e0c23bb082c32820b082ec32820b08e08c3b082ee80e082f0c0e83082ec320b08e80e08f0c2836eeeee⟩

def LowPriceR19B80I48S10P108 : Quote := Quote.make 19 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR19B80I48S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 199 leaves
def LowPriceR19B80I48S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 10293 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f02ea800e0200bbb02c203b820b082c20ba00b8082ec20b0ca082c20bbbc20cb2082c820b0ec0bba80082e80280eec3082e0c20bb082c20b820b082ee0c20b80ec20b082e0c3bb082c820b2c8320b2e8082e0382f082c2830ec232820f086eeeee⟩

def LowPriceR19B80I48S11P108 : Quote := Quote.make 19 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR19B80I48S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 234 leaves
def LowPriceR19B80I48S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4107 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea800802ee02c3082e082c02e0c20bbbb082c20cb80a02c20bb082c0ba082c20b820b082ec20b0a082c20bbbc0b20832cba820f082c20b0c20b83082ee820b082c30e83082eec20b082e082c20bb082c23820b0ee08c23832c320bb082c8232e82302382e082f08c282c3282309eeeee⟩

def LowPriceR19B80I48S12P108 : Quote := Quote.make 19 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR19B80I48S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 304 leaves
def LowPriceR19B80I48S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 10353 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb0302ec02f0ea808f002e820b0c0e820b028082eeec20c0bb0820b082ee082c203b8203b0c0b83082eec20c3b0830ee082c20b820b082ec20b02e082c20bbbb02c0b820b0a0c832c20bbc20cba82082f082c082e023b8230382ee00e0b823f082c3082e820b082ec20b082e08c23b082c238230ee820b082e0c23b082c282308eec320b082e082c3b082e823082e08f082c2836eeee⟩

def LowPriceR19B80I48S14P108 : Quote := Quote.make 19 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR19B80I48S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 153 leaves
def LowPriceR19B80I48S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 27451 2000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2ea8000c0ba00ec20b082e038302ec320cbbba8030280ec3082e0c20bb0c832e80e03b0282c32820b082eee80f082c0e03b082c23820b0ee80e082f082c20f02e80e03b0c38309eeeeeee⟩

def LowPriceR19B80I48S7P108 : Quote := Quote.make 19 (Fr.frac 3 2) (Fr.frac 49 31) LowPriceR19B80I48S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 202 leaves
def LowPriceR19B80I49S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 198887 10000, Fr.frac 1 256, Fr.frac 242825691 268435456,
    0x3bba800080ee800e8082eee800b0c20b80b0380eee82080ef080ec2082f0c0b80b0830eee802e0c203bb0380ec0b0c0ba082c0e0c0bbb83082e082c0e0c0bbb038302ec0b082e082c0e0c0bbb80b080ee080ec30e0c20bbb039c0b082e79eeeeeeee⟩

def LowPriceR19B80I49S0P108 : Quote := Quote.make 19 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR19B80I49S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 182 leaves
def LowPriceR19B80I49S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 37469 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3032ea8000b800ba0c0a0c20bbbc20c0bb0a082c20b830e0c3b0832ec320cbba802c20b0c20b820b082ee082c23082e0c20bbb082c32820b082ec32820b082e082c3b082ee80e08f0c0e83082ec320b08e80e08f0c2836eeeee⟩

def LowPriceR19B80I49S10P108 : Quote := Quote.make 19 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR19B80I49S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 204 leaves
def LowPriceR19B80I49S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 51961 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f032ea8020203bb02c203b820b082c20ba00b8082ec20b0c3a082c20bbbc20cb2082c3820b0ec20bba80082e80280eec3082e0c20bb082c20b820b082ee0c20b80ec20b082e08c3bb082c820b2c28320b2e8082e082f082c2830ec20b0e820f086eeeee⟩

def LowPriceR19B80I49S11P108 : Quote := Quote.make 19 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR19B80I49S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 237 leaves
def LowPriceR19B80I49S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 32883 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea800802ee02c3082e082c0e020bbbb080ec20cb80a02c20bb082c20ba082c20b820b082ec20b0a082c20bbbc20b20c832cba820f082c20b0c20b83082ee820b08c0e83082eec20b082e082c20bb082c20b820b08ee08c23830ec2320bb082c820b2e8302382e08f08c282c3282309eeeee⟩

def LowPriceR19B80I49S12P108 : Quote := Quote.make 19 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR19B80I49S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 314 leaves
def LowPriceR19B80I49S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2551 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb0302ec02f02ea808f002e820b0c0e820b02802eeec20c0bb02820b082ee082c203b8203b0c0b83082eec20c0bb0c80b02ee082c20b820b082ec20b082e082c20bbbb082c0b820cb0a02c820b0ec20bbc20cba8208f082c082e03b830382ee00e0b823f082c3082e820b082ec20b082e08c23b082c20b8230ee823082e023b082c282308eec320cb082e082c23b082e823082e08f082c2836eeee⟩

def LowPriceR19B80I49S14P108 : Quote := Quote.make 19 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR19B80I49S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 166 leaves
def LowPriceR19B80I49S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 8892 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea8000c0ba00ec20b082e0383082ec320cbbba8030280ec3082e0c20bb0c832e8082e020bb0280ec32820b082eee80f082c082e023b082c20b820b0ee80e082f0380ec20f02e80e03b0c38309eeeeeee⟩

def LowPriceR19B80I49S7P108 : Quote := Quote.make 19 (Fr.frac 49 31) (Fr.frac 5 3) LowPriceR19B80I49S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 224 leaves
def LowPriceR19B80I50S0P108Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 41799 2000, Fr.frac 1 256, Fr.frac 241954901 268435456,
    0x3bba800c080ee0c0e03bba800b0c0e03b80b038302eee8200bb080ec0e082f0c20b820b03830eee802e0c203bb038302ec20b0c0ba080ec303a0c20bbb83082e082c0e0c0bbb0383082ec20b080ee080ec30e0c20bbb80b080ee080ec30e0c20bbb0c39c20b081ee79eeeeeeee⟩

def LowPriceR19B80I50S0P108 : Quote := Quote.make 19 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR19B80I50S0P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 192 leaves
def LowPriceR19B80I50S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4768 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0x300b0eea8000b80f00b80f080eeec202c0bb0ca082c20b830e02c0bb0c832ec3202cbba802c20b0c20b820b082ee082c23082e0c20bbb083c20b8320bc320cb820b082e082c3bc320cba80e08f0c0e83082ec320b082e80e0b0c2836eeeee⟩

def LowPriceR19B80I50S10P108 : Quote := Quote.make 19 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR19B80I50S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 212 leaves
def LowPriceR19B80I50S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 10487 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00b2ea8020203bb02c200bb80e00b8082ef082c20b80e082f0c3830eeec202cb0a082c3820cb082ec20bba80082e80280eec3082e0c20bb082c20b820b082ee0c20b80ec20b082e08c23bb0c820bc2382320bc20ba8082e08f082c28308ec20b0e820b086eeeee⟩

def LowPriceR19B80I50S11P108 : Quote := Quote.make 19 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR19B80I50S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 231 leaves
def LowPriceR19B80I50S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 411 125, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2c02f02ea8000ba02c082e02c0e020bbbb080ec202c3b802f082e082c20b820b082ef082c20b832082f082eec20b20c820b2cba820f082c20b0c20b83082ee820b0c0e83082eec20b082e082c20bb082c20b820b08ee08c20b830ec230e0bb0c820bc3a830382e08f08c282c3282309eeeee⟩

def LowPriceR19B80I50S12P108 : Quote := Quote.make 19 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR19B80I50S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 170 leaves
def LowPriceR19B80I50S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 73831 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea8000c0ba00ec20b082e0383082ec3202cbbba803020b8082e020bbc3082e0c20bb082c8232e0c20b80e0bc320cbba83082c082e0c20bb082c20b820b08ee80e03b0380ec20f02e80e03b0c38309eeeeeee⟩

def LowPriceR19B80I50S7P108 : Quote := Quote.make 19 (Fr.frac 5 3) (Fr.frac 51 29) LowPriceR19B80I50S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 237 leaves
def LowPriceR19B80I51S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 6569 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec00ef032ea8000ba02c082e02c0e020bbbb080ec202c0bb8202f082e082c20b820b082ef082c20b830e082f0832eec20b202c820b2c3ba80f02c20b020b808ee8230c0e8082eec20b082e082c20bb082c20b820b082ee08c20b830ec20b0e0cbb08c820bc3a830382e08f08c282c3282309eeeee⟩

def LowPriceR19B80I51S12P108 : Quote := Quote.make 19 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR19B80I51S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 340 leaves
def LowPriceR19B80I51S14P108Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 9869 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00b02ec02f02ea808f002e80b0c0e830280eeec20c0bb0820bc20c3ba082c203b820b0c0b83082eec30e02c20bb02c0b820b082ee082c20b820b082ec20b082e082c20bbbb0830ec20b82082f082e082c20b820b082ef0c820f2ec32082cba820f0c0e03b83082ee020b82f082c308e820b082ec20b082e08c23b082c20b820b08ee83082e03b082c30e823082eec20b08e08c3b082e082c20bb08ca823082e08f082c2836eeee⟩

def LowPriceR19B80I51S14P108 : Quote := Quote.make 19 (Fr.frac 51 29) (Fr.frac 13 7) LowPriceR19B80I51S14P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 204 leaves
def LowPriceR19B80I52S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 79071 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x300b02eea8000b8300b83080eeec202c0bb0ca080ec20cb8302e02c20bb0c820b0eec0b2082cbba80c0b0c20b83082ee082c3082e0c20bbb083c20b830e0c3bc20b0e0cb820b082e082c23bc20b20cba820f0c0e8082ec230e0b082e80e0b08c2836eeeee⟩

def LowPriceR19B80I52S10P108 : Quote := Quote.make 19 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR19B80I52S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 222 leaves
def LowPriceR19B80I52S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 5331 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2f00b2ea802020bb02c20c0bb80e038082ef082c203b80e082f0c3820f082eeec202c3b0a082c20b8320c3b082ec20bba800e80282ec082e020bb082c30e0c3b820b082ee020b80ec20b082e08c23bb0c820bc20b820b20cbc20ba8082e08f082c28308ec20b0e820b086eeeee⟩

def LowPriceR19B80I52S11P108 : Quote := Quote.make 19 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR19B80I52S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 243 leaves
def LowPriceR19B80I52S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 16389 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec002ef00b2ea8000ba0c082e0c0e00bbbb0802ec202c0bb8202f082e082c20b820b082ef0830ec20b830e082f0c832eec20cb2082c820b2c3ba80f0c20b020b808ee830c0e8082eec20b082e082c20bb082c20b820b082ee08c20b830ec20b08e0cbb083c820bc3a80382e08f082c282c23282309eeeee⟩

def LowPriceR19B80I52S12P108 : Quote := Quote.make 19 (Fr.frac 13 7) (Fr.frac 53 27) LowPriceR19B80I52S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
