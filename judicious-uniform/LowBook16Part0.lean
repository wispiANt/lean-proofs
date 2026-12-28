module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 240 leaves
def LowPriceR15B96I49S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 24663 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec02f2a800802eec0b080b02ee00b80a0c20bbc203b0830ee0c0b820b082ec20b082e082c20bbbb00bc3820cb02e0c8230ec20bbc20ba8020b8082ee020b823f0c20b83082ec30a0c3b082c20ba0382c320bb83082e03b082c20b82308eec320cb082e082c832f082e820f0c82e082f082c3831eeeee⟩

def LowPriceR15B96I49S12P106 : Quote := Quote.make 15 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR15B96I49S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 293 leaves
def LowPriceR15B96I49S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4503 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb02c2a800ee00e03b80e3f02c02f080ee802e0c20bb080ec30a082c20bb83082e02c20bb082c20b820b0830eeeec20c3b082e082c20b820b0ca0832c20bbc20b0e082c3bb0820bca830380ee020b808ef082c20b823082ec20b0c382e082c20bb8308e082f082c20b830eee082c308e0b823f082c20b820b082ec20b208cb820b08e0cb082ec20f282308e08f0c9eeee⟩

def LowPriceR15B96I49S14P106 : Quote := Quote.make 15 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR15B96I49S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 250 leaves
def LowPriceR15B96I50S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12391 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xec02f2a80080eec0b080b02ee00b80f080eec203b080b02ee0c20b820b082ec20b082e082c20bbbb020bc0b820cb082e082c3820b0ec20bbc20cba8020b8082ee020b823f0c20b83082ec20f082e0382f082c20b82308ee83082e03b082c20b82308eec230e0cb082e083c3b082e820f0c82e082f082c2831eeeee⟩

def LowPriceR15B96I50S12P106 : Quote := Quote.make 15 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR15B96I50S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 300 leaves
def LowPriceR15B96I50S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1789 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb030ec2a800ee00e03b80e3f02c0b080ee802e0c20bb080ec2082f080ee83082e02c20bb082c20b820b03830eeeec202c0bb0832e0830ec20b830e0c830ef0c3830eec20b0e082c20bbb0820bca83082e020b80ef082c20b83082ec20b0c382e082c20bb8308e082f08c20b830eee082c308e0b823f0c82c20b820b082ec208f08e820b08e0cb0c82ec20b282308e08f0c9eeee⟩

def LowPriceR15B96I50S14P106 : Quote := Quote.make 15 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR15B96I50S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 260 leaves
def LowPriceR15B96I51S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12443 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f2a80080eec0b080b082ee00b83080eec203b0380b02ee0c20b820b082ec20b082e082c20bbbb020bc0b8202c3b082e082c3820b0ec20bbc20cba8020b8082ee020b823f0c20b83082ec20f082e0382f082c20b820f08ee83082e03b082c20b82308eec20b0e0cb082e083c23b082e820f0c382e082f082c282309eeeee⟩

def LowPriceR15B96I51S12P106 : Quote := Quote.make 15 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR15B96I51S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 310 leaves
def LowPriceR15B96I51S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 8877 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb0302ec2a800ee00e03b80e3f02c0b08302ee802e0c20bb080ec2082f080ee83082e0c20bb082c203b820b0c3830eeeec202c0bb080b2e0830ec20cb80f02e0c3830ef0c3830eec20b02e0832c20bbb0820cbca83082e020b80ef0c20b83082ec20b0c380ee082c20bb830e082f08c20b80eee08c308e0b823f0c382c20b820b082ec2082f08e820b08e0cb0c82ec20b282308e08f0c9eeee⟩

def LowPriceR15B96I51S14P106 : Quote := Quote.make 15 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR15B96I51S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 237 leaves
def LowPriceR15B96I52S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 36871 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xc02f02ea80080ee02c3080ee082c02e0c20bbbb020bc20cb830e02c20bb0c820b0ee082c20b820b082ec20b02e082c23bbc0b20820bcba803f02c2082f0c20b83082ee820b08c20b83082eec20b082e082c20bb082c38230ee08c3820bc320bb082c8232e8230382e0382f08c382c32820f09eeeee⟩

def LowPriceR15B96I52S11P106 : Quote := Quote.make 15 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR15B96I52S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 264 leaves
def LowPriceR15B96I52S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1561 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f0ea80080eec0b080b082ee00b83080eec203b0c380b082ee0c20b80b082ec20b082e082c20bbbb0820bc0b83202c3b082e082c3820b0ec20bbc20cba8020b808ee020b823f0c20b83082ec20f082e0382f082c20b820f08ee8082e03b082c20b82308eec20b0e0c3b082e0823c23b082e820f0c382e082f082c282309eeeee⟩

def LowPriceR15B96I52S12P106 : Quote := Quote.make 15 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR15B96I52S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 324 leaves
def LowPriceR15B96I52S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 8801 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00f02ec32a800ee00e0b823f02c0b08302ee802e0c20bb080ec2082f0830ee83082e0c20bb082c203b820b0c3830eeeec202c0bb080b0ee0830ec20c3b820f082e0c3830ef02c3820f0eec20b082e0c832c20bbb0820cbc3a83082e02380ef0c20b83082ec20b0c380ee082c20bb80e082f08c20b80eee08c308e0b823f0c3832c320b820b082ec32082f082e820b08e0cb0c82ec320b282308e08f0c9eeee⟩

def LowPriceR15B96I52S14P106 : Quote := Quote.make 15 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR15B96I52S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 218 leaves
def LowPriceR15B96I53S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 12677 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f032ea800203bb02c20c3b820b0820bc20c3ba038082ec20b082e082c20bbbc20cb0e082c3832082f082ec20bba830082e80380eec3082e0c20bb082c20b820b082ee03820bc20b08e0c3bb082c3820b2c28320b0ee8082e0382f08c20b830ec20f0e80e08f0c836eeeee⟩

def LowPriceR15B96I53S10P106 : Quote := Quote.make 15 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR15B96I53S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 243 leaves
def LowPriceR15B96I53S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 37221 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c02f02ea80080ee02c3080ee02c02e0c20bbbb080ec20c3b8302e02c20bb0820bc20ba082c20b820b082ec20b082e082c20bbbc0b20c832cba803f02c2082f0c20b83082ee820b0c20b83082eec20b082e082c20bb082c23820b0ee08c23820bc320bb082c8232e830382e0382f08c382c32820f09eeeee⟩

def LowPriceR15B96I53S11P106 : Quote := Quote.make 15 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR15B96I53S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 271 leaves
def LowPriceR15B96I53S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12527 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea8000eec0b080b082ee00b83080eec203b0c3820b082ee0c20b80b082ec20b082e082c20bbbb0830ec0b830e082c3b0ca082c20b820b082ec20bbc20cba800b80ee020b823f020b83082ec20f082e0382f082c20b820f082ee8082e03b082c20b823082eec20b0e08c3b082e0c823c23b082e820f0c382e082f082c282309eeeee⟩

def LowPriceR15B96I53S12P106 : Quote := Quote.make 15 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR15B96I53S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 335 leaves
def LowPriceR15B96I53S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 8719 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec0f2a800ee020b823f02c0b08302ee802e020bb080ec2082f0830ee8082e0c20bb082c203b820b0c3830eeeec202c20bb080b02ee0830ec20c3b820f082e0c3830ef082c0b820f082eec20cb082e0c3830ec20bbb0c8320cbc3a83082e02382f0c20b83082ec20b0c380ee082c20bb80e082f08c20b80eee08c08e0b823f0c3830ec320b820b082ec32082f082e820b08e0cb08c82ec320b0e82308e08f0c9eeee⟩

def LowPriceR15B96I53S14P106 : Quote := Quote.make 15 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR15B96I53S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 185 leaves
def LowPriceR15B96I53S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 85649 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea8003c3080b0ee00b830380eec20c3b082e0c0b820b082ec20cbbba800e03b020b8082ec20f082e0c82f0c82e83082e0c20bb082c3820b0eee82082f080ec30e082f082c3830ee80e0380ef082c20cb80e08f0c3831eeeeeee⟩

def LowPriceR15B96I53S7P106 : Quote := Quote.make 15 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR15B96I53S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 220 leaves
def LowPriceR15B96I54S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 115041 10000, Fr.frac 1 256, Fr.frac 125235195 134217728,
    0xe00e0203bbba80030380ee83020b8082eee802f02c0f0c20b83080eee80e02802ef080ec3082e082c0e0c3bb8302e03c0e0c3bb03830ec3082e082c0e0c3bb83082e080ec0e0c0bbb03830ec3082e082c20c3bb80b082e080ec30e0c20bbb03871ec302e09c27b9eeeeeeee⟩

def LowPriceR15B96I54S0P106 : Quote := Quote.make 15 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR15B96I54S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 223 leaves
def LowPriceR15B96I54S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 25739 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f032ea80003bb02c20c0bb820b0820bc20c3ba038082ec20b082e082c20cbbbc202cb0e0832c0b832082f082ec20bba83002e80380eec3082e0c20bb082c20b820b082ee03820bc20b082e0c3bb082c3820b2c28320b0ee8082e0382f082c20b830ec20f0e80e08f0c836eeeee⟩

def LowPriceR15B96I54S10P106 : Quote := Quote.make 15 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR15B96I54S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 240 leaves
def LowPriceR15B96I54S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 18781 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c02f02ea80080ee0c080ee02c0e0c20bbbb0830ec202c3b8302e02c20bb0820bc20ba082c20b820b082ec20b082e082c20bbbc0b20c832cba80f0c208f0c20b83082ee820b0c20b83082eec20b082e082c20bb082c20b820b0ee08c23820bc320bb082c8232e830382e0382f08c382c32820f09eeeee⟩

def LowPriceR15B96I54S11P106 : Quote := Quote.make 15 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR15B96I54S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 273 leaves
def LowPriceR15B96I54S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 25117 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea8000eec0b0280b082ee00b83080eec203b0c0b820b082ee0c20b83082ec20b082e082c20bbbb0830ec20b80b0e082c0bb0ca082c20b820b082ec320cbbc202cba80380ee023823f020b8082ec3082e0382f082c20b820f082ee8082e03b082c20b823082eec20b08e08c3b082e0c823c23b082e820f0382e082f082c282309eeeee⟩

def LowPriceR15B96I54S12P106 : Quote := Quote.make 15 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR15B96I54S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 356 leaves
def LowPriceR15B96I54S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 8629 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f2a800ee020b823f02c0b08302ee802e020bb080ec2082f0830ee8082e0c20bb082c0e03b820b0c3830eeeec2082c20bb0820b02ee0380b02ec30e02c0bb820f082e0c20b8308ef082c20b820f082eec20c3b082e02c38230ec20bbb0c80b2082cbc0ba83082e0382f0c20b8308ec20b0382e082c20bb80e08f08c2382ee08c08e0b823f0c3830ec30e0cb820b082ec30e082f082e820b082e0cb08c82ec320b0e82308e08f0c836eeee⟩

def LowPriceR15B96I54S14P106 : Quote := Quote.make 15 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR15B96I54S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 196 leaves
def LowPriceR15B96I54S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 8799 1000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xeea8003c3080b0ee00b830380eec20c3b082e0c0b820b082ec320cbbba800e03b020b8082ec20f082e0c3832f0c832e83082e0c20bb082c23820b0eee82082f0380ec308e082f082c3820f0ee80e0280ef080ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR15B96I54S7P106 : Quote := Quote.make 15 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR15B96I54S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 234 leaves
def LowPriceR15B96I55S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 953 80, Fr.frac 1 256, Fr.frac 125006259 134217728,
    0xe00e0203bbba80030380ee83020b8082eee802f02c202f0c20b80b03830eee80e028082ef080ec30c0ba082c0e0c0bbb8302e03c0e0c0bbb03830ec3082e082c0e0c3bb83082e080ec0e0c0bbb038302ec3082e082c0e0c3bb80b080ee080ec30e0c20bbb03871ec3082e09c0e7b9eeeeeeee⟩

def LowPriceR15B96I55S0P106 : Quote := Quote.make 15 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR15B96I55S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 232 leaves
def LowPriceR15B96I55S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2613 500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea80003bb02c20c0bb820b0820bc20c3ba038082ec20b082e082c30e0c3bbbc202c3b0e0832c0b830e082f082ec20bba8002e80380eec082e0c20bb082c320b820b082ee03820bc20b082e0c3bb082c3820b0ec282320cb0ee8082e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR15B96I55S10P106 : Quote := Quote.make 15 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR15B96I55S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 239 leaves
def LowPriceR15B96I55S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 18947 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c02f02ea80080ee0c082e02c0e020bbbb0830ec202c3b8302e02c20bb0820bc20ba082c20b820b082ec20b082e082c20bbbc20b20c820f2cba80f0c20f0c20b83082ee830c20b83082eec20b082e082c20bb082c20b820b0ee08c23820bc320bb082c820b2e830382e0382f08c382c32820f09eeeee⟩

def LowPriceR15B96I55S11P106 : Quote := Quote.make 15 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR15B96I55S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 278 leaves
def LowPriceR15B96I55S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 5033 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea8002ec0b0280b082ee00b83082ec203b0c0b820b082ee0c20b83082ec20b082e082c20bbbb080f0ec20b80b0e082c20bb03ca082c20b820b082ec320cbbc32082cba80380ee023823f020b8082ec3082e0282f082c20b820b082ee808e03b082c20b823082eec20b082e08c3b0c82e0c823c23b0c82e820f0382e082f082c282309eeeee⟩

def LowPriceR15B96I55S12P106 : Quote := Quote.make 15 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR15B96I55S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 366 leaves
def LowPriceR15B96I55S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2133 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f2a800ee020b823f02c0b08302ee80e020bb080ec2082f0830ee802e0c20bb082c0a03b820b0380eeeec0e082c20bb0c820b082ee0c380b02ec30e082c20bb820b082e082c283082ef082c20b820b082eec3202c3b082e082c3820b0ec320cbbb02c820b2082cbc0ba8082e0382f0c20b80ec20b0382e082c20bb8208f0c2382ee08c08e0b823f0c3830ec30a0cb820b082ec30e082f082e820b082e0c3b08c382ec2320cb0e82308e08f0c836eeee⟩

def LowPriceR15B96I55S14P106 : Quote := Quote.make 15 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR15B96I55S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 203 leaves
def LowPriceR15B96I55S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 90447 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8003c3080b02ee00b830380eec20c3b082e02c20b820b082ec320cbbba80203b020b8082ec20f082e0c3830ef0c832e83082e0c20bb082c20b820b0eee82082f0380ec3082e0282f082c3820b0ee80e0280ef080ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR15B96I55S7P106 : Quote := Quote.make 15 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR15B96I55S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 248 leaves
def LowPriceR15B96I56S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 62063 5000, Fr.frac 1 256, Fr.frac 7797877 8388608,
    0xe00e0203bbba80030380ee83020b8082eee802f02c202f0c203b80b03830eee80e028082ef080ec30c0ba082c0e0c0bbb83082e02c0e0c0bbb038302ec0b082e082c0e0c0bbb80b082e080ec30e0c20bbb038302ec0b082e080ec0e0c0bbb80b080ee080ec30e02c20bbb0c3871ec0b082e09c1e7b9eeeeeeee⟩

def LowPriceR15B96I56S0P106 : Quote := Quote.make 15 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR15B96I56S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 238 leaves
def LowPriceR15B96I56S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 53051 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea80003bb02c20c0bb820b0820bc20c3ba038082ec20b080ee082c30e0c3bbbc202c3b02e0832c20b830e082f082ec20bba8002e80380eec082e0c20bb082c30e0cb820b082ee023820bc20b082e0c3bb082c3820b0ec282320cb0ee8082e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR15B96I56S10P106 : Quote := Quote.make 15 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR15B96I56S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 250 leaves
def LowPriceR15B96I56S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 38217 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c02f032ea80080ee0c082e02c0e020bbbb08302ec202c0bb8302e02c20bb0820bc20ba082c20b820b0380eec20b082e082c20bbbc20b202c820f2cba80f0c20f0c20b83082ee830c20b83082eec20b082e082c20bb082c20b820b08ee08c23820bc230e0bb0c82c820b2e830382e0382f08c2382c32820f09eeeee⟩

def LowPriceR15B96I56S11P106 : Quote := Quote.make 15 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR15B96I56S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 286 leaves
def LowPriceR15B96I56S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12599 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea8002ec0b0280b082ee00b83082ec203b0c0b820b082ee0c20b83082ec20b082e082c20bbbb080f02ec20cb820b02e082c20bb083c3a082c20b820b082ec0b20cbbc32082cba80380ee023823f020b8082ec3082e0282f082c20b820b082ee808e03b082c20b823082eec20b082e082c3b0c82e0c823c20bb0c82e820f0382e08f082c282309eeeee⟩

def LowPriceR15B96I56S12P106 : Quote := Quote.make 15 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR15B96I56S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 377 leaves
def LowPriceR15B96I56S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 8427 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec02f2a800ee020b823f02c0b08302ee80e020bb080ec2082f0830ee802e020bb082c0a03b820b0380eeeec0e082c20bb0c2820b082ee0c380b082ec30e082c20bb820b082e082c283082ef082c20b820b082eec30e082c0bb0832e082c20b820b08ec320cbbb02c820b2082cbc0ba8082e082f02380ec20b0382e082c20bb8208f0c2382ee08c08e0b823f0c23830ec230a0c3b820b082ec230e082f0c82e820b082e0c3b08c382ec2320cb0e82308e08f08c836eeee⟩

def LowPriceR15B96I56S14P106 : Quote := Quote.make 15 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR15B96I56S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 204 leaves
def LowPriceR15B96I56S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 1861 200, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8003c3080b02ee00b830380eec20c3b082e02c20b820b082ec320cbbba80203b020b8082ec20f082e0c3830ef0c832e83082e0c20bb0c82c20b820b0eee8082f0380ec3082e0280ef082c3820b0ee80e0282f0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR15B96I56S7P106 : Quote := Quote.make 15 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR15B96I56S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 274 leaves
def LowPriceR15B96I57S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 128899 10000, Fr.frac 1 256, Fr.frac 62256829 67108864,
    0xe00e0203bbba80030380ee83020b83082eee802f02c202f0c0e03b820b03830eee80e028082ef080ec0b0c20ba082c303a0c20bbb83082e02c0e0c0bbb038302ec20b080ee080ec30e0c20bbb80b080ee080ec30e0c20bbb0c383082ec20b080ee080ec30e0c0bbb820b080ee0830ec302e02c20bbb0c38709ec20b080ee09c71e7b9eeeeeeee⟩

def LowPriceR15B96I57S0P106 : Quote := Quote.make 15 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR15B96I57S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 246 leaves
def LowPriceR15B96I57S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 13463 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea80003bb02c20c0bb820b0820bc20c3ba03802ec20b02830ee082c30e0c3bbbc202c3b02e0830ec20b80b0e0c832f082ec20bba800e80380eec082e020bb082c30e0c3b820b082ee023820bc20b082e08c23bb082c23820b0ec2820b20cb0ee8082e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR15B96I57S10P106 : Quote := Quote.make 15 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR15B96I57S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 261 leaves
def LowPriceR15B96I57S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 38529 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c00ef032ea80080ee0c082e0c0e020bbbb08302ec202c0bb83082e02c20bb0820bc20cba082c203b820b03830eec20cb082e0c832c20bbbc20cb202c820f2cba80f0c20f0c20b8308ee830c20b83082eec20b0382e082c20bb082c20b820b08ee08c20b820bc230e0cbb0c82c820b2e830382e0382f08c23832c32820f09eeeee⟩

def LowPriceR15B96I57S11P106 : Quote := Quote.make 15 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR15B96I57S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 298 leaves
def LowPriceR15B96I57S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 12607 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea8002ec0b0280b080eee00b83082ec203b0c0b820b082ee0c20b83082ec20b082e082c20bbbb080f02ec20cb820b082e082c20bb0820bc3a082c20b820b082ec20b2082cbbc0b2082cba80380ee02382f020b8082ec3082e0282f082c20b820b082ee808e03b082c20b823082eec20b082e082c23b0c832e0c3820bc20bb0c832e8230382e08f0c82c282309eeeee⟩

def LowPriceR15B96I57S12P106 : Quote := Quote.make 15 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR15B96I57S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 392 leaves
def LowPriceR15B96I57S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2079 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3bb002f02ec02f2a800ee023823f02c0b08302ee80e020bb080ec2082f0830ee80e03b082c0a03b820b0380eeeec302e082c20bb02c2820b082ee0c380b082ec0b02e082c20bb820b082e08c283082ef082c20b820b082eec0b0e082c20bb0c832e082c20b820b082ec30e0c3bbb02c3820b0a082c3bc20ba8082e082f0380ec20b0382e082c20bb8208f0c2382ee08c0e0b82f0c23830ec230a0c3b820b082ec20b08e082f0c82e820b082e0c3b082c2382ec20b20cb08e82308e08f08c2836eeee⟩

def LowPriceR15B96I57S14P106 : Quote := Quote.make 15 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR15B96I57S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
