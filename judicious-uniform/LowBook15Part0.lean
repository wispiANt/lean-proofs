module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 286 leaves
def LowPriceR14B96I49S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 22667 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f2a8028038082eec03b080b082ee0c203b80b0c3a082c0a03bbc0e0c0bb0c3820b02ee082c20b820b082ec20b082e082c20bbbb020bc0b820cb02e02c8232c20bbc20ba8020b8082ee00e0b823f082c0e03b820b0382ec20b0a08c20bb082c20ba0c380ec320bb823082e0c23b082c20b82308eec320cb08e08c832f082e820f082e082f082c3831eeeee⟩

def LowPriceR14B96I49S12P105 : Quote := Quote.make 14 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR14B96I49S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 347 leaves
def LowPriceR14B96I49S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4193 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb030ec2a8002ee0082e023b808e0ff080ec082f08302ee83082e02c0e03bb0383082ec20b0a082c20bb820b082e082c203bb0830ec30e0c3b830e0c3b0c3830eeeec202c0bb0832e0830ec20b820cb0ca0c832c20bbc20b0e082c3bb0820bca820f020b80ee0c20b808ef082c0e0b820b082ec30e0c3b0c3830ee082c20bb8308e082f082c20b830eee082c308e0b823f0c82c20b820b082ec2320cb8230e0b082ec20f28230e08f09eeee⟩

def LowPriceR14B96I49S14P105 : Quote := Quote.make 14 (Fr.frac 49 47) (Fr.frac 25 23) LowPriceR14B96I49S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 297 leaves
def LowPriceR14B96I50S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 22769 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f2a8028038082eec03b080b082ee0c203b830c3a082c0a03bbc0e0c20bb0c3820b082ee082c20b820b082ec20b082e082c20bbbb020bc0b8320cb082e082c3820b0ec20bbc20cba8020b8082ee00e0b823f082c0e03b820b082ec20b0a08c20bb082c20ba0c380ec30a0bb83082e0c23b082c20b82308eec2320cb082e082c832f082e820f0c82e082f082c3831eeeee⟩

def LowPriceR14B96I50S12P105 : Quote := Quote.make 14 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR14B96I50S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 353 leaves
def LowPriceR14B96I50S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 2081 2500, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00f0ec2a8002ee0082e023b80e3f080ec082f080b02ee8082e02c0e03bb0383082ec20b0a082c20bb820b082e082c20bb03830ec30e0c3b830e0c3b0c3830eeeec202c0bb0832e0830ec20cb8320c3b0c3a0c3830ec20bbc20b0e082c20bbb0820bca820f0380ee0c20b808ef082c20b820b082ec30e0c3b0c3830ee082c20bb8308e082f082c20b830eee082c308e0b823f0c82c20b820b082ec20b20cb8230e0b082ec20f28230e08f0c9eeee⟩

def LowPriceR14B96I50S14P105 : Quote := Quote.make 14 (Fr.frac 25 23) (Fr.frac 17 15) LowPriceR14B96I50S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 299 leaves
def LowPriceR14B96I51S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 22857 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f2a8028028082eec03b0380b082ee0c203b82082f0383082eec0e0c20bb02c0b820b082ee082c20b820b082ec20b082e082c20bbbb0820bc0b832082c3b082e082c3820b0ec20bbc20cba8020b8082ee020b823f082c0e03b820b082ec208f082e0c2380ef082c20b820f08ee83082e0c23b082c20b82308eec230e0cb082e083c3b082e820f0c82e082f082c2831eeeee⟩

def LowPriceR14B96I51S12P105 : Quote := Quote.make 14 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR14B96I51S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 373 leaves
def LowPriceR14B96I51S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1651 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb00f02ec2a8002ee002e03b80e3f080ec03b080b02ee8082e02c0e03bb0383082ec2082f038302ee820b082e082c20bb03830ec30e0c0bb830e0c3b082c20b823082eeeec202c0bb080b2e0c380b0ec20c3b8202f082e082c3830ef02c3820f0eec20b02e0832c20bbb0820bca820f0380ee020b808ef082c20b820b082ec30e03b0c3830ee082c20bb8308e082f08c20b80eee082c308e0b823f0c3832c20b820b082ec208f08e82308e0b082ec20b282308e08f0c9eeee⟩

def LowPriceR14B96I51S14P105 : Quote := Quote.make 14 (Fr.frac 17 15) (Fr.frac 13 11) LowPriceR14B96I51S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 270 leaves
def LowPriceR14B96I52S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 33657 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c02f02ea800802ee00ec0b03802ee080ec3082e082c20bbbb08203bc202c3b80b082e082c20bb02c2820b0ee082c20b80e03b0c832ec20b02e082c3bbc0b20c820bcba80e083f082c0e082f082c20b823082ee820b082c20b83082eec20b082e082c20bb082c38230ee08c3820bc320bb082c832e8230c382e0382f0c382c32820f09eeeee⟩

def LowPriceR14B96I52S11P105 : Quote := Quote.make 14 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR14B96I52S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 299 leaves
def LowPriceR14B96I52S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 11467 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f0ea8028028082eec203b03820b082ee0c20b8202f0383082eec0e0c20bb02c0b820b082ee082c20b820b082ec20b082e082c20bbbb0820bc0b832082c3b082e082c3820b0ec20bbc20cba8020b8082ee020b823f082c0e03b823082ec208f082e0c2380ef082c20b820f08ee83082e023b082c20b82308eec20b0e0cb082e083c3b082e820f0c82e082f082c2831eeeee⟩

def LowPriceR14B96I52S12P105 : Quote := Quote.make 14 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR14B96I52S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 396 leaves
def LowPriceR14B96I52S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4089 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xbb002f02ec32a8002ee00e03b80e3f080ec203b080b02ee8082e0c203bb00b83082ec2082f0c380f02ee820b082e082c20bb03830ec302e02c20bb830e0c3b082c20b820b082eeeec2082c20bb080b0ee0c380b02ec3202c3b82082f082e082c20b820b0ef082c3820f0eec20cb082e0c832c20bbb0820cbc3a8230380ee020b80ef082c20b823082ec30e03b0c3830ee082c20bb8308e082f08c20b80eee08c308e0b823f0c3830ec320b820b082ec208f08e82308e0b0c82ec20b282308e08f0c9eeee⟩

def LowPriceR14B96I52S14P105 : Quote := Quote.make 14 (Fr.frac 13 11) (Fr.frac 53 43) LowPriceR14B96I52S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 257 leaves
def LowPriceR14B96I53S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 46047 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f032ea800e00e020bbb00bc20c0bb8200bb02c2820b082ee0c20b83082ec203b0c830ee0c3830ec30e0c3bbbc202cb0e0832c0b820b0a082c3bc20bba80f0082e8020b80eec3082e0c20bb0c380ec320b820b082ee0c23820bc20b08e0c3bb082c8232c38320b0ee80382e0382f082c20b830ec20f0e80e08f0c836eeeee⟩

def LowPriceR14B96I53S10P105 : Quote := Quote.make 14 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR14B96I53S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 281 leaves
def LowPriceR14B96I53S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 33971 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec02f02ea800802ee02c0b03802ee082c3082e082c20bbbb08203bc202c3b80b082e082c20bb082c2820b02ee082c20cb80e03b0c3832ec20b082e082c20bbbc0b20c820bcba80e083f082c0e082f082c20b823082ee820b082c0e0b83082eec0e0b082e082c20bb082c38230ee08c23820bc320bb082c8232e8230c382e0382f08c382c32820f09eeeee⟩

def LowPriceR14B96I53S11P105 : Quote := Quote.make 14 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR14B96I53S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 306 leaves
def LowPriceR14B96I53S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 5749 2500, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea802802802eec203b00b820b080eee0c20b820f038302eec0e0c20bb02c20b820b082ee082c20b820b082ec20b082e082c20bbbb0820cbc0b80b0e082c0bb082e082c20b820b08ec20bbc20cba8020b8082ee020b823f02c0e0b83082ec208f082e0c2380ef082c20b820f08ee83082e023b082c20b82308eec20b0e0cb082e083c23b082e820f0c82e082f082c28309eeeee⟩

def LowPriceR14B96I53S12P105 : Quote := Quote.make 14 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR14B96I53S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 416 leaves
def LowPriceR14B96I53S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 1619 2000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3bb002f02ec0f2a8002ee00e03b80e3f080ec203b080b082ee8082e0c203bb0383082ec2082f0c380f082ee80b082e082c20bb0380ec3082e082c20bb830e0c3b082c20b823082eeeec0e082c20bb0820b02ee0c3820b082ec30e082c0bb82082f082e082c20b820b082ef082c20b820f082eec20cb082e0c3832c20bbb0c8320cbc3a830382e020b80ef082c20b83082ec0e03b0c23830ee082c20bb830e082f08c20b82ee08c08e0b823f08c3830ec320b820b082ec32082f082e820b08e0b0c82ec320b0e82308e08f0c9eeee⟩

def LowPriceR14B96I53S14P105 : Quote := Quote.make 14 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR14B96I53S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 220 leaves
def LowPriceR14B96I53S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 4814 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc03b080b02ee0203b803a0203bbc0e0c0bb082e082c20b820b082ec320cbbba800e00bb0c0e03b830382ec30a0c3b0ca0c3832c20bb83082e0c20bb082c3820b0eee82080ef0380ec3082e0382f082c3820f0ee802e0280ef080ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR14B96I53S7P105 : Quote := Quote.make 14 (Fr.frac 53 43) (Fr.frac 9 7) LowPriceR14B96I53S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 251 leaves
def LowPriceR14B96I54S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 10297 1000, Fr.frac 1 256, Fr.frac 251618401 268435456,
    0x80002e0c02e0c0e03bbba803003a020bb83020b83082eee802f02c202f0c203b80f03830eee80e028082ef080ec3080ee082c0e0c0bbb83082e03c0e0c0bbb03830ec3082e082c0e0c3bb80b082e080ec30e0c20bbb038302ec3082e082c0e0c3bb80b080ee0830ec30e02c20bbb0c3871ec3082e09c0e7b9eeeeeeee⟩

def LowPriceR14B96I54S0P105 : Quote := Quote.make 14 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR14B96I54S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 267 leaves
def LowPriceR14B96I54S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 5843 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea800e00e00bbb00bc202c0bb8200bb02c0e820b082ee0c20b83082ec0e03b0c3830ee0c3830ec30e0c3bbbc202c3b0e0832c0b820b0a082c3bc20bba80f0082e8020b80eec3082e0c20bb0c380ec30e0cb820b082ee0c23820bc20b082e0c3bb082c3820b2c38320b0ee80382e0382f082c20b830ec20f0e80e08f0c836eeeee⟩

def LowPriceR14B96I54S10P105 : Quote := Quote.make 14 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR14B96I54S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 286 leaves
def LowPriceR14B96I54S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8569 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec02f02ea800802ee02c0b03802ee082c3082e02c20bbbb08203bc202c3b80b082e082c20bb082c2820b082ee080ec20c3b80e03b0c3830eec20b082e082c20bbbc20b20c820bcba82083f082c0e082f082c20b823082ee820b082c0e0b83082eec0e0b0c82e082c20bb082c23820b0ee08c23820bc320bb082c8232e8230382e0382f08c382c32820f09eeeee⟩

def LowPriceR14B96I54S11P105 : Quote := Quote.make 14 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR14B96I54S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 314 leaves
def LowPriceR14B96I54S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 11523 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea8080802eec203b00b820b0830eee0c20b80f0380eec0e0c20bb02c20b820b082ee082c20b820b082ec20b082e0380ec320bbbb0820cbc20b820b0e082c20bb082e082c20b820b082ec320cbbc20cba8020b8082ee020b823f0c20b83082ec20f082e0c2380ef082c20b820f082ee83082e03b082c20b82308eec20b08e08c3b082e0c823c23b082e820f0c382e082f082c28309eeeee⟩

def LowPriceR14B96I54S12P105 : Quote := Quote.make 14 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR14B96I54S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 421 leaves
def LowPriceR14B96I54S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4003 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3bb002f02ec02f2a8002ee00e03b80e3f080ec203b080b082ee8082e0c20bb0383082ec2082f0c380f082ee80b082e082c20bb0380ec3082e082c20bb80e03b082c20b823082eeeec30e082c20bb0c820b02ee0c0b820b082ec30e082c20bb82082f082e082c20b820b082ef082c20b8208f082eec320c3b082e082c3830ec20bbb0c8320cbc3a83082e02382f082c20b83082ec0e0b0c23830ee082c20bb80e082f08c2382ee08c08e0b823f08c23830ec30e0cb820b082ec32082f082e820b08e0b0c82ec320b0e82308e08f0c9eeee⟩

def LowPriceR14B96I54S14P105 : Quote := Quote.make 14 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR14B96I54S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 229 leaves
def LowPriceR14B96I54S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 9893 1250, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc03b080b02ee0203b803a00a03bbc0e0c0bb082e082c20b820b082ec320cbbba800e00bb0c0e03b830380eec20b0a0c3b0ca0c3830ec20bb83082e0c20bb0c82c23820b0eee82080ef0380ec3082e0380ef082c3820f0ee802e0280ef0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR14B96I54S7P105 : Quote := Quote.make 14 (Fr.frac 9 7) (Fr.frac 55 41) LowPriceR14B96I54S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 259 leaves
def LowPriceR14B96I55S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 21427 2000, Fr.frac 1 256, Fr.frac 251187141 268435456,
    0x8000e002e00e03bbba803003a020bb83020b83082eee802f02c202f0c203b80f03830eee80e028082ef080ec0b080ee082c0e0c0bbb83082e082c0e0c0bbb038302ec0b082e082c0e0c0bbb80b080ee080ec30e0c20bbb0c38302ec0b082e080ec0e0c3bb820b080ee0830ec30e02c20bbb0c3871ec0b082e09c0e7b9eeeeeeee⟩

def LowPriceR14B96I55S0P105 : Quote := Quote.make 14 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR14B96I55S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 268 leaves
def LowPriceR14B96I55S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 949 200, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea8020200bbb00bc202c0bb8200bb02c30e820b082ee020b83082ec0e03b0c3830ee0c3830ec30e0c3bbbc202c3b0e0832c20b820b0a082c3bc20bba830082e8020b80eec3082e0c20bb0c380ec30e0cb820b082ee0c20b820bc20b082e0c3bb082c3820b2c38320cb0ee80382e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR14B96I55S10P105 : Quote := Quote.make 14 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR14B96I55S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 294 leaves
def LowPriceR14B96I55S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 34573 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec00ef032ea800802ee02c303802ee082c3082e02c20bbbb08203bc202c0bb80b082e082c20bb082c2820b082ee080ec30e0c3b80e0c3b0c3830eec20cb082e0c82c20bbbc20b20c820bcba82083f082c2082f082c20b83082ee820b082c0e0b83082eec0e0b0c382e082c20bb082c20b820b0ee08c23820bc320bb082c8232e82302382e0382f08c382c32820f09eeeee⟩

def LowPriceR14B96I55S11P105 : Quote := Quote.make 14 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR14B96I55S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 329 leaves
def LowPriceR14B96I55S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 11541 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec02f02ea8080802eec203b00b820b0830eee0c20b80f0380eec0e0c20bb082c20b820b082ee082c20b820b082ec203b0830ee0c380ec30e0cbbbb0820c3bc20cb820b02e082c20bb0832e082c20b820b082ec320cbbc32083cba8020b8082ee020b823f0c20b83082ec20f082e0c2380ef082c20b820f082ee83082e03b082c20b823082eec20b08e08c3b082e0c823c23b082e820f0c382e082f082c28309eeeee⟩

def LowPriceR14B96I55S12P105 : Quote := Quote.make 14 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR14B96I55S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 439 leaves
def LowPriceR14B96I55S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7909 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc03bb002f02ec02f2a8002ee00e0b823f080ec203b080b082ee8082e0c20bb0383082ec2082f0c380f082ee83082e02c20bb0380ec3082e02c20bb80e03b082c20b83082eeeec302e080ec20cbb02c3820b082ee02c0b820b082ec0b02e082c20bb82082f082e082c20b820b082ef082c20b82082f082eec30e082c3b082e082c3820b0ec320bbb03c80b2082cbc0ba83082e02382f0c20b83082ec0e0b0c23830ee082c20bb80e08f08c2382ee08c08e0b823f08c23830ec230e0cb820b082ec30e082f082e820b08e0b08c82ec320b0e82308e08f0c836eeee⟩

def LowPriceR14B96I55S14P105 : Quote := Quote.make 14 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR14B96I55S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 233 leaves
def LowPriceR14B96I55S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 81373 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc03b080b02ee0203b803a00a03bbc0e0c0bb082e082c20b820b082ec320cbbba800e00bb0c0e03b830380eec20b0a082c3b0ca0c3830ec20bb830382e0c20bb0c832c23820b0eee82080ef0380ec3082e0380ef082c3820f0ee802e0280ef0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR14B96I55S7P105 : Quote := Quote.make 14 (Fr.frac 55 41) (Fr.frac 7 5) LowPriceR14B96I55S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 287 leaves
def LowPriceR14B96I56S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 111131 10000, Fr.frac 1 256, Fr.frac 250734557 268435456,
    0x8000e002e00e03bbba803030383082ee8300e03b830380eeee802f02c2082f0c0e03b820b03830eee80e028082ef0380ec0b0c20ba082c30e0c20bbb83082e082c0e0c0bbb038302ec20b080ee080ec30e0c0bbb80b080ee080ec30e0c20bbb0c383082ec20b080ee080ec30e0c0bbb820b080ee03830ec302e02c20bbb0c38709ec20b080ee09c71e7b9eeeeeeee⟩

def LowPriceR14B96I56S0P105 : Quote := Quote.make 14 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR14B96I56S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 281 leaves
def LowPriceR14B96I56S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 6021 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f00f2ea8020200bbb02c202c0bb8203b0820bc30e03c0bba020b83082ec0e03b0c3830ee0c3830ec30e0c3bbbc202c3b02e0c830ec20b820f0e0c832f082ec20bba830082e8020b80eec3082e0c20bb0c3830ec30e0c3b80e0b0c82ee0c20b820bc20b082e08c3bb082c3820b0ec282320cb0ee80382e0382f082c20b8308ec20f0e80e08f0c836eeeee⟩

def LowPriceR14B96I56S10P105 : Quote := Quote.make 14 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR14B96I56S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 295 leaves
def LowPriceR14B96I56S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 34861 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec00ef032ea800802ee02c30802ee082c3082e0c20bbbb08302ec202c0bb80b082e082c20bb0c820bc20cba080ec30e0c3b80e0c3b0c3830eec320cb082e0c832c20bbbc20cb202c820f2cba82082f082c2082f0c20b83082ee820b082c0a0b83082eec0e03b0c3832e082c20bb082c20b820b0ee08c23820bc320bb082c8232e82302382e0382f08c382c32820f09eeeee⟩

def LowPriceR14B96I56S11P105 : Quote := Quote.make 14 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR14B96I56S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 335 leaves
def LowPriceR14B96I56S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1444 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec032f02ea808080eec203b02820b08302eee020b80f0380eec0e0c20bb082c20b820b082ee082c20b820b082ec203b0c3830ee0c3830ec30e0c3bbbb0802f02ec20cb820b082e082c20bb083c3a0832c20b820b082ec320cbbc32082cba8020b808ee020b82f0c20b83082ec20b082e0c280ef082c20b820b082ee8082e03b082c20b823082eec20b082e08c3b0c82e0c823c23b0c82e820f0c382e08f082c282309eeeee⟩

def LowPriceR14B96I56S12P105 : Quote := Quote.make 14 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR14B96I56S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 437 leaves
def LowPriceR14B96I56S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 3903 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc03bb002f02ec02f2a800ee00e0b823f080ec203b0380b082ee8082e0c20bb038082ec2082f0c380b082ee83082e0c20bb080ec30a0c20bb80e03b0c20b83082eeeec302e0830ec20c3bb02c2820cb082ee02c0b820b082ec20b082e082c20bb820b082e082c2820b082ef082c20b820b082eec0b0e082c0bb0832e082c20b820b08ec320cbbb02c820b2082cbc0ba83082e0382f0c20b8308ec20b0c380ee082c20bb80e08f08c2382ee08c0e0b82f082c20b830ec230a0c3b820b082ec230e082f082e820b08e0b08c382ec2320b0e82308e08f0c836eeee⟩

def LowPriceR14B96I56S14P105 : Quote := Quote.make 14 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR14B96I56S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 237 leaves
def LowPriceR14B96I56S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 41863 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc03b080b02ee0203b830383082eec0e02c0bb0832e082c20b820b082ec320cbbba800e00bb0c0e03b830380eec2082f082e082c3830ef0c832e830382e0c20bb0c3832c20b820b0eee82080ef0380ec3082e0280ef082c3820b0ee8082e0280ef0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR14B96I56S7P105 : Quote := Quote.make 14 (Fr.frac 7 5) (Fr.frac 19 13) LowPriceR14B96I56S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
