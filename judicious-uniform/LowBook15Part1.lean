module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 305 leaves
def LowPriceR14B96I57S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 7213 625, Fr.frac 1 256, Fr.frac 250259031 268435456,
    0x28000e002e00e03bbba8030300b83082ee8300e03b830380eeee802f02c2082f0c0e03b8203b0c38302eee80e0c203bb0380ec20b02c20ba080ec30c3a0c20bbb83082e082c0e0c0bbb0383082ec20b0380ee080ec30e0c20bbb80b080ee080ec30e02c20bbb0c383082ec20b080ee080ec30e0c20bbb820b03830ee03830ec302e02c203bbb0c0b8709ec20b080ee09c71e7b9eeeeeeee⟩

def LowPriceR14B96I57S0P105 : Quote := Quote.make 14 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR14B96I57S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 292 leaves
def LowPriceR14B96I57S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 48897 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f2ea8020200bbb02c202c0bb8203b0820bc30e03c0bba020b83082ec0e03b0c380b02ee0c3830ec20b082e082c3bbbc2082c3b02e0c830ec20b820f0e0c832f082ec20bba830082e8020b80eec3082e0c20bb0c3830ec30e0c3b80e0b0c82ee0c20b820bc20b082e08c23bb0c82c3820b0ec282320cb0ee80382e0282f082c20b8308ec20f0e80e0b0c836eeeee⟩

def LowPriceR14B96I57S10P105 : Quote := Quote.make 14 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR14B96I57S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 307 leaves
def LowPriceR14B96I57S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 35141 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec00ef00f2ea800802ee02c30802ee082c3082e0c20bbbb08302ec2082c0bb80b082e082c203bb0c3820cbc20cba080ec30e0c3b80e03b0c3830eec320c3b082e0c3832c20bbbc20cb202c820f2cba820f082c2082f0c20b83082ee820b082c0a0b83082eec0e03b0c3830ee082c20bb0c82c20b820b08ee082c20b820bc230e0bb0c82c820b2e82302382e0282f08c382c3282309eeeee⟩

def LowPriceR14B96I57S11P105 : Quote := Quote.make 14 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR14B96I57S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 343 leaves
def LowPriceR14B96I57S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2889 1250, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec030ef02ea808080eec03b02820b08302eee020b830380eec0e0c20bb082c20b820b082ee02c20b820b082ec0e03b0c3830ee0c3830ec30e0c3bbbb0802f02ec20cb820b082e082c20bb0820bc3a0c832c20b8320cb082ec20b208cbbc0b2082cba800b80ee02382f0c20b83082ec20b082e0c280ef0382c320b820b082ee8082e03b082c20b823082eec20b082e082c3b0c82e0c823c20bb0c82e820b0382e08f082c282309eeeee⟩

def LowPriceR14B96I57S12P105 : Quote := Quote.make 14 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR14B96I57S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 445 leaves
def LowPriceR14B96I57S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 481 625, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc00bbb002f032ec02f2a800ee020b823f080ec203b0380b082ee8082e0c20bb038082ec2082f0c380b082ee83082e0c20bb082c30a0c20bb80e0b0c20b83082eeeec0b02e0830ec20c3bb02c2820c3b082ee02c20b820b082ec20b082e082c20bb820b082e082c2820b082ef082c20b820b082eec20b02e082c20bb0c832e082c20b820b082ec320cbbb02c3820b2082cbc20ba83082e0282f0c20b808ec20b0c380ee082c20bb820b0c2382ee08c0a0b82f08c20b830ec20b0a0c3b820b082ec230e082f0c82e820b082e0b08c382ec2320cb0e82308e08f0c836eeee⟩

def LowPriceR14B96I57S14P105 : Quote := Quote.make 14 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR14B96I57S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 243 leaves
def LowPriceR14B96I57S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 10777 1250, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc0b080b02ee0203b830383082eec0e02c0bb0832e082c20b820b082ec320cbbba800e020bb0c0e03b830380eec2082f082e082c238230ef0c832e830380ee0c20bb0c3830ec20b8320b08eee82080ef0380ec3082e0280ef082c3820b0ee8082e0c20bb0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR14B96I57S7P105 : Quote := Quote.make 14 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR14B96I57S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 323 leaves
def LowPriceR14B96I58S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 60037 5000, Fr.frac 1 256, Fr.frac 62439693 67108864,
    0x28000e002e00e03bbba80303020b83082ee80b0c0e03b830380eeee802f02c2082f02c0e0c3b8203b0c383082eee80e0c203bb03802ec20b02c203ba080ec30c3a02c20bbb83082e082c0e0c0bbb0c383082ec20b03830ee03830ec302e02c20bbb820b080ee080ec302e02c20bbb0c0b80b082ec20b03830ee03830ec302e02c20bbb820b03830ee03830ec3082e082c203bbb0c0b9c20b03830ee79eeeeeeee⟩

def LowPriceR14B96I58S0P105 : Quote := Quote.make 14 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR14B96I58S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 302 leaves
def LowPriceR14B96I58S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 49637 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f2ea8020203bb02c202c0bb8203b0820bc30e03c0bba020b83082ec0e03b0c0b820b082ee0c3830ec20b082e082c20bbbbc2082c0bb02e0c80b0ec20b820f0e0c832f082ec20bba80082e802380eec3082e0c20bb0c3830ec20b08e0c3b80e0b0c382ee0c20b820bc20b082e08c23bb0c82c23820b0ec2820b20cb0ee80382e0282f082c20b8308ec20f0e80e0b0c836eeeee⟩

def LowPriceR14B96I58S10P105 : Quote := Quote.make 14 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR14B96I58S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 314 leaves
def LowPriceR14B96I58S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 35411 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec002ef00f2ea800802ee02c3080ee082c3082e0c20bbbb08302ec2082c20bb80b082e082c203bb0c3820c3bc20cba080ec30e0c3b80e03b0c20b830eec30e0c3b082e0c3830ec20bbbc20cb2082c820f2c3ba80f02c2082f0c20b83082ee820b08c0a0b83082eec0e03b0c3830ee082c20bb0c832c20b820b08ee082c20b820bc230e0cbb0c82c820b2e8302382e0282f08c2382c3282309eeeee⟩

def LowPriceR14B96I58S11P105 : Quote := Quote.make 14 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR14B96I58S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 354 leaves
def LowPriceR14B96I58S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 4621 2000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec030ef02ea808080eec03b02820b08302eee020b83080eec0e0c20bb082c20b820b080eee02c20b820b082ec0e03b0c3830ee0c380ec30e0c3bbbb082082f082ec202c3b820b082e0832c20bb0820bc3a0c3830ec20b830e0cb082ec20b2082cbbc0b2082cba80380ee02382f020b8082ec20b082e0280ef0382c30e0b820b082ee8082e03b082c0a0b823082eec20b082e082c23b0c832e0c3823c20bb0c832e820b0382e08f082c282309eeeee⟩

def LowPriceR14B96I58S12P105 : Quote := Quote.make 14 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR14B96I58S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 462 leaves
def LowPriceR14B96I58S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7579 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc00bbb002f030eec02f0ea800ee020b823f082c203b0380b082ee802e020bb03802ec2082f0c380b082ee83082e0c20bb082c30a0c20bb820b0c20b8308eeeec0b02e0830ec202c0bbb02c28202c3b0832ee02c20b820b082ec20b082e082c20bb820b082e082c2820b082ef082c20b820b082eec20b082e082c20bb0c3820b0ee082c20b820b082ec20b0e08c3bbb082c3820b0a082c3bc20ba83082e082f0c20b80ec20b0c380ee082c20bb820b0c2382ee08c0a0b82f08c20b830ec20b0a0c3b820b082ec20b08e082f0c82e820b082e0b08c382ec20b20cb08e82308e08f08c2836eeee⟩

def LowPriceR14B96I58S14P105 : Quote := Quote.make 14 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR14B96I58S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 251 leaves
def LowPriceR14B96I58S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 44429 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc0b080b02ee020b830383082eec0e02c20bb0832e082c20b820b082ec320cbbba800e020bb0c0e03b830380eec0e082f082e082c20b820b08ef0c832e830380ee0c0e0bb08c3830ec20b8320cb082eee82080ef03802ec3082e0280ef082c3820b0ee8082e0c23b0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR14B96I58S7P105 : Quote := Quote.make 14 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR14B96I58S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 347 leaves
def LowPriceR14B96I59S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 125101 10000, Fr.frac 1 256, Fr.frac 249231801 268435456,
    0x28000e002e00e03bbba80303020b83082ee80b0c03a03b830380eeee802f02c0e03b082c0e0c3b8203b0c20b83082eee80e0c203bb03802ec30e0380ef082c0e0c3b80e082f0c38302eee83080ee082c0e0c20bbb0c0b83082ec20b0c38302ee03830ec3082e082c20bbb820b03830ee080ec302e02c20bbb0c20b80b082ec20b03830ee03830ec3082e082c20bbb820b03830ee03830ec3082e082c203bbb0c20b9c20b03830ee79eeeeeeee⟩

def LowPriceR14B96I59S0P105 : Quote := Quote.make 14 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR14B96I59S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 312 leaves
def LowPriceR14B96I59S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 6299 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f0eea800203bb02c202c20bb8203b0820bc30e02c20bba020b8082ec0e03b0c2820b082ee03830ec20b082e082c20bbbbc32082c0bb082e0c380b0ec20b820b0e08c832f082ec20bba80082e80280eec3082e0c20bb0c3830ec20b082e08c3b80e03b0c3832ee0c20b830ec20b082e08c23bb0c832c20b820b0ec2820b0e0cb0ee80382e0282f082c30e82308ec20b0e80e0b0c836eeeee⟩

def LowPriceR14B96I59S10P105 : Quote := Quote.make 14 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR14B96I59S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 329 leaves
def LowPriceR14B96I59S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 35673 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec002ef00f2ea800802ee0c3080ee02c082e0c20bbbb08302ec30e082c20bb80b082e082c203bb0c38320c3bc320c3ba080ec30e0c20bb80e03b0c20b83082eec30e082c3b0832e082c38230ec20bbbc202cb2082c82082f0ec3ba80f0c20b0c20b83082ee820b08c308e83082eec0e03b0c3830ee082c20bb0c3832c20b820b082ee082c20b830ec230e0cbb0c82c820b2e8302382e0282f08c2832c3282309eeeee⟩

def LowPriceR14B96I59S11P105 : Quote := Quote.make 14 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR14B96I59S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 361 leaves
def LowPriceR14B96I59S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 23083 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec00b02ef032ea8002ec0b02820b08302eee00b83080eec0e0c20bb082c20b820b0830eee0c20b820b082ec0e03b0c3830ee0380ec30e0c3bbbb0c382082f082ec202c3b820b082e0830ec20bb0820bc0ba0c3830ec320cb830e0c3b082ec20b0e082c3bbc0b2082cba80380ee02382f00e8082ec20b082e0c20bb0382c30e0b820b082ee808e03b082c2308e823082eec320b082e082c23b08c832e0c382c20bb08c832e8230382e08f0c82c282309eeeee⟩

def LowPriceR14B96I59S12P105 : Quote := Quote.make 14 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR14B96I59S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 260 leaves
def LowPriceR14B96I59S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 91673 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc0b080b02ee00b830383082eec0e02c20bb0832e082c20b8203b0832ec320cbbba800e020bb0c0a03b830380eec0e0c3b0c832e082c2820b082ef0c832e830380ee082c0e03bb082c3830ec20b830e0cb082eee82080ef028082ec23082e0c20bb082c3820b0ee8082e0c23b0380ec20f0e80e03b0c3831eeeeeee⟩

def LowPriceR14B96I59S7P105 : Quote := Quote.make 14 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR14B96I59S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 388 leaves
def LowPriceR14B96I60S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 65287 5000, Fr.frac 1 256, Fr.frac 248675921 268435456,
    0x28000e002e00e03bbba80303020b830380eee80b0c03a03b830380eeee802f02c0e00bb082c3082e0c20bb80e03b0c20b80b080eeee802e0c203bb038082ec30e0380ef082c0e0c3b80e082f0c383082eee83080ee082c0e0c20bbb0c20b80b082ec203b0c0e83082ee03830ec0b082e082c203bbb820b03830ee0380ec3082e02c20bbb0c20b820b080eec203b0c38302ee0c38302ec0b082e082c203bbb8203b0c38302ee0c38302ec0b082e082c203bbb02c20b9c207b0c3871ee79eeeeeeee⟩

def LowPriceR14B96I60S0P105 : Quote := Quote.make 14 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR14B96I60S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 332 leaves
def LowPriceR14B96I60S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 51159 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f0eea80003bb02c20c20bb8203b0820bc30e02c20bba00b8082ec0e03b02c2820b082ee038302ec20b082e082c20bbbbc32082c0bb082e0c3820b0ec20b820b082e082c2820b0ef0c832ec20cbba80082e80280eec3082e0c20bb0c23830ec20b082e082c23b830e03b0c3830eee0c20b8308ec20b082e082c23bb0c832c20b8320b08ec2820b0e0cb08ee80382e0282f082c30e82308ec20b0e80e0b0c836eeeee⟩

def LowPriceR14B96I60S10P105 : Quote := Quote.make 14 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR14B96I60S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 347 leaves
def LowPriceR14B96I60S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 1437 400, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec002ef002f2ea800802ee0c080ee02c082e0c20bbbb08302ec30e082c20bb80b082e082c203bb0c3830a0c3bc3202c3ba080ec302e0c20bb80e03b0c20b83082eec20b0e082c20bb0c832e082c23820b0ec320cbbbc202cb2082c382082f0ec3ba80f0c20b0c20b83082ee830c308e83082eec0e03b0c23830ee082c30e0bb0c3830ec20b820b082ee082c20b830ec20b0e0cbb08c832c820b2e8302382e0282f082c2832c3282309eeeee⟩

def LowPriceR14B96I60S11P105 : Quote := Quote.make 14 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR14B96I60S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 367 leaves
def LowPriceR14B96I60S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 11523 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xeec00b02ef032ea8002ec0b02820b08302eee00b83082ec0e00bb082c20b820b0830eee0c20b83082ec203b0c3830ee0380ec30e0c3bbbb0c382082f082ec2082c3b820b082e0c3830ec20cbb0820bc20ba0c3830ec320cb830e0c3b0c832ec20b0e082c3bbc20b20832cba80380ee02382f028082ec3082e0c20bb0382c30e0b820b082ee808e03b082c2308e823082eec30e0b082e082c20bb082c832e08c382c20bb082c832e8230382e08f0c82c282309eeeee⟩

def LowPriceR14B96I60S12P105 : Quote := Quote.make 14 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR14B96I60S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 487 leaves
def LowPriceR14B96I60S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 458 625, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc00bbb002f00b02eec032f02ea800ee020b823f082c203b0380b082ee802e020bb080ec203b0c383082ee80e03b082c3082e820b0380eeeec0b082e0830ec0e02c20bbb082c32830e082c20bb0c80b0eee02c20b820b082ec20b082e082c20c3bb820b082e0820bc20bb0c3830ec30e0c3b820b0c82eec20b082e0832c20bb082c0b820b082ee0c3832c20b820b082ec20b082e082c23bbb0832c0b8320cb0a0c832c20bbc20ba8082e082f0380ec20b0382e08c20bb820b0c2382ee0c0a0b82f0c20b830ec208f082e820b0382ec20b082e0c3b08c3832e823082e03b082c2832ec20b0e0cb082e82308e08f08c2836eeee⟩

def LowPriceR14B96I60S14P105 : Quote := Quote.make 14 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR14B96I60S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 283 leaves
def LowPriceR14B96I60S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 3787 400, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8000bc0b080b082ee00b830383082eec0e02c20bb0832e082c20b8203b0832ec32082cbbba800e020bb0c0a020bb83020b8082eec30e0c3b0c832e082c32820b082ef082c832e80b0380ee082c0e03bb082c20b820b0ec20b830e0cb082eee82082f028082ec20b0382e08c20bb0c82c23820b0ee8082e0c23b0380ec20f02e80e0b0c38309eeeeeee⟩

def LowPriceR14B96I60S7P105 : Quote := Quote.make 14 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR14B96I60S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 424 leaves
def LowPriceR14B96I61S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 17069 1250, Fr.frac 1 256, Fr.frac 15505543 16777216,
    0x28000e00e00e03bbba80303020b830380eee80b0c03a020bb80b020b83082eeee802f02c0e00bb082c3082e0c20bb80e03b0c20b820b0380eeee802e0203bb0383082ec302e02830ef080ec30e0c3b830e0c3b0c0b80b082eee83080ee082c0e0c20bbb0c20b80b082ec203b080ec0e0c3ba0c38302ec20b0c3a082c0e0c3bbb820b03830ee03830ec3082e082c203bbb02c20b820b080eec0e03b0c383082ee0c383082ec20b082e082c0e0c3bbb8203b0c38302ee0c38302ec0b082e082c203bbb082c20b9c0e1c7b0c38709ee79eeeeeeee⟩

def LowPriceR14B96I61S0P105 : Quote := Quote.make 14 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR14B96I61S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 367 leaves
def LowPriceR14B96I61S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 7233 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec002ef002f2ea800802ee0c080ee02c02e0c20bbbb08302ec30e082c20bb80b082e082c203bb0c3830a02c3bc30e082c3ba080ec302e0c20bb80e03b02c20b823082eec20b082e082c20bb0c832e082c20b820b082ec320cbbbc202cb0e082c3832082f0ec3ba80f0c20b0c20b83082ee830c308e83082eec0e03b0c20b830ee082c30e0bb082c3830ec320b8320b082ee082c20b830ec20b08e0cbb082c832c820b2e8302382e0282f082c2830ec23282309eeeee⟩

def LowPriceR14B96I61S11P105 : Quote := Quote.make 14 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR14B96I61S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 388 leaves
def LowPriceR14B96I61S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 22993 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xeec080b02ef00f2ea8002ec0b02820b08302eee00b8082ec0e00bb082c20b820b0830eee0c20b83082ec203b0c3830ee0380ec30e0c3bbbb0c382082f082ec32082c0bb820b082e0c3830ec320c3bb0c820bc20ba02c0b820b082ec30e0c3b820b08e0c3b0c3832ec20b082e082c23bbc20b20c832cba80380ee0382f028082ec3082e0c23b082c30e03b820b082ee80e0b082c2308e823082eec30e0b082e082c20bb082c38232e08c382c20bb082c832e8230382e08f0c82c3282309eeeee⟩

def LowPriceR14B96I61S12P105 : Quote := Quote.make 14 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR14B96I61S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 504 leaves
def LowPriceR14B96I61S14P105Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7193 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0xc00bbb0082f00b02eec080b2f02ea800ee023823f082c203b0380b082ee80e020bb080ec20b038302ee80e03b082c3082e820b0380eeeec0b082e0830ec30e02c20bbb082c30e830e082c20bb0c3820b02eee02c20b820b082ec20b082e080ec0e0c3bb820b082e0823c20bb0c3830ec30e0c3b820b0c382eec20b082e0c3830ec20cbb082c20b820b082ee0c3830ec320cb8320b082ec20b082e082c20bbbb080f0ec20b832082cb0a08c832c20bbc20cba808e082f0382c20b082e08c20bb8230382ee0c20b82f0c2380ec208f082e820b0382ec20b082e08c3b082c3832e823082e03b082c2832ec20b08e08cb082e82308e08f08c2836eeee⟩

def LowPriceR14B96I61S14P105 : Quote := Quote.make 14 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR14B96I61S14P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 298 leaves
def LowPriceR14B96I61S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 48941 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8003c0b080b082ee00b830383082eec0e02c20bb0832e082c20b8203b0832ec0b2082cbbba800e020bb0c0a020bb83020b8082eec30e0c3b0c832e082c32820b082ef082c8232e820b0c20b8308ee082c30e03bb082c20b820b08ec20b8230e0c3b082eee82082f00e8082ec20b0382e083c20bb0c82c23820b0ee8082e0c23b0c3830ec20f02e80e0b0c38309eeeeeee⟩

def LowPriceR14B96I61S7P105 : Quote := Quote.make 14 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR14B96I61S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
