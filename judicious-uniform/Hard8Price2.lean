module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 489 leaves
def LowPriceR7B301I193S10P107Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 3433 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbbc200f02ec202cbba830802ec300b83080eee03802ec203b0c20b820b080eee0c383082ec20b03830ee082c30e0c3bbbb080ec20c3b8302e082c20bb082c0b820b082eec320c832f0e8203b0c3830ee0c3830ec30e02c0bbb0c830ec20b830e0c3b082ee0c383082ec20b082e082c23b830e0c3b08c3830eec30e0c3b082e0c3832c20bbb02c820b2c82320cb2ee80380ee00e808ef0280ec3082e0c20bb082c30e0c3b820b0382ee80e03b082c20f082e820b082eec30e0c3b0c3830ee0c382c320bb0c82c20b820b08ee082c20b830ec230e0cbb0c82c820b2e80e0b0c20b830ee0c23b082c2830ec230e820b086eeeee⟩

def LowPriceR7B301I193S10P107 : Quote := Quote.make 7 (Fr.frac 193 108) (Fr.frac 194 107) LowPriceR7B301I193S10P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 505 leaves
def LowPriceR7B301I193S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6073 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb020c203bbc20802f02ec20cbba802f00e800e8082eec0e0c20bb02c203b80e0c0bb02c0b820b082eee082c0e0c20bb80e03b0c20b80b082eec20b082e082c0e0c3bb03830ec30e0c3b830e0c3b0c3830eee0380ec30e0c3b80e03b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec20b820b02e082c20bb0c80b2ec2082f28320c3b082e0c3830ec20bb082c3820b0ee0c3830ec20b8320b082ec20b0e0cbb082c820b2ee8300e03b83082ee008e80ef082c3082e820b0382ec20b0382e083c20bb0c382c20b820b08ee823082e0c23b082c30e82308eec20b08e08c3b0c82e0c82c23b0c832e80e0b0c382e0c3b082c3282309eeeee⟩

def LowPriceR7B301I193S11P107 : Quote := Quote.make 7 (Fr.frac 193 108) (Fr.frac 194 107) LowPriceR7B301I193S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 394 leaves
def LowPriceR7B301I194S10P109Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 17553 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc200b02ec202cbba83002ec30383080eee080ec20b0c0b83082ee0380ec20b082e082c20bbbb082c0f0e830e02c20bb02c3820b082eec3203c3b0e820b082e080ec0e0c3bb082c20b8320cb082ee03830ec30e0c3b830e0c3b0c3830eec320cb082e0c82c20bbb0c832c8320cb2ee8080ee00e808ef0280ec30e0c3b082c20b820b082ee80e03b082c308e820b082eec0e0b0c82e082c20bb082c20b820b0ee08c23830ec30e0cbb0c82c820b2e820b0c2380ee0c23b08c2830ec30e820b086eeeee⟩

def LowPriceR7B301I194S10P109 : Quote := Quote.make 7 (Fr.frac 194 107) (Fr.frac 195 106) LowPriceR7B301I194S10P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 227 leaves
def LowPriceR7B301I198S8P118Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 31413 10000, Fr.frac 8280361 134217728, Fr.nat 0,
    0xc0c3bba8000bb080ec20c3b0832e8080ee02c0e0c3bb0c3830ec0f2820b082e082c20bb0c832eee803b00e8082ec20b0c20b83082ee082c3082e0c3bb082c20b820b082ec320cb820b08e08c3b0c82ee83082e0c20bb082c30e83082ec30e0c3b082e8308e03b082c32823086eeeeee⟩

def LowPriceR7B301I198S8P118 : Quote := Quote.make 7 (Fr.frac 198 103) (Fr.frac 199 102) LowPriceR7B301I198S8P118Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 753 leaves
def LowPriceR7B301I199S5P106Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 39951 10000, Fr.frac 5075105 268435456, Fr.nat 0,
    0xbbba800b02c03b0c0b8203b0832ee80e020bb03802ec302e0283082ef082c3820cb0ee83080ee02c0e0c3bb0c20b80b082ec20b0a082c3b820b0380ee082c30e0c3bb0832c38320cb0eeeee80b0802ec30380ee082c3082e0c20bbb082c302e0c20bb80e03b0c20b83082eec0e03b0c3830ee0380ec30e0c3bb0c832c38320cb0ee03830ec30e0c3b830e0c3b0c3830eec320cb0e0c832c3bb80e0c3b082c20b820b082ee0c3830ec20b082e082c20bbb0c3830ec30e0c3b830e0c3b0c3830eec320cb0e0c832c3b830e0c3b0c3830ee0c3830ec30e0c3bb082c3820b0eeee8080ee0c0e03bb082c0b0380ee820b0c0e83082eec30e0c20bb082c20b820b082ee0c20b83082ec20b082e082c20bbb0c3830ec30e0cb830e03b0c832ec20b0e082c3b80e03b0c82e082c20bb082c3820b0eee820b0c20b83082ee082c3082e0c23bb0280ec20b082e80e0b0c2830eec20b082e082c20bb082c3820b0ee820b0c380ee08c20bb0c2830ec20b0e80e0b0c2831eeeeeeee⟩

def LowPriceR7B301I199S5P106 : Quote := Quote.make 7 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR7B301I199S5P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 504 leaves
def LowPriceR7B301I199S6P109Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 19029 5000, Fr.frac 7527597 268435456, Fr.nat 0,
    0xbbba8003b02c03b0c38203b082ee80e0c203bb0383082ec30e02830ef0c832e830380ee082c0e0c0bbb0c380b082ec320cb820b082e082c20bb0c832eeee80b028082ec0b038302ee080ec3082e0c20bbb080ec3082e0c20bb80e03b0c20b83082eec20b082e082c20bb0c832e082c20b820b082ec320cbb80e0c3b0c20b83082ee0c3830ec3082e0c20bbb082c20b820b082ec320cb820b0e082c3b0c82eee8080ee0c0e03bb082c20b080ee820b0c0e83082eec30e0c3b0c20b8308ee0c3830ec30e0c3bb082c3830ec20b830e0c3b082ee820b0c3830ee082c30e0bb082c30e820b082ec30e0c3b082e8308e0c3b082c32823086eeeeeee⟩

def LowPriceR7B301I199S6P109 : Quote := Quote.make 7 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR7B301I199S6P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1240 leaves
def LowPriceR7B301I200S3P104Tree : PriceTree :=
  ⟨Fr.frac 18463 250000000, Fr.frac 43537 10000, Fr.frac 1153429 134217728, Fr.nat 0,
    0x3bba8030c0b0380b038302eee8203b080ec0e080ef02c20b80e0c3b0c830eee802e0c20bb038302ec203b082c3a0380ec320cbb83082e0c203bb0c38302ec20b2082cb83082e0c20bb082c820b0eeeeee80b080ec3080ee02c0e0c0bbb0c0e03b820b038302eec20b0380ee082c0e0c3bb0c20b83082ec20b0e082c3b820b082e082c20bb082c3820b0eee082c30e0c3b80e03b0c3830eec20b082e082c20bb082c3820b0ee082c20b820b082ec20b0e082c3bbb820b0c20b83082ee0380ec3082e02c20bbb0380ec302e0c20bb80e03b0c20b83082eec20b082e082c20bb082c3820b0ee082c20b820b082ec20b0e082c3bb830e0c3b0c20b83082ee0c3830ec3082e0c20bbb082c20b820b082ec20b0e082c3b820b082e082c20bb082c820b2eeee8082e00e03bb0c3082e820b00e83082eec30e0c3b082c203b820b0380eee0c0b83082ec20b03830ee080ec30e0c3bbb0c3830ec3082e0c20bb830e0c3b0c20b83082eec20b082e082c20bb082c820b2e082c20b820b082ec20b2082cbb830e0c3b082c20b820b082ee0c383082ec20b082e082c20bbb082c20b820b082ec20b2082cb820b082e082c20bb082c820b2eee820b0c20b80b082ee0380ec20b082e082c20bbb02830ec0e0c3b0c3830ee830e0c0bb082c30e820b082eec3082e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb082c20b820b082ec20b2082cb820b082e082c20bb082c3820b0eee83082e0c20bb082c20b820b082ee0c20b830ec20b082e08c23bb0c2830ec20b082e830e0c3b0c2830eec20b082e082c20bb082c3820b0ee80e03b0c3830ee08c20bb0c2830ec20b0e830e0b0c2831eeeeeeeee⟩

def LowPriceR7B301I200S3P104 : Quote := Quote.make 7 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR7B301I200S3P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 979 leaves
def LowPriceR7B301I200S4P105Tree : PriceTree :=
  ⟨Fr.frac 6499 40000000, Fr.frac 8471 2000, Fr.frac 1710815 134217728, Fr.nat 0,
    0x3bba800b0c03b0380b0830eee8200bb080ec0e0280ef082c20b80e0c3b0832ee8082e0c203bb0c0b83082ec20b0ca03830ec20bb83080ee082c0e03bb0c3830ec20b830e0c3b0c832eeeee80b080ec3080ee02c0e0c20bbb02c0e0c3b820b0c20b83082eec20b03830ee082c30e0c3bb082c20b820b082ec320cb820b082e082c20bb0c832ee080ec30e0c20bb80e03b0c20b83082eec20b082e082c20bb0c832e082c20b820b082ec320cbbb80e03b0c20b83082ee03830ec20b082e082c203bbb03830ec3082e0c20bb830e0c3b0c20b83082eec20b082e082c20bb0c832e082c20b820b0ec320cbb830e0c3b0c20b830ee0c3830ec30e0c3bb082c3820b0ec320b820b0e08c3b082eeee8082e00e03bb02c3082e820b0c0e83082eec30e0c3b082c0e03b820b0380eee0c20b83082ec20b0c3830ee082c30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082eee820b0c20b83082ee080ec3082e08c20bbb02830ec0e03b0c3830ee830e0c3b082c30e820b082eec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee830e0c3b082c20b823082ee0382c308e03bb082c30e820b082ec30e0c3b082e823082e0c3b082c32823086eeeeeeee⟩

def LowPriceR7B301I200S4P105 : Quote := Quote.make 7 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR7B301I200S4P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 468 leaves
def LowPriceR7B385I241S10P107Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 1679 1000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xbbc200f02ec202cbba830802ec0b00b80b0830eee0383082ec0e03b0c20b820b080eee0c0b83082ec20b0c3830ee082c30e0c3bbbb080ec20c3b8302e082c20bb02c0b820b082eec320c832f0e8203b0c3830ee0c3830ec30e0c3bb0c830ec20b830e0c3b082ee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c832c20bbb0c832c8320cb2ee80380ee00e808ef03802ec3082e0280ef082c30e0c3b820b082ee80e03b082c30a03b820b082eec30e0c3b0c3832e082c20bb082c20b820b0ee082c23820bc30e0cbb0c82c820b2e80e0b0c20b830ee0c23b08c3830ec30e820b086eeeee⟩

def LowPriceR7B385I241S10P107 : Quote := Quote.make 7 (Fr.frac 241 144) (Fr.frac 22 13) LowPriceR7B385I241S10P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 492 leaves
def LowPriceR7B385I241S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 12067 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b020c203bbc20802f02ec0cbba8082f00e800e8080eeec0e0c203bb02c203b80e0c20bb02c0b820b082eee082c30e0c20bb80e082f02c20b820b082eec20b082e080ec30e0c3bb0830ec30e0c3b830e0c3b0c3830eee0380ec30e0c3b80e03b0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbb0830ec20b80b02e082c20bb0c832ec20f2820cb082e0c830ec20bb0c8232e0c832c20b820b082ec320cbb0c832ee830c0e03b830382ee008e808ef082c30a03b820b0382ec20b0382e0c2830ef082c20b820b08ee820b082e0c23b082c20b82308eec20b0e0c3b0c82e0c83c23b0c832e80e0b0c382e0c3b082c3282309eeeee⟩

def LowPriceR7B385I241S11P107 : Quote := Quote.make 7 (Fr.frac 241 144) (Fr.frac 22 13) LowPriceR7B385I241S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 353 leaves
def LowPriceR7B385I244S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 17417 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc20302ec202cbba830802ec30383080eee0380ec20b0c383082ee0380ec0b082e082c20bbbb082c20b80e0c0bb0c3820b02eec320832f0e820b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb0c832c8320cb2ee8080ee00e808ef0380ec30e082f082c20b823082ee80e03b082c20b823082eec20b082e082c20bb082c38230ee08c3820bc30e0cbb082c820b2e820b0c2380ee0c23b08c3830ec30e820b086eeeee⟩

def LowPriceR7B385I244S10P110 : Quote := Quote.make 7 (Fr.frac 244 141) (Fr.frac 7 4) LowPriceR7B385I244S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 363 leaves
def LowPriceR7B385I244S11P110Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6211 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb020c03bbc2080f02ec0cbba802f00e8028082eec20c0bb02c20b8203b0c380b02eee02c203b82082f0c3830eec302e02c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbb082c20b830e082c3b0832ec20f2820b082e082c20bb0c832e082c20b820b0ec320cbb0c832ee83020b8082ee00e80ef082c20b823082ec20b082e082f082c20b830ee83082e0c3b082c20b8230eec230e0cb082e083c23b0c832e820b082e0c3b082c3282309eeeee⟩

def LowPriceR7B385I244S11P110 : Quote := Quote.make 7 (Fr.frac 244 141) (Fr.frac 7 4) LowPriceR7B385I244S11P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 396 leaves
def LowPriceR7B385I248S10P109Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 3493 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3bc200f02ec202cbba83002ec30383080eee0380ec20b0c0b83082ee0380ec20b082e082c20bbbb082c20cb830e02c20bb02c3820b082eec320832f0e820b082e080ec30e0c3bb082c20b8320cb082ee03830ec30e0c3b830e0c3b0c3830eec320cb082e0c82c20bbb0c832c8320cb2ee8080ee00e808ef0280ec30e0c3b082c20b820b082ee80e03b082c308e820b082eec0e0b0c82e082c20bb082c20b820b0ee08c23830ec30e0cbb0c82c820b2e820b0c2380ee0c23b08c2830ec30e820b086eeeee⟩

def LowPriceR7B385I248S10P109 : Quote := Quote.make 7 (Fr.frac 248 137) (Fr.frac 249 136) LowPriceR7B385I248S10P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 413 leaves
def LowPriceR7B385I248S11P109Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6163 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xb020c203bbc20802f02ec20cbba802f00e8028082eec20c0bb02c20b820c3b0c380b082eee02c0e0c3b8203b0c0b83082eec3082e082c20bb082c20b8203b0c3830eee082c20b820b082ec30e0c3b0c3830ee0382c20bbbb0832c20b80b0e082c20bb0c832ec202f2820b082e082c20bb02c8232e082c20b820b082ec320cbb082c8232ee83020b8082ee00e80ef082c308e820b082ec20b082e0c23b082c20b82308ee83082e0c3b082c30e82308eec20b0e0c3b0c82e0c82c23b0c832e820b0c382e0c3b082c3282309eeeee⟩

def LowPriceR7B385I248S11P109 : Quote := Quote.make 7 (Fr.frac 248 137) (Fr.frac 249 136) LowPriceR7B385I248S11P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 298 leaves
def LowPriceR7B385I254S7P114Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 1413 400, Fr.frac 11165237 268435456, Fr.nat 0,
    0xbbba8003b02c20c0bb0c80b0ee802e0c203bb0383082ec2082f0e80b082e082c203bb082c3820b0eeee80b028082ec0b038302ee080ec3082e0c20bbb082c30e0c3b8203b0c3830eec20b0e082c3b80e03b0c3830ee082c320bb082c3820b0eee8080ee0c0e03bb082c3082e820b0282ec20b082e082c20bb082c3820b0ee820b082e0c23b0c2830ec20b0e820b086eeeeee⟩

def LowPriceR7B385I254S7P114 : Quote := Quote.make 7 (Fr.frac 254 131) (Fr.frac 51 26) LowPriceR7B385I254S7P114Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 534 leaves
def LowPriceR7B385I255S5P109Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 20521 5000, Fr.frac 5075105 268435456, Fr.nat 0,
    0x3bba800b0c03b0380b0832ee80e00bb080ec0e080ef0c820b0ee802e0c20bb038302ec32082cb83082e0c20bb082c820b2eeee80b080ec30380ee02c0e0c20bbb02c0e03b820b0c3830eec3082e082c20bb082c820b2e082c20b820b082ec20b2082cbb8203b0c3830ee0380ec3082e0c20bbb082c20b820b082ec20b2082cb820b082e082c20bb082c820b2eee8082e00e03bb02c3082e820b0c0e83082eec30e0c3b0c20b83082ee0c3830ec3082e02c20bbb082c20b820b082ec20b2082cb820b082e082c20bb082c820b2ee820b0c20b83082ee082c3082e0c3bb082c23082e820b0282ec20b082e082c20bb08c3830ee820b082e08c23b0c2830ec0b0e820b0c2831eeeeeeee⟩

def LowPriceR7B385I255S5P109 : Quote := Quote.make 7 (Fr.frac 51 26) (Fr.frac 256 129) LowPriceR7B385I255S5P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1387 leaves
def LowPriceR7B385I256S2P104Tree : PriceTree :=
  ⟨Fr.frac 33569 1000000000, Fr.frac 44481 10000, Fr.frac 1555281 268435456, Fr.nat 0,
    0x3bba80300b0383080eee8203b082c0e082f0c20b8203b0c3830eee80e00bb0380ec20b02c0ba082c30a0c3bb802e0c20bb0380ec30e02c0bb80e0c3b082c20b820b082eeeeee80b080ec082e0c0e03bb0c203b830380eec3082e0c0e03bb0c38302ec20b082e082c20bb83082e0c20bb082c20b820b082eee082c0e03b820b03830eec3082e0c20bb082c20b820b082ee0c20b820b082ec20b082e0832c20bbbb820b0c3830ee080ec3082e0c20bbb082c30e0c3b820b0c3830eec20b082e082c20bb0c832c20b8320cb082ee082c20b820b082ec320cb082e0c832c20bbb80e03b0c3830ee0380ec3082e0c20bbb082c20b820b082ec320b082e082c20bb820b082e082c20bb082c20b820b082eeeee8082e00e03bb0c3082e820b0283082eec0e0c3b0c20b820b082ee0c38302ec20b0380ee082c30e0c3bbb03830ec3082e0c20bb830e0c3b0c20b83082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb830e0c3b02c20b820b082ee0c38302ec20b082e082c20bbb082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eeee820b0c20b83082ee0380ec20b080ee082c0e03bbb0280ec0e03b0c3830ee830e0c0bb082c30e820b080eeec3082e02c20bb082c20b820b080eee082c20b820b082ec20b03830ee0380ec30e0c3bbb082c0e0c3b830e0c3b0c3830eec320cb082e0c832c20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c830ec20b830e0c3b082eee83082e0c20bb082c0e03b820b0c3830eee0c20b8308ec20b0c380ee082c0e0bbb0c283082ec30e0c3b0c3830ee83082e0c20bb082c30e820b082eec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee83082e0c23b082c20b820b082ee0c380ec23082e0c3bb082c30e820b082ec30e0c3b0832e820b082e0c3b082c32823086eeeeeeeee⟩

def LowPriceR7B385I256S2P104 : Quote := Quote.make 7 (Fr.frac 256 129) (Fr.frac 257 128) LowPriceR7B385I256S2P104Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 31 leaves
def LowPriceR7B46I27S11P200Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 2457 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xba800b082e80f0c32823086eeee⟩

def LowPriceR7B46I27S11P200 : Quote := Quote.make 7 (Fr.frac 27 19) (Fr.frac 14 9) LowPriceR7B46I27S11P200Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
