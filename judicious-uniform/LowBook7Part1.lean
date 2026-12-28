module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 574 leaves
def LowPriceR6B205I128S10P107Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 776 625, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc20820c0bbc202cbba802f028080eec03b0c0b8203b0c383082eee0c20b80f0380eec302e0c20bb082c20c3b80e03b0c3830eee082c20b820b0380eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec20c3b80b082e082c20bb082c3820b082eec20b20832cb830e0c3b0c3830ee0c380b02ec30e0c3bb0c832c20b830e0c3b082ee082c20b820b082ec230e0c3b8230e0c3b0c3830eec30e0cb082e0c82c20bbb0c832c8320cb2ee83020b83082ee0c3082e808ef0c20b83082ec20f0382e0c20b830ef0c3830ec30e0c3b80e082f0c382ee83082e0c23b0c380ec30e0c3b820b082eec30e0c3b0c3832e0c82c20bb082c3820b0ee083c23820bc30e0cbb082c820b2e80e0b08c20b830ee08c23b08c3830ec30e820b086eeeee⟩

def LowPriceR6B205I128S10P107 : Quote := Quote.make 6 (Fr.frac 128 77) (Fr.frac 129 76) LowPriceR6B205I128S10P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 588 leaves
def LowPriceR6B205I128S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8907 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c0bbbc208202c3bc0cbba80e0380ef000ee80b0302e83020b8082eeec302e02c0e0c3bb080ec20c3b8302e082c20bb02c20b820b082eee038302ec0b082e082c203bb83082e0380ef082c30e0c3b82082f0c3830eeec203b03830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbb0830ec20b80b0e082c20bb0c832ec320cb820cb082e0c832c20bb0c832e0c82c20b820b08ec320cbb0c832ee820b082c3082e0c20bb820b0380eee0c308e808ef0380ec23082e0c23b820b0c380eec30e082f0c382e0c3830ef0c82c20b82308ee820b082e08c23b082c20b82308eec230e0c3b082e0c83c23b0c832e830e0b0c382e0c3b082c3282309eeeee⟩

def LowPriceR6B205I128S11P107 : Quote := Quote.make 6 (Fr.frac 128 77) (Fr.frac 129 76) LowPriceR6B205I128S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 582 leaves
def LowPriceR6B205I130S10P107Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 12543 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc20820c0bbc202cbba802f028080eec03b0c0b8203b0383082eee0c0b830380eec30e0c20bb082c203b8203b0c3830eee02c20b820b0380eec30e0c3b0c383082ee0c3830ec308e0c3bbbb0830ec20c3b80b082e082c20bb082c0b820b082eec20b20c832cb830e0c3b0c3830ee0c380b082ec30e082c3bb0c830ec20b830e0c3b082ee082c20b820b082ec20b0e082c3b820b082e0c3b0c3830eec30e0c3b082e0c832c20bbb0c832c8320cb2ee83020b8082ee0308e808ef0c20b83082ec20b0382e0c2830ef0c3830ec30e0c3b830e0b0c382ee83082e0c23b0c380ec30a0c3b820b082eec30e0c3b0c3832e0c382c20bb082c23820b0ee082c23820bc30e0cbb0c82c820b2e80e0b08c20b830ee08c23b082c3830ec30e820b086eeeee⟩

def LowPriceR6B205I130S10P107 : Quote := Quote.make 6 (Fr.frac 26 15) (Fr.frac 131 74) LowPriceR6B205I130S10P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 586 leaves
def LowPriceR6B205I130S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 8909 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c0bbbc208202c0bbc20cbba820380ef000ee830302e8300b8082eeec02e02c20c3bb082c20c3b8302e082c20bb02c20b820b0832eee03830ec3082e082c203bb83082e0280ef082c30e0c3b820b0c3830eeec203b03830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c3830eee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0cbbbb0830ec20b820b02e082c20bb0c832ec320cb8320cb082e0c3832c20bb0c832e0c832c20b820b082ec320cbb0c832ee820b082c3082e0c20bb8230380eee0c308e808ef0380ec2303a0c23b820b0c380eec30e0b0c382e0c2830ef0c382c20b820b08ee820b082e08c23b082c20b82308eec20b0e0c3b0c82e0c83c23b0c832e80e0b0c382e0c3b082c3282309eeeee⟩

def LowPriceR6B205I130S11P107 : Quote := Quote.make 6 (Fr.frac 26 15) (Fr.frac 131 74) LowPriceR6B205I130S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 503 leaves
def LowPriceR6B205I135S6P111Tree : PriceTree :=
  ⟨Fr.frac 786381 1000000000, Fr.frac 14283 5000, Fr.frac 7527597 268435456, Fr.nat 0,
    0xc00bbba8000bb00ec2080ef0c38202f082ee802e0c0e03bb0383082ec20b082e0830ec20bb80b0380ee082c30e0c3bb0c3830ec20b830e082c3b082eeee803b00e8080eec20b0c0b83082ee0380ec0b082e082c0e03bbb080ec30e0c20bb80e0c3b0c20b83082eec20b0e082c3b082e082c3820b0ec20bb830e0c3b0c20b83082ee0c3830ec3082e0c20bbb082c3820b0ec20b820b0e08c3b082eee830380ee02c02e023bb082c20b03830ee80e0b0c30e83082eec30e0c3b0c20b830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee820b0c20b8308ee082c30e0bb082c30e820b082ec30e0c3b082e82308e0c3b082c3283086eeeeeee⟩

def LowPriceR6B205I135S6P111 : Quote := Quote.make 6 (Fr.frac 27 14) (Fr.frac 136 69) LowPriceR6B205I135S6P111Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 515 leaves
def LowPriceR6B301I185S10P108Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 307 250, Fr.frac 18216795 134217728, Fr.nat 0,
    0xb000bbc20820c0bbc202cbba802f00e8080eec03b0c0b8203b038302eee0c20b803a0c20bbc30e0c20bb082c20b8203b0c3830eee02c20b820b082ec0e0c3b0c3830ee0c3830ec30e0c3bbbb080ec20cb8302e082c20bb02c3820b02eec20b2082cb820c3b0830ee0c3830ec30e0c3bb082c20b820cb082ee0c3830ec30e0c3b830e0c3b0c3832ec320b082e082c23bb0c832c8320b2ee83020b83082ee0c3082e808ef0c20b83082ec30a0c23b0c382c30e0c3ba0c3830ec20b0a0c3bb83082e0c23b0382c30e0c3b820b082eec30e0cb082e082c20bb082c38230ee0c82c32820b082ef082c820b2e80e0b08c23830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR6B301I185S10P108 : Quote := Quote.make 6 (Fr.frac 185 116) (Fr.frac 186 115) LowPriceR6B301I185S10P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 528 leaves
def LowPriceR6B301I185S11P108Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 4451 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xbb0202c20c3bbc208202c3bc0cbba80e03808ef0300ee80b0203b8300b83082eeec302e02c20c3bb082c20c3b830e02c20bb02c0b820b082eee03830ec3082e082c20bb80a03b082c0e03ba0380ec303a0c20bbbc20b080ee03830ec30e0c3bb0830ec20b830e0c3b0c832ee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c832e0c382c20bbbb0832c20b830e082c3b0832ec20cb820b082e082c20bb0c832e082c23820b0ec320bb0c832ee820b082c3082e0c20bb820b0380eee08c308e808ef0380ec308e0c3b820b0c382ec20b0a0c3b082c20ba0c382c320bb820b082e0c23b082c20b8230eec30e0cb082e08c832f0c832e80e0b0c82e0c3b082c20b82309eeeee⟩

def LowPriceR6B301I185S11P108 : Quote := Quote.make 6 (Fr.frac 185 116) (Fr.frac 186 115) LowPriceR6B301I185S11P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 428 leaves
def LowPriceR6B301I193S10P110Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 12849 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bbc2080f02ec202cbba802f028080eec0b00b80b0830eee0383082ec0e0c3b0c20b820b082ee0c0b83082ec20b080ee082c0e03bbbb082c20cb830e02c20bb0c3820b02eec320832f0e820b082e0830ec320c3bb082c20b820b082ee0c3830ec30e0c3b830e0c3b0c82ec20b082e082c23bb0c832c8320cb2ee800b8082ee0c08e03bb020b8082ec3082e0280ef082c20b820b082ee83082e03b082c30a0b820b082eec20b082e082c20bb082c38230ee08c3820bc30e0cbb082c820b2e80e0b0c23830ee0c23b08c3830ec30e820b086eeeee⟩

def LowPriceR6B301I193S10P110 : Quote := Quote.make 6 (Fr.frac 193 108) (Fr.frac 194 107) LowPriceR6B301I193S10P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 442 leaves
def LowPriceR6B301I193S9P110Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 16787 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0xbc0302ec202c3bba8300ec080ee080ec3080ee02c0e0c0bbbb0c20b8203b0c380b082eec30e0c820b0ef0832e83082e02c20bb082c20b80e0c3b0c830eee082c0e0c3b8203b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb082c3820b0ec20b820b0e082c3b082eee8080ee00e03bb082c2082f0c20b83082ee820b082c0a0b820b082eec0e03b0c3830ee082c30e0bb0c3830ec30e0cb830e0b082ee082c20b830a0c3bc20b082e082c23bb082c3820b0ec20b830e0cb0ee80e0b0c20b8308ee08c0e0bb082c20b820b082ec3208f0e830e0b0c3831eeeeee⟩

def LowPriceR6B301I193S9P110 : Quote := Quote.make 6 (Fr.frac 193 108) (Fr.frac 194 107) LowPriceR6B301I193S9P110Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 251 leaves
def LowPriceR6B301I196S9P118Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 3671 2000, Fr.frac 383805 4194304, Fr.nat 0,
    0x3c00ec202c3bba802c02e02c0e0c20bbb00b80b080eec320832f02e8203b0c38302ee0c3830ec20b082e082c20bbb0c832c3830e0c3b0eee802e020bb0c30380ee820b00e8308eec308e0c3b082c20b8230ee0c3830ec30e0c3bb0c832c38320b0ee820b0c380ee0c23b082c30e8308ec20b0e830e0b0c2831eeeeee⟩

def LowPriceR6B301I196S9P118 : Quote := Quote.make 6 (Fr.frac 28 15) (Fr.frac 197 104) LowPriceR6B301I196S9P118Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 644 leaves
def LowPriceR6B301I199S5P109Tree : PriceTree :=
  ⟨Fr.frac 178723 500000000, Fr.frac 15119 5000, Fr.frac 5075105 268435456, Fr.nat 0,
    0xbbba8003b02c02f0c3803b0832ee80e0c203bb038302ec20b0c3a0380ec320cbb83082e02c0e03bb0c383082ec32082cb83082e02c20bb082c820b2eeee803b028082ec0b038302ee080ec3082e02c203bbb082c30e0c3b80e03b0c20b83082eec20b082e082c20bb082c820b2e082c20b820b082ec20b2082cbb830e0c3b0c20b80b082ee0c3830ec20b082e082c20bbb082c20b820b082ec20b2082cb820b082e082c20bb082c820b2eee80380ee0c02e020bbb082c20b03830ee8203b0c30e80b082eec302e0c20bb082c20b820b082ee0c20b83082ec20b082e082c20bbb082c20b820b082ec20b2082cb820b082e082c20bb082c820b2ee80e03b082c20b820b082ee0380ec23082e0c23bb0380ec20f082e80e0b0c3830eec20b082e083c20bb082c3830ee820b0380ee08c23b0c3830ec0f0e80e0b0c3836eeeeeee⟩

def LowPriceR6B301I199S5P109 : Quote := Quote.make 6 (Fr.frac 199 102) (Fr.frac 200 101) LowPriceR6B301I199S5P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1332 leaves
def LowPriceR6B301I200S3P105Tree : PriceTree :=
  ⟨Fr.frac 18463 250000000, Fr.frac 16229 5000, Fr.frac 1153429 134217728, Fr.nat 0,
    0x3bba8003b02c02f0380b03830eee80e00bb080ec0b03c20ba080ec3082e02c20bbb83082e0c203bb038302ec20b082e080ec320cbb83082e02c20bb03830ec320cb830e0c3b0c832eeeee803b02802ec30380ee082c302e0c20bbb02c0e0c3b820b0c0b83082eec20b0380ee082c30e0c3bb0c0b83082ec0b2082cb83082e0c20bb082c820b2ee080ec30e0c3b80e03b0c3830eec0b082e082c20bb082c820b2e082c20b820b082ec20b2082cbbb80e03b0c20b80b082ee0c3830ec20b080ee082c0e03bbb03830ec30e0c20bb830e0c3b0c20b83082eec20b082e082c20bb082c820b2e082c20b820b082ec20b2082cbb830e0c3b0c20b83082ee0c3830ec20b082e082c20bbb082c20b820b082ec20b2082cb820b082e082c20bb082c820b2eeee8080ee0c02e020bbb082c0b0380ee820b0c30e83082eec302e0c20bb082c30e0c3b8203b0c3830eee0c20b820b082ec0e03b0c3830ee0c3830ec30e0c3bbb0c38302ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b082e082c20bb082c820b2e082c20b820b082ec20b2082cbb83082e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb082c20b820b082ec20b2082cb820b082e082c20bb082c820b2eee80e03b082c20b820b0380eee0380ec20b0380ee082c0e03bbb0c0e83082ec30e0c3b0c383082ee83082e0c20bb082c3082e820b02830eeec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbb082c20b820b082ec20b2082cb820b082e082c20bb082c3820b0eee80b082e0c20bb082c30e0c3b820b0380eee0c20b830ec20b082e08c23bb0c2830ec20b082e830e0c3b0c2830eec20b082e082c20bb082c3820b0ee830e0c3b0c3830ee082c20bb0c2830ec20b0e830e0b0c2831eeeeeeeee⟩

def LowPriceR6B301I200S3P105 : Quote := Quote.make 6 (Fr.frac 200 101) (Fr.frac 201 100) LowPriceR6B301I200S3P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 460 leaves
def LowPriceR6B385I236S10P109Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2463 2000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xb000bbc2020c0bbc202cbba802f028080eec03b0c0b820b038302eee0c0b803a020bbc0e0c0bb02c20b820b080eee0c20b820b082ec203b0c3830ee0382c30e0c3bbbb080ec20cb830e082c20bb0c3820b0eec0b2082cb820b082e0c3830ec320c3bb082c0b820b082ee0c3830ec30e0cb830e0c3b0c82ec20b08e082c3bb0832c820b2ee83020b83082ee0c3082e808ef0c20b83082ec30a0c3b082c0e0ba0380ec30a0c3bb83082e0c23b0382c30e0b820b082eec20b082e082c20bb082c3830ee0c82c32820b08ef082c8232e80e0b08c23830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR6B385I236S10P109 : Quote := Quote.make 6 (Fr.frac 236 149) (Fr.frac 237 148) LowPriceR6B385I236S10P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 459 leaves
def LowPriceR6B385I236S11P109Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 559 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b0202c20c3bbc20820c3bc0cbba80e03808ef000ee80b0203b83038082eeec02e02c20c3bb082c203b830e02c20bb0c3820b082eee03830ec302e02c20bb8203b082c20ba0380ec30a0c3bbc20b082e082c20c3bb082c20b820cb082ee0380ec30e0c3b820b082ec320cb082e082c20bbbb082c20b830e02c3b082ec20cb820b0e082c3b0c832e082c38230ec320bb0c832ee820b082c3082e0c23b8230380eee0c308e808ef082c30e0c3b820b0382ec30a0c3b082c23a0c382c20bb820b082e0c23b082c20b8230eec30e0cb082e0c832f0c82e80e0b0c82e0c3b082c0b82309eeeee⟩

def LowPriceR6B385I236S11P109 : Quote := Quote.make 6 (Fr.frac 236 149) (Fr.frac 237 148) LowPriceR6B385I236S11P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 799 leaves
def LowPriceR6B385I246S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 12177 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xb0003bbc20802f030eec202cbba802f0280802eec03b0c203b8203b0c0b80b080eeee0c203b80f038302eec3082e02c203bb080ec30e0c0bb830e0c0bb02c20b820b082eee082c0e0c3b820b0c3830eec3082e0c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbbb08302ec3202c3b820b082e03830ec30e0c3bb082c20b8320c3b082eec320c832f0e8302e082c20bb082c0b820b082ee082c20b820b082ec20b082e082c20bbb0c3820b0ec320cb820b0e082c3b0c832ee082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eec20b0e082c3b0c832e08c3830ec20bbb082c820b2c8320cb2ee83020b83082ee0c3082e03bb0c0a03b830380eec0e03b0c3830ee082c30e823082ef08c20b8308ec20b082e082c20bb830e0c3b0c3830eee83082e0c20bb0c23830ec20b0c3a0c23b80e0b0c382eec20b082e082c23b082c3830ee0c3830ec30e0cbb0c832c20b820b08ee082c20b8320bc230e0cbb0c832c820b2e830e03b082c20b830ee08c23b082c23830ec230e820b086eeeee⟩

def LowPriceR6B385I246S10P105 : Quote := Quote.make 6 (Fr.frac 246 139) (Fr.frac 247 138) LowPriceR6B385I246S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 932 leaves
def LowPriceR6B385I255S4P107Tree : PriceTree :=
  ⟨Fr.frac 6499 40000000, Fr.frac 783 250, Fr.frac 1710815 134217728, Fr.nat 0,
    0x3bba8003b02c02f0380b0830eee80e020bb0380ec0b03c0ba080ec30e02c3bb83082e0c0e03bb038302ec20b02e082c20bb83082e0c20bb082c20b8320c3b082eeeee803b028082ec30380ee080ec3082e0c20bbb082c30e0c3b8203b0c0b83082eec20b080ee082c0e03bb0c3830ec20b830e0c3b082ee082c30e0c3b8203b0c3830eec30e0c3b082e0c3830ec20bbb80e0c3b0c20b820b082ee0c3830ec20b082e082c0e03bbb0380ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082eeee8080ee0c02e020bbb082c20b0380ee820b0c30e83082eec3082e0c20bb082c0e0c3b820b0c3830eee0c20b820b082ec0e03b0c3830ee03830ec30e0c3bbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082eee80e03b082c20b820b082ee0380ec20b082e08c20bbb0c2830ec30e0c3b0c3830ee8302e0c23b082c30e820b082eec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b830e0c3b082ee830e0c3b082c20b820b082ee0c382c308e0c3bb082c30e820b082ec30e0c3b082e823082e0c3b082c32823086eeeeeeee⟩

def LowPriceR6B385I255S4P107 : Quote := Quote.make 6 (Fr.frac 51 26) (Fr.frac 256 129) LowPriceR6B385I255S4P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
