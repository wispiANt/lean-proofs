module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 208 leaves
def LowPriceR15B96I57S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 47901 5000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8003c3080b02ee00b830380eec20c3b082e02c20b820b082ec320cbbba80203b020b8082ec20b082e0c2830ef0c832e83082e0c20bb0c3832c20b820b08eee8082f0380ec3082e0280ef082c3820b0ee802e0282f0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR15B96I57S7P106 : Quote := Quote.make 15 (Fr.frac 19 13) (Fr.frac 29 19) LowPriceR15B96I57S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 273 leaves
def LowPriceR15B96I58S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 134023 10000, Fr.frac 1 256, Fr.frac 248496387 268435456,
    0xe00e0203bbba80030380ee83020b830380eeee802f02c2082f0c0e03b820b0c38302eee80e0203bb0380ec20b0c20ba080ec303a0c20bbb83082e02c0e0c0bbb0383082ec20b0380ee080ec30e0c20bbb80b080ee080ec30e0c20bbb0c383082ec20b080ee080ec30e0c20bbb820b080ee03830ec302e02c20bbb0c39c20b080ee79eeeeeeee⟩

def LowPriceR15B96I58S0P106 : Quote := Quote.make 15 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR15B96I58S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 252 leaves
def LowPriceR15B96I58S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 54669 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f2ea8000bb02c20c0bb820b0820bc20c3ba03802ec20b02830ee082c30e0c3bbbc202c0bb02e0830ec20b820b0e0c832f082ec20bba800e80380eec082e020bb0382c30e0c3b820b0c82ee023820bc20b082e08c23bb0c82c20b820b0ec2820b0e0cb0ee8082e0282f082c20b8308ec20f0e80e0b0c836eeeee⟩

def LowPriceR15B96I58S10P106 : Quote := Quote.make 15 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR15B96I58S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 267 leaves
def LowPriceR15B96I58S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 2427 625, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c00ef00f2ea80080ee0c082e0c0e00bbbb08302ec202c0bb83082e02c20bb0820bc20cba082c203b820b03830eec20c3b082e0c3830ec20bbbc20cb2082c8208f2c3ba80f0c20f020b808ee830c20b8082eec20b0c382e082c20bb0c82c20b820b082ee08c20b820bc230e0cbb0c82c820b2e830382e0282f08c23832c32820b09eeeee⟩

def LowPriceR15B96I58S11P106 : Quote := Quote.make 15 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR15B96I58S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 301 leaves
def LowPriceR15B96I58S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 1576 625, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec030ef02ea8002ec0b0280b080eee038082ec203b0c20b820b082ee00b83082ec20b082e082c0e0bbbb0802f02ec202cb820b082e082c20bb0820bc3a082c20b8320b082ec20b0e082cbbc0b2082cba8080ee0382f020b8082ec3082e0282f082c20b820b082ee80e0b082c0a0b823082eec20b082e082c23b08c832e0c3820bc20bb08c832e8230382e08f0c82c282309eeeee⟩

def LowPriceR15B96I58S12P106 : Quote := Quote.make 15 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR15B96I58S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 398 leaves
def LowPriceR15B96I58S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 4099 5000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3bb002f02ec02f0ea800ee03823f02c0b08302ee80e00bb082c2082f0830ee80e03b082c203b820b0380eeeec302e082c20c3bb02c2820c3b082ee0c380b082ec0b02e082c20bb820b082e0c283082ef082c20b820b082eec20b02e082c20bb0c820b0ee082c20b820b082ec20b0e082c3bbb082c3820b0a082c3bc20ba808e082f0380ec20b082e08c20bb820b0c2382ee0c0a0b82f0c380ec20b0a0c3b820b082ec20b08e082f0c82e820b082e03b082c23832ec20b0e0cb082e82308e08f08c2836eeee⟩

def LowPriceR15B96I58S14P106 : Quote := Quote.make 15 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR15B96I58S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 215 leaves
def LowPriceR15B96I58S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 1234 125, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8003c3080b02ee00b830380eec20c3b082e02c20b820b082ec320cbbba80203b020b80380eec20b082e082c2830ef0c832e83082e0c20bb0c3830ec20b8320b082eee8082f0380ec3082e0280ef082c3820b0ee802e0c23b0380ec320cb80e03b0c3831eeeeeee⟩

def LowPriceR15B96I58S7P106 : Quote := Quote.make 15 (Fr.frac 29 19) (Fr.frac 59 37) LowPriceR15B96I58S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 306 leaves
def LowPriceR15B96I59S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 6979 500, Fr.frac 1 256, Fr.frac 247937185 268435456,
    0x8000e00e0203bbba800303802ee8300a03b830380eeee802f02c203b02c0e03b8203b0c383082eee80e0203bb0380ec0e080ef02c203b8202f0c3830eee83082e082c0e0c0bbb0c383082ec20b02830ee0380ec3082e02c20bbb820b080ee080ec302e02c20bbb0c0b80b082ec20b03830ee03830ec302e02c20bbb820b03830ee03830ec302e082c20bbb0c0b9c20b03830ee79eeeeeeee⟩

def LowPriceR15B96I59S0P106 : Quote := Quote.make 15 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR15B96I59S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 257 leaves
def LowPriceR15B96I59S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 6937 1250, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f0eea8000bb0c20c0bb820b0820bc20c3ba03802ec20b02830ee082c30e0c3bbbc2082c0bb082e0830ec20b820b0e0c832f082ec20bba800e8080eec082e020bb0380ec30e0c3b820b0c382ee02380ec20b082e08c23bb0c832c20b820b08ec2820b0e0cb08ee8082e0282f082c30e8308ec20b0e80e0b0c836eeeee⟩

def LowPriceR15B96I59S10P106 : Quote := Quote.make 15 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR15B96I59S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 273 leaves
def LowPriceR15B96I59S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 9781 2500, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c00ef00f2ea80080ee0c082e0c0e00bbbb0802ec202c0bb83082e02c20bb0820bc20cba082c203b820b03830eec30e0c3b082e0c3830ec20bbbc20cb2082c82082f0ec3ba80f00b020b808ee830c0e8082eec20b0c380ee082c20bb0c3832c20b820b082ee08c20b830ec20b0e0cbb08c832c820b2e830382e0282f082c2830ec3282309eeeee⟩

def LowPriceR15B96I59S11P106 : Quote := Quote.make 15 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR15B96I59S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 306 leaves
def LowPriceR15B96I59S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 25201 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec030ef02ea8002ec0b0280b080eee038082ec203b0c20b820b082ee00b83082ec20b082e082c0e03bbbb0802f02ec202c3b820b082e082c20bb0820bc0ba0830ec20b830e0cb082ec20b0e082c3bbc0b2082cba8082e0382f02808ec3082e0c23b082c20b820b082ee80e0b082c308e823082eec20b082e082c20bb082c832e0c382c20bb082c832e8230382e08f0c82c282309eeeee⟩

def LowPriceR15B96I59S12P106 : Quote := Quote.make 15 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR15B96I59S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 403 leaves
def LowPriceR15B96I59S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 8073 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3bb002f030eec02f02ea800ee03823f02c0b08302ee80e03b082c20b080ee80e03b082c30e820b082eeec302e082c20c3bb02c2820c3b0832ee0c380b082ec0b082e082c20bb820b082e083c20bb082c20b820b082eec20b082e082c20bb02c3820b02ee082c20b820b082ec20b082e082c3bbb0832c0b820b0a0c82c20bbc20ba80e082f0382c20b082e08c20bb820b02382ee0c0a0b82f0c380ec20f082e820b082ec20b082e0c3b08c3832e823082e03b082c2832ec20b0e08cb082e82308e08f08c2836eeee⟩

def LowPriceR15B96I59S14P106 : Quote := Quote.make 15 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR15B96I59S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 225 leaves
def LowPriceR15B96I59S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 5091 500, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8003c3080b02ee00b83080eec20c0bb0832e02c20b820b082ec320cbbba80203b0203b80380eec20b082e082c2820b08ef0c832e830380ee0c20bb0c3830ec20b8320cb082eee8082f0280ec3082e0c20bb082c3820b0ee8082e0c23b0380ec20f0e80e03b0c38309eeeeeee⟩

def LowPriceR15B96I59S7P106 : Quote := Quote.make 15 (Fr.frac 59 37) (Fr.frac 5 3) LowPriceR15B96I59S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 329 leaves
def LowPriceR15B96I60S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 36421 2500, Fr.frac 1 256, Fr.frac 123673697 134217728,
    0x8000e00e0203bbba8003038082ee8303082e830380eeee802f02c203b02c0e0c3b8203b0c20b83082eee80e0203bb03802ec30e080ef082c0e0c3b820c3b0c38302eee83082e082c0e0c0bbb0c0b83082ec20b083c203ba03830ec3082e082c203bbb820b080ee080ec302e02c20bbb0c20b80b082ec20b03830ee03830ec3082e082c20bbb820b03830ee03830ec3082e082c203bbb0c20b9c20b03871ee79eeeeeeee⟩

def LowPriceR15B96I60S0P106 : Quote := Quote.make 15 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR15B96I60S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 268 leaves
def LowPriceR15B96I60S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 56339 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f0eea8000bb0c20c0bb820b082c20c3ba0380ec20b03c20ba082c3082e0c20bbbbc2082c0bb082e0c80b0ec20b820b02e083c20bb0c832ec20cbba800e8082ec082e020bb0380ec308e0c3b820b0c382ee02380ec20b082e08c23bb0c832c28320b082ec32820b0e08cb08ee8082e0282f082c30e8308ec20b0e80e0b0c836eeeee⟩

def LowPriceR15B96I60S10P106 : Quote := Quote.make 15 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR15B96I60S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 275 leaves
def LowPriceR15B96I60S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 7881 2000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c002ef002f2ea80080ee0082e0c0e03bbb0802ec202c20bb830a02c20bb03830ec20c3ba082c203b820b03830eec30e0c3b03c3a0c3830ec320cbbbc202cb2082c3820b0ec3ba830300b80ee8300e8082eec20b0c380ee082c20bb0c3832c20b820b082ee08c20b830ec20b08e0cbb082c832c820b2e830382e0282f082c2830ec23282309eeeee⟩

def LowPriceR15B96I60S11P106 : Quote := Quote.make 15 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR15B96I60S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 314 leaves
def LowPriceR15B96I60S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 25169 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec0302ef032ea800ec0b0280b080eee038082ec203b0c20b820b082ee0383082ec20b080ee082c0e03bbbb080b082ec202c3b820b0ca082c20bb0832c20ba0c3830ec20cb830e0c3b0c82ec20b0a082c3bbc20b20832cba8082e0382f0280ec3082e03b082c20b820b082ee80e0b082c308e823082eec20b082e082c20bb082c38232e08c382c20bb082c832e8230382e08f0c82c3282309eeeee⟩

def LowPriceR15B96I60S12P106 : Quote := Quote.make 15 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR15B96I60S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 411 leaves
def LowPriceR15B96I60S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7941 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3bb002f030eec032f02ea802e03823f02c0b08302ee80e03b082c20b080ee8203b082c30e820b082eeec302e082c20c3bb082c28202c0bb0830eee0c380b082ec20b082e082c20bb820b082e083c20bb082c20b820b082eec20b082e082c20bb082c0b820b082ee082c20b820b082ec20b082e082c20bbbb0832c0b8320cb0a0c832c20bbc20cba80e082f082c20b082e0c20bb8230382ee0c20b82f0380ec20f082e820b082ec20b082e0c3b08c3832e823082e03b082c2832ec20b08e08cb082e82308e08f08c2836eeee⟩

def LowPriceR15B96I60S14P106 : Quote := Quote.make 15 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR15B96I60S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 227 leaves
def LowPriceR15B96I60S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 105123 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c3080b02ee00b8080eec20c0bb0832e02c20b820b082ec3202cbbba80203b002e80380eec20b082e0820bc20bb08c832e830380ee0c0e0bb082c23830ec32830e0cb082eee8082f02802ec3082e0c20bb082c23820b0ee8082e0c23b0380ec20f02e80e0b0c38309eeeeeee⟩

def LowPriceR15B96I60S7P106 : Quote := Quote.make 15 (Fr.frac 5 3) (Fr.frac 61 35) LowPriceR15B96I60S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 359 leaves
def LowPriceR15B96I61S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 1523 100, Fr.frac 1 256, Fr.frac 246724433 268435456,
    0x28000e00e0203bbba8003038082ee80b0c3080ee830380eeee80f02c203b082c302e0c20bb8203b0c20b80b080eeee80e0203bb03802ec30e0280ef082c0e0c3b80e0c3b0c383082eee83082e082c0e0c20bbb0c0b83082ec203b082c20c3ba03830ec0b0c3a082c203bbb820b0380ee080ec302e02c20bbb0c20b820b080eec203b0c38302ee0c38302ec0b082e082c203bbb820b03830ee03830ec3082e082c203bbb02c20b9c207b0c3871ee79eeeeeeee⟩

def LowPriceR15B96I61S0P106 : Quote := Quote.make 15 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR15B96I61S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 325 leaves
def LowPriceR15B96I61S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 314 125, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec00b02ef032ea800ec0b0280b080eee03802ec20b0c20b820b082ee03802ec20b080ee082c0e03bbbb0380b082ec2082c0bb820b0c3a080ec20cbb0832c20ba0c3830ec320c3b830e0c3b0c3832ec20b0a082c20bbbc20b20c832cba8082e038f0280ec08e03b082c20b820b082ee80e0b082c308e823082eec30e0b082e082c20bb082c38232e08c382c320bb082c8232e8230382e08f0c82c3282309eeeee⟩

def LowPriceR15B96I61S12P106 : Quote := Quote.make 15 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR15B96I61S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 427 leaves
def LowPriceR15B96I61S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7803 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3bb002f0302eec032f02ea802e0383f02c0b08302ee80e03b082c20b080ee820b082c30e820b082eeec302e082c20c0bbb082c280e02c0bb0c80b0eee0c383082ec20b082e082c20bb820b082e083c20bb082c20b820b082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbb080b0ec20b832082cb0a082c3832c20bbc20cba80e082f082c23082e0c20bb8230382ee020b82f0382c20f082e820b082ec20b082e08c3b082c23830ee823082e03b082c2830eec320b082e08c3b082e82308e08f08c2836eeee⟩

def LowPriceR15B96I61S14P106 : Quote := Quote.make 15 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR15B96I61S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 236 leaves
def LowPriceR15B96I61S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 108651 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c3080b02ee00b8080eec20c0bb0832e02c20b820b082ec32082cbbba80200bb002e80380eec20b082e0820bc20bb082c8232e830380ee0c0e03bb082c20b8230ec32830e0c3b082eee8082f02802ec3082e0c20bb0c82c20b820b0ee8082e023b0380ec20f02e80e0b0c38309eeeeeee⟩

def LowPriceR15B96I61S7P106 : Quote := Quote.make 15 (Fr.frac 61 35) (Fr.frac 31 17) LowPriceR15B96I61S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 296 leaves
def LowPriceR15B96I62S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 58069 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f02eea8003b0c200bb80b082c20c0bba080ec20b03c20ba082c3082e0c20bbbbc32082c20bb082e0c380b02ec20cb820b082e0820bc20bb0c832ec320cbba800e8082ec02e020bb0380ec20b082e0c20bb80e0b0c3830eee02380ec20b082e082c20bbb082c38230ec328320cb082ec32820b08e08c3b082ee8082e082f082c30e83082ec320b0e80e0b0c2836eeeee⟩

def LowPriceR15B96I62S10P106 : Quote := Quote.make 15 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR15B96I62S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 302 leaves
def LowPriceR15B96I62S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 39929 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c002ef002f2ea8002e0082e0203bbb0802ec0e082c20bb80a02c20bb0c380f02ec30e02c3ba082c203b820b03830eec30e0c20bb083c0ba082c20b820b082ec30e0cbbbc2082cb0e0832c38320cb0ec20bba83030380ee800e8082eec20b0c380ee082c20bb0c3830ec320b8320b082ee08c20b830ec20b08e0c3bb082c8232c28320b2e80382e028f082c2830ec232823086eeeee⟩

def LowPriceR15B96I62S11P106 : Quote := Quote.make 15 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR15B96I62S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 334 leaves
def LowPriceR15B96I62S12P106Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 25053 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x2ec080b02ef00f2ea800ec0b0280b080eee0802ec20b0c20b80b082ee0380ec20b080ee082c0e03bbbb03820b082ec32082c0bb820b0c3a080ec20c3bb0c830ec20ba0c3830ec30e0c3b830e0c3b0c3830eec20b0a082c20bbbc20b20c832cba8082e08f0280ec0e03b082c20b820b082ee820b082c308e823082eec30e0b0c82e082c20bb082c23820b0ee08c2382c320bb082c8232e8230382e08f0c282c3282309eeeee⟩

def LowPriceR15B96I62S12P106 : Quote := Quote.make 15 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR15B96I62S12P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 437 leaves
def LowPriceR15B96I62S14P106Tree : PriceTree :=
  ⟨Fr.frac 431533901 1000000000, Fr.frac 7659 10000, Fr.frac 176338579 268435456, Fr.nat 0,
    0x3bb002f00b02eec080b0ef02ea802e0383f02c0b08302ee8203b082c0b080ee820b0c0e83082eeec302e082c20c0bbb082c30e830e02c20bb0c2820b02eee0c383082ec20b082e082c20bb83082e0c20bb082c20b820b082eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c20bbbb080b0ec20b820b0a082c3b0ca082c3820b0ec20bbc320cba80e082f082c3082e0c23b8230382ee020b82f0282c20b082e820b082ec20b082e08c23b082c20b830ee823082e03b082c2830eec320b082e08c3b082e82308e08f082c2836eeee⟩

def LowPriceR15B96I62S14P106 : Quote := Quote.make 15 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR15B96I62S14P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 424 leaves
def LowPriceR15B96I63S0P106Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 83809 5000, Fr.frac 1 256, Fr.frac 245367159 268435456,
    0x2800200e0203bbba800300b83080eee80b0c30380ee80b00e83082eeee8302c0e00bb082c3082e0c20bb80e03b02c0e03b820b03830eeee80e0203bb028082ec302e02c203bb080ec30e0c0bb830e0c3b0c20b820b080eeee83080ee082c0e0c20bbb0c30e80b082ec3082e083c20c3bb080ec30e0c3b830e0c3b0c0b820b082eee820b03830ee0380ec3082e082c20bbb02c20b820b080eec0f082e0c0b83082ef080ec30e0c3b830e082f0c0b80b082eee8203b0c383082ee0c38302ec0b082e082c203bbb09c279c1e71c1e9e79eeeeeeee⟩

def LowPriceR15B96I63S0P106 : Quote := Quote.make 15 (Fr.frac 21 11) (Fr.nat 2) LowPriceR15B96I63S0P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 296 leaves
def LowPriceR15B96I63S10P106Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 58961 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x2f002f02eea8003b0c200bb80b02c20c0bba080ec20b02c20ba082c30a02c20bbbbc30e082c20bb082e0c380b02ec20cb820b082e082c20bb0c832ec320cbba8028082ec02e020bb0380ec20b082e08c20bb80e0b0c23830eee02380ec20b082e082c20bbb082c2820b0ec32830e0cb082ec32820b08e08c3b082ee8082e082f082c30e83082ec320b08e80e0b0c286eeeee⟩

def LowPriceR15B96I63S10P106 : Quote := Quote.make 15 (Fr.frac 21 11) (Fr.nat 2) LowPriceR15B96I63S10P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 323 leaves
def LowPriceR15B96I63S11P106Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 40171 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x2c002ef002f2ea8002e002e0203bbb0802ec0e082c20bb80a0c20bb0c380b082ec30e082c0bba082c203b820b0380eec30a02c20bb082c20ba082c20b820b082ec20b0a082c3bbbc32082c3b02e0832c0b8320cb082ec20bba83030380ee800e8082eec20b0380ee082c0e0bb08c20b830ec320cb830e0b082ee08c20b830ec20b082e08c3bb082c820b2c28320b2e80382e08f082c2830ec230e823086eeeee⟩

def LowPriceR15B96I63S11P106 : Quote := Quote.make 15 (Fr.frac 21 11) (Fr.nat 2) LowPriceR15B96I63S11P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 259 leaves
def LowPriceR15B96I63S7P106Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 29119 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea800c3080b082ee038080eec20c0bb0832e02c20b820b082ec0b2082cbbba80200bb0082e80280eec203b0c832e0380ec320cbb082c820b2e830380ee02c0e03bb082c2820b082ec32820b08e0c3b082eee802f028082ec20b0382e082c20bb0c3832c20b820b08ee8082e023b0c280ec20b082e80e0b0c28309eeeeeee⟩

def LowPriceR15B96I63S7P106 : Quote := Quote.make 15 (Fr.frac 21 11) (Fr.nat 2) LowPriceR15B96I63S7P106Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
