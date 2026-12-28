module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 950 leaves
def LowPriceR4B64I42S12P108Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 2031 10000, Fr.frac 80153899 268435456, Fr.nat 0,
    0x80ef02c0c0c0bbb0280e08302ec202c0bbb02c28202c3b082eee83038082ee0c30380ee830282ef080ec0e0c0bb0c0b820c3b0c38302eee83082e02c0e03bb0c0e80b082ec302e03c20bb082c203b820c3b0c3830eee820b080ee082c0e03bb0c20b83082ec30e082f0c3830ee83082e0c20bb082c20b820b082eeeec203b0830ee0c0b820b080eec20b082e0830ec0e0c3bbb03830ec320c3b820b082e0c3830ec320c3bb082c20b820cb082eee03830ec30e0c3b830e0c3b0c380b082eec30e0c3b0c3830ee02c20b820b082ec20b082e082c20bbb830e0c3b082c20b820b082ee0c3820bc308e0c3bb082c20b820b082ec20b082e082c23b8230e0c3b0c3830eeec30e0c3b0c3830ee082c3820b0ec30e0c3bb0c3830ec20b830e0c3b082ee082c3830ec30e0c3b830e0c3b0c3832ec30e0cb082e082c20bbbb0832c20b830e082c3b082ec20cb820b0e082c3b082e08c3830ec20bb0c832ee820b0380ee08c0e0bb082c0e03b820b082ec308e0c3b082c20b823082ee0c382c30e0c3bb83082e0c3b082c20b8308eee0c2382c23082e0bb082c20b820b082ec30e082f0c382e830e0c3b0c3830eec320b082e08c23b082c3830ee820b082e08c23b082c32830eec320b082e08c3b0c82e830e0b082e0c3b082c28309eeeee⟩

def LowPriceR4B64I42S12P108 : Quote := Quote.make 4 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR4B64I42S12P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 1069 leaves
def LowPriceR4B64I42S7P108Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 2549 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0xb0280b08302eeee802f00ec00ee02c302e0c203bbb0380b080eec203b0832e0c0b820b082ec0b2082c3bb80e0c3b0c20b820b0380eee0c0b80b080eec203b0c38302ee0c3830ec3082e082c20bbbb03830ec30e0c3b830e0c20bb0c3820b082eec20cb0e0c832c3b820b082e082c20bb082c20b820b082ee082c203b80e0c3b0c3830eec20b082e0c830ec20bbb0c80b0ec3820b0e082c3b0eeee8080ee0c02e020bbb082c203b0c383082ee80e03b082c3082e820b0c383082eeec20b0c3830ee0380ec30e0c3bb0c383082ec20b080ee082c0e03bb80b082e082c20bb082c30e0c3b820b0c3830eeee0c3830ec30e0c0bb830e082f0c20b8308eec20b082e082c20bb082c30e0c3b820b0c3830eee082c20b820b082ec20b0382e082c20bbbb0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b082e0c3830ec20bb830e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20b8320cb082eec20b0e082c3b0e082c3830ec3b830e0c3b0c3830ee0c3830ec30e0cbb0c832c20b820b082ee0c3832c320b820b082ec20b082e082c3bb0c832c38320cb0eee80e03b082c3082e0c23b820b0c3830eee0380ec20b0c380ee08c23bb082c20b820b082ec20b082e0282f082c20b82308ee820b082e082c20bb082c20b820b082eec20b082e082c23b082c3830ee0c3820bc30e0c3bb0c832c3820b0ee823082e0c3b082c20b830ee08c30e0bb082c20b830ec20f0e830e0b0c3831eeeeeee⟩

def LowPriceR4B64I42S7P108 : Quote := Quote.make 4 (Fr.frac 21 11) (Fr.frac 43 21) LowPriceR4B64I42S7P108Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 345 leaves
def LowPriceR4B79I46S10P120Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 2591 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3003b080c0bb0820b02eee802e020b8082ef0203b80b0c0b83082eec20c3b0c380b080eee0280ec0e0c3b0c3830ee8302e0c20bb082c30e820b082eef02c3820cb082ec320cb830e0c3b0832e0c3830ec320cbb0c832ee80e03b082c0e03b820b0380eee082c20b0382e823082ef0c20b83082ec20b082e082c20bb83082e0c3b082c20b823082eec20b0a082c3b0ca082c3830ec20bb830e03b0c3830ee08c23b0c3832c20b820b086eeeee⟩

def LowPriceR4B79I46S10P120 : Quote := Quote.make 4 (Fr.frac 46 33) (Fr.frac 47 32) LowPriceR4B79I46S10P120Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 753 leaves
def LowPriceR4B79I47S10P109Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4737 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x30c00bb02820c03bb0c3820c3b0832eee802e020b80380eef0c200bb8203b02c203b820b0c0b83082eeec0e02c203bb02c203b830e0c0bb0c3820b082eee0c30e820b02830eec20b080ee03830ec30e0c3bb0830ec30e0c3b830e0c3b0c3830eee820b0c383082ee0380ec3082e0c20bbb082c30e820b082ec30e0c3b0c3830ee820b082e082c20bb082c30e820b082eeef0830ec20cb80b0e082c20bb0c380b0eec0b2082cb8320c3b082e0c3830ec320cbb082c3820b0ee0c3830ec320cb830e0c3b0c832ec20b0e082c3bb082c820b2ee80e0c20bb0380ec3082e0c20bb80e03b082c20b83082eee0282c0e0b0c3830ee8230c282ef0380ec3082e0c20bb80e03b0c20b830eec20b082e082c20bb082c20b820b082ee082c20b820b082ec20b082e082c23bb80e03b0c3830ee082c0e0bb08c23830ec30e0c3b830e0b0c82eec20b0a082c3b08c3a0c3830ec20bb082ca0c832c20b820b08ec320cbb823082e0c3b082c20b830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR4B79I47S10P109 : Quote := Quote.make 4 (Fr.frac 47 32) (Fr.frac 48 31) LowPriceR4B79I47S10P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 608 leaves
def LowPriceR4B79I48S10P112Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4897 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bb0280c03bb0c2820c3b0832eee802e00e80382ef0c300ee820b0c20b80b0380eeec0e0c0bb02c20b80e0c3b0c38302eee083c30e0c3b820b0380ee082c0e0c3bbc3082e082c20bb082c20b820c3b0830eee080bc0e0c3b820b082e082c20bbc30e0c3b0c3830ee0c3820bc30e0c3bbbb080ec20b830e02c0bb0c830eec32082cb820b082e0832c20bb02c3820b0ee0c3830ec20b8320cb082ec20b0e082c3bb082c820b2ee80e03b082c302e0c20bb8203b0c20b830eee03823c20b0c380ee0c23bb082c30e0c3b820b0c3830eec20b082e08c20bb082c20b820b082ee0c23830ec230e0c3bb820b0380ee082c20bb0c3830ec30e0c3b820b082eec20f082e0c3832f0c3830ee0c82c20b820b08ef082c820f2e8308e0c3b082c20b830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR4B79I48S10P112 : Quote := Quote.make 4 (Fr.frac 48 31) (Fr.frac 49 30) LowPriceR4B79I48S10P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 627 leaves
def LowPriceR4B79I48S9P112Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 6357 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0x3b0803b02820c3b0832eee82028082ef00e83038082eec03b0380b080eee0c0b830e0c20bbc20c3b0c383082ee0c380e03bc20b080ee083c30e0c3bbbb02c20b830e0c0bb0c380b02eec20b0e0c832c3b820b082e080ec20c3bb082c20b820c3b082ee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c832e0c3830ec320cbbb02c3820b0ec3820b0e082c3b0eee820b0c203b80b0380eee03823c20b0380ee08c23bb0c20b820b082ec0e0c3b0c20b83082ee0c3830ec3082e0c20bbb820b082e082c20bb0c380ec308e0c3b80e0b0c3830eeec30e082f0c3830ee082c20b820b082ef0c3830ec320b830e082f082ee082c20b8230ec30e0c3b830e0c3b0c832ef082c3830ec3832082f0ee820b082e0c23b082c0e0b820b082ee0c382c30e0bb0c382c20b820b082ec20b20cb830e03b0c3831eeeeee⟩

def LowPriceR4B79I48S9P112 : Quote := Quote.make 4 (Fr.frac 48 31) (Fr.frac 49 30) LowPriceR4B79I48S9P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 622 leaves
def LowPriceR4B79I49S10P112Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 197 400, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3000bb0280c03bb0c2820c3b0832eee802e00e8082ef0302e80b0c20b80b0380eeec0e0c0bb02c20b820c3b0c380b02eee082c0e0c3b820b0c20ba082c0e0c3bbc3082e082c20bb082c20b820c3b0c3830eee082c0e0c3b80e082f0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec20b830e082c20bb0c3830eec0b2082cb820b082e0c830ec20bb082c3820b0ee0c3830ec20b830e0cb082ec20b0e082c3bb082c820b2ee80e03b082c30e0c20bb820b0c20b830eee03823c20b0c382e0c23bb082c30e0c3b820b0c3830eec20b082e082c20bb0c3820bc30e0c3ba08c20b8308ec20b082e08c3bb820b0380ee082c20bb0c3830ec30e0c3b80e0b082eec320b082e083c20bb08c3830ee0c82c30e820b082ef082c820b2e8308e0c3b082c20b830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR4B79I49S10P112 : Quote := Quote.make 4 (Fr.frac 49 30) (Fr.frac 50 29) LowPriceR4B79I49S10P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 640 leaves
def LowPriceR4B79I49S9P112Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 647 1000, Fr.frac 383805 4194304, Fr.nat 0,
    0x3b0803b02820c3b0832eee82028082ef00e83038082eec03b0383080eee0c0b803a0c20bbc203b0c383082ee0c383082ec20b080ee080ec30e0c3bbbb02c203b830e0c0bb0c380b02eec20b0e0c830ec3b820b082e080ec0e0c3bb082c20b830e0c3b0832ee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c832e0c3830ec320cbbb082c3820b0ec0b820b0e082c3b082eee820b0c203b830380eee0823c20b0380ee0c23bb0c20b80b082ec0e0c3b0383c30e0c3ba0c3830ec3082e0c20bbb820b082e082c20bb0c380ec3082e0c3b80e0b0c3830eeec30e0c3b0c3830ee0c3820bc30e0c3bb0c3830ec320cb830e0cb082ee082c20b820b08ec20f082e830e0c3b0c832ef082c38230ec23830e0cb0ee823082e0c23b082c30e0b820b082ee0c382c30e0bb0c382c20b820b082ec20b208c3b830e03b0c3831eeeeee⟩

def LowPriceR4B79I49S9P112 : Quote := Quote.make 4 (Fr.frac 49 30) (Fr.frac 50 29) LowPriceR4B79I49S9P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 465 leaves
def LowPriceR4B79I50S8P118Tree : PriceTree :=
  ⟨Fr.frac 475761 125000000, Fr.frac 8597 10000, Fr.frac 8280361 134217728, Fr.nat 0,
    0x300b0280b0830eeee802f0802ec300ee0820bc302e02c0e0c3bbb0380b080eec20b02e0830ec20bb820c3b0c383082ee0c383082ec20b082e082c20c3bbb02c3820b02ec20cb820b082e082c20bb0c832eee8303802ee03c082e0c23bb080ec30c3a082c20bb80e03b082c203b820b0382eec0b082e082c20bb0380ec30e0c3b830e0c3b0c3830eee0c2830ec30e0c3b0c3832e830e0c3b0c2830eef082c20b820b082ec320cb820b082e082c3b0c832ee80e03b082c20b820b082ee0382c2308e0c3bb0c380ec30e0c3b820b0c382ec320cb0ca082c20bb820b082e0c3b082c20b823086eeeeee⟩

def LowPriceR4B79I50S8P118 : Quote := Quote.make 4 (Fr.frac 50 29) (Fr.frac 51 28) LowPriceR4B79I50S8P118Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 421 leaves
def LowPriceR4B79I50S9P118Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 6939 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0xb0803b02803b0832eee82080ef028080eec0b038302ee038203bc0b03830ee03830ec30e0c20bbbb0c20b820c3b0c3830eec20b0e0832c3b830e02c20bb02c3820b082ee082c20b820b082ec20b082e082c20bbb0c830ec3830e0c3b0eee80b020b83082ee083c3082e0c23bb03830ec20b0c20ba082c0a03bb83082e0c20bb082c0e03b820b082eec20b082e082c20bb082c20b820b082ee0c2830ec20b0e830e0b082ef0c3832c38320cb0ee830e0c3b082c20b8308ee08c30e0bb082c20b820b082ec20b20cb830e03b0c3831eeeeee⟩

def LowPriceR4B79I50S9P118 : Quote := Quote.make 4 (Fr.frac 50 29) (Fr.frac 51 28) LowPriceR4B79I50S9P118Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 290 leaves
def LowPriceR4B79I51S7P130Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 719 625, Fr.frac 11165237 268435456, Fr.nat 0,
    0x308302eee80f02c0e0c203bb080ec30e02c20bb8302e02c0e03bb0830ec20cb830e0c3b0c832eee802e0203bb0c302e80b038302eec203b0c3830ee0c3820bc302e0c20bbb0c20b820b082ec320cb820b082e082c20bb0c832ee820b0c20b83082ee082c3082e0c3bb082c0a03b820b0382ec20b082e0c2830ef0c832e820b082e08c23b0c380ec20b820b086eeeeee⟩

def LowPriceR4B79I51S7P130 : Quote := Quote.make 4 (Fr.frac 51 28) (Fr.frac 52 27) LowPriceR4B79I51S7P130Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 265 leaves
def LowPriceR4B79I51S9P130Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 973 1250, Fr.frac 383805 4194304, Fr.nat 0,
    0x3080b0280b082eee8082f08082ec3080ee080ec302e02c203bbb0c380b082ec32082c3b8203b0830ee0c3830ec30e0c3bb082c38320cb0eee8303802ee0c082e03bb082c20f0380ee8203b0c20b83082eec30e0c3b0c3830ee0c3820bc30e0c3bb0c832c3820b0ee80e0b0c3830ee08c20bb082c20b830ec20f0e830e0b0c3831eeeeee⟩

def LowPriceR4B79I51S9P130 : Quote := Quote.make 4 (Fr.frac 51 28) (Fr.frac 52 27) LowPriceR4B79I51S9P130Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 144 leaves
def LowPriceR4B79I53S7P160Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 15313 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0xc0bba08200bbc203b0c203b8203b0c0b80b082eee0c203b83082e0c20bbc302e02c20bb082c20b80e0c3b082ee083c20b83082e0c3bc30e0c3b0c832e0c3823c30e0c7bbbbba⟩

def LowPriceR4B79I53S7P160 : Quote := Quote.make 4 (Fr.frac 53 26) (Fr.frac 54 25) LowPriceR4B79I53S7P160Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
