module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 348 leaves
def LowPriceR14B96I62S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 26369 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xef002f02eea8000bb02c20c20bb820b080ec30e02c20bba00b8082ec203b0820bc20ba038082ec20b082e082c20bbbbc30e082c20bb082e0c3820b082ec20cb820b082e0820bc20bb0c832ec320cbba8002e80280eec082e0c20bb0c20b8308ec20b082e082c20bb830e03b082c23830eee0c20b8308ec20b0c82e082c20bbb082c3820b0ec328320cb082ec32820b0e08cb082ee80382e0282f082c30e82308ec320b0e80e0b0c286eeeee⟩

def LowPriceR14B96I62S10P105 : Quote := Quote.make 14 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR14B96I62S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 378 leaves
def LowPriceR14B96I62S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 18197 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec002ef002f2ea800802ee0c080ee0c02e020bbbb08302ec30e082c20bb80b03a082c0e03bb0c0b8202f082ec30e082c3ba082c302e0c20bb80e03b02c20b820b082eec20b082e082c20bb0820bc20ba082c20b820b082ec20b0e0cbbbc32082cb0e0832c38320cb0ec0bba80f0c20b0c20b83082ee830c0e8082eec0e03b0c20b830ee082c30e0bb082c238230ec320b8320b082ee082c20b830ec20b08e0c3bb082c8232c820b2e8302382e0282f082c2830ec232823086eeeee⟩

def LowPriceR14B96I62S11P105 : Quote := Quote.make 14 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR14B96I62S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 405 leaves
def LowPriceR14B96I62S12P105Tree : PriceTree :=
  ⟨Fr.frac 89159897 1000000000, Fr.frac 11461 5000, Fr.frac 80153899 268435456, Fr.nat 0,
    0xeec080b02ef00f2ea8002ec0b0280b028302eee038082ec200bb02c20b820b0380eee0c20b83082ec20b0c38302ee0380ec3082e0c3bbbb0c38203b0832ec32082c0bb8203b03c3a0c38302ec30e02c3bb0c830ec20ba082c20b820b082ec20b0e082c3b820b082e08c23b08c3830eec320b0a082c20bbbc20b20c832cba8082e0382f028082ec3082e0c23b082c30e03b820b082ee80e0b082c308e823082eec30e0c3b0c82e082c20bb082c38232e08c382c320bb082c8232e8230382e08f0c82c3282309eeeee⟩

def LowPriceR14B96I62S12P105 : Quote := Quote.make 14 (Fr.frac 31 17) (Fr.frac 21 11) LowPriceR14B96I62S12P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 492 leaves
def LowPriceR14B96I63S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 150457 10000, Fr.frac 1 256, Fr.frac 123404465 134217728,
    0xa8000e00e00e03bbba80300b0203b830380eee80b0c0f03830ee820b0c20b83082eeee80b02c0e0c0bb080ec3080ee02c0e03bb80e0c3b082c0e03b820b0c3830eeee802e0203bb0283082ec3082e02c203bb0380ec30e0c20bb830e0c0bb02c20b820b03830eeee80b080ee082c302e0c20bbb0c30e820b080eec0b082e083c0e0c3bb03830ec30e0c3b830e0c0bb0c20b820b080eeee820b0c38302ee03830ec0b082e082c203bbb082c20b820b03830eec20f082e0c20b80b082ef03830ec30e0c3b830e080ef0c0b820b080eeee80e03b0c0b83082ee0c383082ec20b082e082c0e0c3bbb09c279c71e71c71e9e79eeeeeeee⟩

def LowPriceR14B96I63S0P105 : Quote := Quote.make 14 (Fr.frac 21 11) (Fr.nat 2) LowPriceR14B96I63S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 355 leaves
def LowPriceR14B96I63S10P105Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 13387 2500, Fr.frac 18216795 134217728, Fr.nat 0,
    0xef002f02eea8000bb02c20c20bb820b080ec30e02c20bba038082ec203b0820bc20ba038082ec20b082e082c20bbbbc30e082c20bb082e02c3820b082ec320cb820b082e0820bc20bb0c832ec320cbba800e80280eec082e0c20bb0c20b83082ec20b082e082c20bb830e03b082c20b830eee0c20b808ec0e0b0c382e082c20bbb082c23820b0ec328230e0cb082ec32820b08e08c3b082ee8082e023b082c30e823082ec320b0e80e0b0c286eeeee⟩

def LowPriceR14B96I63S10P105 : Quote := Quote.make 14 (Fr.frac 21 11) (Fr.nat 2) LowPriceR14B96I63S10P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 383 leaves
def LowPriceR14B96I63S11P105Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3661 1000, Fr.frac 54039747 268435456, Fr.nat 0,
    0xec002ef002f2ea80080ee0082e0c0e020bbbb08302ec302e082c20cbb8303a082c203bb0c0b82082f082ec0b0e082c20bba082c302e0c20bb80e03b0c20b83082eec20b082e082c20bb0820bc20ba082c20b820b082ec20b0e082c3bbbc32082c3b0e0832c0b8320cb08ec20bba8300b020b8082ee830c0e8082eec0e03b0c20b8308ee082c30e0bb082c20b8230ec320cb830e0b082ee082c20b8308ec20b08e0c3bb082c8232c28320b2e8302382e023b082c2830ec232823086eeeee⟩

def LowPriceR14B96I63S11P105 : Quote := Quote.make 14 (Fr.frac 21 11) (Fr.nat 2) LowPriceR14B96I63S11P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 311 leaves
def LowPriceR14B96I63S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 104999 10000, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea8003c0b0280b082ee00b83038082eec0e0c20bb0832e082c20b8203b0c832ec20b2082cbbba800e020bb0c3082e83020b83082eec30e0c3b0c3830ee0c3820bc320cbb082c820b2e820b0c20b83082ee082c3082e0c3bb082c20b820b082ec32820b08e08c3b082eee803b00e8082ec20b0c380ee082c20bb0c3832c20b820b08ee8082e0c23b0c2830ec20b02e80e0b0c28309eeeeeee⟩

def LowPriceR14B96I63S7P105 : Quote := Quote.make 14 (Fr.frac 21 11) (Fr.nat 2) LowPriceR14B96I63S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 661 leaves
def LowPriceR14B96I64S0P105Tree : PriceTree :=
  ⟨Fr.nat 0, Fr.frac 79209 5000, Fr.frac 1 512, Fr.frac 257031087 268435456,
    0xa000e00e0200bbbba00bc300b0203b830380eee80b0c0f0c38302ee820b0c0a03b830380eeeee03802e0203bbc0e0c0bb080ec30380ee082c0e03bb80e0c0bb082c0e0c3b8203b0c38302eeee03c0e03b80b080ee082c302e0c20bbbc3082e082c0e03bb03830ec3082e02c20bb830e0c20bb082c203b820b0c3830eeee0820bc30e0c20bb820b0c383082ee03830ec0b082e082c203bbbc20b082e080ec30e0c3bb03830ec30e0c0bb830e0c20bb082c20b820b03830eeee0c3820bc302e03c20bb80e0c3b0c20b80b082ee0c383082ec20b082e082c0e0c3bbbc20b080ee0830ec30e0c3bb03830ec30e0c3b830e02c20bb02c20b820b0830eeee0c38203bc302e083c20bb830e0c3b0c20b820b082ee0c20b820b082ec20b080ee080ec30e0c3bbbc20b080ee03830ec30e0c3bb03830ec30e0c3b830e02c20bb02c20b820b0830eeee7bbbbbbba⟩

def LowPriceR14B96I64S0P105 : Quote := Quote.make 14 (Fr.nat 2) (Fr.frac 65 31) LowPriceR14B96I64S0P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 317 leaves
def LowPriceR14B96I64S7P105Tree : PriceTree :=
  ⟨Fr.frac 43251 25000000, Fr.frac 27239 2500, Fr.frac 11165237 268435456, Fr.nat 0,
    0x2eea003c0b0280b082ee00b83038082eec0e0c20bb0832e082c20b8203b0c830eec20b2082cbbba003bc0e020bb0c3082e83020b83082eec30e0c3b0c3830ee0c3820bc30e0cbb082c820b2e820b0c20b83082ee082c3082e0c23bb082c20b820b082ec232820b082e082c3b082eee0c0e03b8082e023bc20b0c3830ee082c0e0bb0c3832c20b8320b082ee083c20b80e0bc20b082e083c21bbbbbba⟩

def LowPriceR14B96I64S7P105 : Quote := Quote.make 14 (Fr.nat 2) (Fr.frac 65 31) LowPriceR14B96I64S7P105Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
