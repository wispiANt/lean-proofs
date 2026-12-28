module

public import FastQuote
public import LowPriceChunk

@[expose] public section

open TwoColours.Reduced
namespace AllColours.Bounded.Block
open PricePilot
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000

-- 709 leaves
def LowPriceR5B115I69S10P107Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4107 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b00c03bbc208202c0bbc20832fba80e038082ef002e80b020b830380eeec0e0c0bb02c203b80e0c0bb0c0b820b082eee083c0e0c0bb820b0280ee082c30e0c3bbc0b082e080ec30e0c3bb03830ec30e0c3b830e0c3b0c380b02eee0c3830ec30e0c3b820b0c3a082c20bbc302e0c20bb082c20b820b082ee0c23830ec20b08e0c3bbbb0830ec20cb80b082e0830ec20bb02c3820b0eec0b2082cb830e0c3b0c3830ee0c3830ec30e0c3bb082c0b8320cb082ee082c38230ec30e0c3b830e0c3b0c3832ec320b08e082c3bb0c832c8320b2ee8203b02c0e03b820b0c3830eee082c20b0382e823082ef082c30e0c3b820b0c380eec20b082e082c20bb082c30e820b082ee082c20b823082ec20b082e082c20bbb820b0380ee082c20bb0c3830ec30e0c3b80e0b0c82eec30e0c3b0c82e082c2830ef082c3830ee0c832c20b820b08ef082c8232e8308e0c3b082c20b830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR5B115I69S10P107 : Quote := Quote.make 5 (Fr.frac 3 2) (Fr.frac 14 9) LowPriceR5B115I69S10P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 703 leaves
def LowPriceR5B115I69S11P107Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 5991 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x30c003bb0200ec20c0bbbc208202c3bc02fba802e0203b80382ef0c0f038302ee8203b082c3082e0c203bb80e03b082c0e03b820b0c3830eeeec0b082e03830ec30e02c20bbb0830ec20c3b80b02e082c20bb082c0b820b082eee02c20b830a0c20bbc203b03830ee0c3830ec30e0c3bb80b082e082c20bb082c30e820b082ee082c20b820b082ec20b082e082c20bbbc30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec20cb830e0c3b0c832ee0c3830ec30e0c3b820b0c3a082c20bbc30e0c3b0c832e0c3832c20bbbb0832c20b830e082c3b082ec20cb820b0e082c3b0c832e082c38230ec20bb0c832ee83082e0c20bb0380ec20b0c380ee082c0e0bb80e0b08c20b830eee082c230382e8308ef0c20b8308ec20b082e082c20bb830e0c3b0c3830eec20b082e082c3b0c2832e0c3830ec320bb820b082e08c23b082c20b8230eec30e082f082e0c832f0c832e830e0b0c382e0c3b082c0b82309eeeee⟩

def LowPriceR5B115I69S11P107 : Quote := Quote.make 5 (Fr.frac 3 2) (Fr.frac 14 9) LowPriceR5B115I69S11P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 750 leaves
def LowPriceR5B115I73S10P107Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8461 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b00c03bbc208202c0bbc203cbba82080ef00e8300e8082eec20c0bb02c203b80e0c3b0c0b820b082eee02c0e0c3b82082f0c20b83082eec0b082e082c0e0c3bb0830ec30e0c3b830e0c3b0c0b820b082eee080ec30e0c3b80e0c3b0c3830eec3082e0c20bb082c20b820b082ee0c20b83082ec20b082e082c20bbbbb0830ec20c3b820b082e0830ec20c3bb082c3820b082eec20b20c832cb830e0c3b0c3830ee082c20b820b082ec0b0e082c3bb0c832c20b830e0c3b082ee082c20b820b082ec20b0e082c3b820b082e082c3b0c3830eec30e0cb082e0c832c20bbb0c832c8320cb2ee820b0c0e03b820b0380eee083c230382e0c3bb082c0e03b820b0380eec30e082f0c3830ee082c20b820b082ef0c3830ec2308e0c3b830e082f0c3830eee820b0382e08c20bb0c23830ec20b08e0c3b830e0b0c382eec30e0c3b0c3832e0c3832c20bb082c23820b0ee083c23820bc30e0cbb0c82c820b2e8308e03b082c20b830ee08c23b082c3830ec30e820b086eeeee⟩

def LowPriceR5B115I73S10P107 : Quote := Quote.make 5 (Fr.frac 73 42) (Fr.frac 74 41) LowPriceR5B115I73S10P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 773 leaves
def LowPriceR5B115I73S9P107Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 2773 2500, Fr.frac 383805 4194304, Fr.nat 0,
    0x3003bc020c0bbc200bc3bba802f028080eec0b0383080eee0383082ec203b0c0b83080eee0c38302ec20b03830ee080ec30e0c3bbbb02c20c3b830e02c20bb02c20b8203b0832eec20cb0e02c3820b0ec20bb8203b03830ee0c3830ec30e02c20bbb0c3830ec30e0c3b80b082e082c20bb02c3820b0eee0c0b83082ec20b082e082c20bb80b082e082c20bb082c20b820b082eec20b082e082c20bb082c3820b0ee082c20b820b082ec20b0e082c3bbb0832c0b8320cb082ec20b8320cb082e0c832c23b082eee8300b8082ee03c3082e0c23bb020b83082ec3082e0380ef0380ec30e0c3b80e082f0c3830eee83082e0c20bb0380ec3082e0c20bb820b0c3830eeec20b082e082c20bb082c20b820b082ee08c20b830ec20b082e0c3bb082c20b820b082ec230e0c3b8230e0c3b0c3832ee0c3820bc30e0c3b820b082e08c3bc30e0cb082e083c20bbb0c82c3820b0ec20b8230e0cb08ee83082e0c3b082c0e0b823082ee038c30e0bb0c3832c320b820b082ec3208f02e830e03b0c3831eeeeee⟩

def LowPriceR5B115I73S9P107 : Quote := Quote.make 5 (Fr.frac 73 42) (Fr.frac 74 41) LowPriceR5B115I73S9P107Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 201 leaves
def LowPriceR5B148I88S10P125Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4711 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xb0803b080b02eee82080ef028080eec0b08302ee03820bc0b082e083c20bbb0c380b02ec20cb820b082e082c20bb0c832ee83038302ee0c30e808ef082c3082e0c3b820b0c3830eec20f082e0c3832f0c832e820b0382e0c23b082c20b820b086eeeee⟩

def LowPriceR5B148I88S10P125 : Quote := Quote.make 5 (Fr.frac 22 15) (Fr.frac 89 59) LowPriceR5B148I88S10P125Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 206 leaves
def LowPriceR5B148I88S11P125Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 3457 5000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x3b080c0bb080b0eee80e00b808ef002e80b00b83082eec20c3b0c380b02ee0c20b830e0c3bc20b082e083c20bbb0c830ec0b820b0e082c3b082ee820b0c20b83082ee0c30e80ef0c3830ec30e0c3b80e0b0c82ec30e082f082e823082e0c3b08c38309eeeee⟩

def LowPriceR5B148I88S11P125 : Quote := Quote.make 5 (Fr.frac 22 15) (Fr.frac 89 59) LowPriceR5B148I88S11P125Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 584 leaves
def LowPriceR5B148I90S10P109Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8309 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b00c03bbc20820c0bbc203cbba82038082ef002e8300b83080eeec20c0bb0c20b820c3b0c380b082eee02c0e0c3b830c0ba02c0e03bbc3082e082c20bb082c203b80e0c3b0c3830eee082c0e0c3b82082f0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec20cb8302e082c20bb0c3820b0eec0b2082cb820c3b082e0c3830ec320c3bb082c3820b0ee0c3830ec30e0cb830e0c3b0c82ec20b0e082c3bb082c820b2ee820b0c0e03b820b0380eee082c230382e8308ef082c0e03b820b0380eec20b082e0c20bb0c3820bc30e0c3ba0c20b830ec20b082e0c3bb820b082e0c20bb0c3830ec30e0c3b820b082eec320b082e083c20bb08c3830ee0c82c32820b08ef082c8232e830e03b08c20b830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR5B148I90S10P109 : Quote := Quote.make 5 (Fr.frac 45 29) (Fr.frac 91 57) LowPriceR5B148I90S10P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 580 leaves
def LowPriceR5B148I90S11P109Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6017 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x30c003bb0202c20c3bbc20820c3bc0cbba802e020b8082ef0c0f08302ee8203b02c03a0c20bb8203b0c20b80b0380eeeec302e080ec30e0c0bbb080ec20c3b830e082c20bb0c3820b082eee0c380f082ec20b082e082c0e0c3bb830e0c3b03820bc30e0c3ba0c3830ec20b082e082c20bbbc20b082e0c3830ec30e0c3bb082c20b8320cb082ee0c3830ec30e0c3b830e082f0c3832ec320cb082e082c20bbbb0832c0b830e02c3b082ec20cb820b0e082c3b082e082c3830ec20bb0c832ee80e0c3b0380ec20b0382e0c20bb80e0b0c20b830eee082c23082e8308ef0c3830ec23082e0c3b830e0b0c3830eec230e0c3b083c23a0c382c20bb820b082e08c23b082c20b8230eec30e0cb082e0c832f0c832e830e0b0c82e0c3b082c0b82309eeeee⟩

def LowPriceR5B148I90S11P109 : Quote := Quote.make 5 (Fr.frac 45 29) (Fr.frac 91 57) LowPriceR5B148I90S11P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 593 leaves
def LowPriceR5B148I91S10P109Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4177 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b00c03bbc20820c0bbc203cbba8203808ef00e8300b83082eec20c0bb0c20b820c3b0c380b082eee02c0e0c3b830c0ba02c0e03bbc3082e082c20bb082c20c3b80e0c3b0c3830eee082c0e0c3b82082f0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec20cb80b02e082c20bb0c3820b0eec0b2082cb820c3b0832e0c3830ec30e0c3bb082c3820b02ee0c3830ec30e0c3b830e0c3b0c832ec20b0e082c3bb0832c820b2ee820b0c0e03b820b0380eee082c230382e8308ef082c0e03b820b0380eec20b082e0c20bb0c3820bc30e0c3ba0c20b830ec20b082e08c3bb820b082e0c20bb0c3830ec30e0c3b820b082eec30e0b082e083c20bb082c3830ee0c82c32820b08ef082c820b2e830e03b08c20b830ee08c23b08c3830ec20b820b086eeeee⟩

def LowPriceR5B148I91S10P109 : Quote := Quote.make 5 (Fr.frac 91 57) (Fr.frac 23 14) LowPriceR5B148I91S10P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 591 leaves
def LowPriceR5B148I91S11P109Tree : PriceTree :=
  ⟨Fr.frac 1621089 40000000, Fr.frac 6009 10000, Fr.frac 54039747 268435456, Fr.nat 0,
    0x30c003bb0202c20c0bbbc208202c3bc0cbba802e020b8082ef0c308302ee8203b02c0a0c20bb820b0c20b83080eeeec302e080ec0e0c0bbb080ec20c3b830e082c20bb02c3820b082eee0c380f082ec20b082e082c0e0c3bb830e0c3b03820bc30e0c3ba0c3830ec20b082e082c20bbbc203b0830ee0c3830ec30e0c3bb0832c20b830e0c3b082ee0c3830ec30e0c3b830e082f0c3832ec30e0c3b082e0c82c20bbbb0832c20b830e02c3b082ec20cb820b0e082c3b0c832e082c38230ec20bb0c832ee80e03b0380ec20b082e0c20bb80e0b0c20b830eee082c23082e8308ef0c3830ec23082e0c3b80e0b0c3830eec20b08e0c3b083c23a0c382c20bb820b082e08c23b082c20b8230eec30e0cb082e0c832f0c832e830e0b0c382e0c3b082c20b82309eeeee⟩

def LowPriceR5B148I91S11P109 : Quote := Quote.make 5 (Fr.frac 91 57) (Fr.frac 23 14) LowPriceR5B148I91S11P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 592 leaves
def LowPriceR5B148I93S10P109Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 4223 5000, Fr.frac 18216795 134217728, Fr.nat 0,
    0x3b0003bbc20820c0bbc203cbba82080ef00e8300e8082eec200bb0c20b820c3b0c380b082eee02c0e03b820f0c383082eec302e082c20bb082c20c3b80e0c3b0c3830eee082c0e03b820b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbbb0830ec20cb80b02e082c20bb02c3820b0eec20b2082cb820c3b0830ee0c3830ec30e0c3bb082c20b820b082ee0c3830ec30e0c3b830e0c3b0c3832ec20b082e082c3bb0c832c8320b2ee820b0c0e03b80b0380eee083c3082e0c3bb082c0e03b820b0380eec208f0c380ee0c20b8308ef0c3830ec30e0c3b830e08f0c382ee820b082e0c20bb0c3830ec30e0c3b820b082eec30e0cb082e082c20bb082c38230ee083c23820bc30e0cbb082c820b2e830e03b08c20b830ee08c23b08c3830ec30e820b086eeeee⟩

def LowPriceR5B148I93S10P109 : Quote := Quote.make 5 (Fr.frac 93 55) (Fr.frac 47 27) LowPriceR5B148I93S10P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 594 leaves
def LowPriceR5B148I93S9P109Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 5499 5000, Fr.frac 383805 4194304, Fr.nat 0,
    0x3003bc0203bc200bc3bba802f028080eec0b0383080eee0383082ec20b0c383082ee03830ec0b080ee082c0e0c3bbbb02c20c3b80e0c0bb0c0b820b082eec20cb0e0c820b0ec0bb820b080ee080ec30e0c3bb0830ec20cb830e0c3b0c3830eee0c3830ec30e0c3b830e0c3b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbb082c3820b0ec20b820b0e082c3b082eee8300b8082ee03c3082e0c23bb0383082ec302e0382f082c30e0c3b820f0c3830eee83082e0c20bb082c308e0c3b820b0c380eeec30e0c3b0c3830ee0c3830ec30e0c3bb0c3830ec30e0c3b830e0c3b0c82ee0c3820bc30e0b830e0c3bc320b082e083c23bb082c3820b0ec23830e0cb0ee8308e0c3b082c20b823082ee08c30e0bb0c382c20b820b082ec3208f0e830e03b0c3831eeeeee⟩

def LowPriceR5B148I93S9P109 : Quote := Quote.make 5 (Fr.frac 93 55) (Fr.frac 47 27) LowPriceR5B148I93S9P109Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 443 leaves
def LowPriceR5B148I95S10P112Tree : PriceTree :=
  ⟨Fr.frac 9210733 500000000, Fr.frac 8771 10000, Fr.frac 18216795 134217728, Fr.nat 0,
    0xb000bbc20820c0bbc203cbba8080ef00e802802eec03b0c0b820b03830eee0c20b80f0380eec30e0c0bb02c20b820b082ee0c20b820b082ec20b080ee082c0e0bbbb082c20b830e02c20bb0c380b0eec20b2082cb820b082e082c20bb082c3820b0ee0c3830ec20b8320b082ec20b0e082c3bb0832c820b2ee80b0c20b83082ee083c3082e03bb0c20b83082ec20b082e0c2830ef082c20b820b082ee83082e0c23b0382c30a0b820b082eec20b082e082c20bb082c3830ee08c3820bc320cbb082c820b2e830e0b08c23830ee08c23b08c3830ec30e820b086eeeee⟩

def LowPriceR5B148I95S10P112 : Quote := Quote.make 5 (Fr.frac 95 53) (Fr.frac 24 13) LowPriceR5B148I95S10P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

-- 468 leaves
def LowPriceR5B148I95S9P112Tree : PriceTree :=
  ⟨Fr.frac 8373393 1000000000, Fr.frac 11567 10000, Fr.frac 383805 4194304, Fr.nat 0,
    0x3003bc003bc203c3bba802f08082ec308302ee03830ec0b03830ee080ec302e0c20bbbb02c20b80e0c3b0c380b082eec20b0e0c80b0ec3b83082e082c20bb082c20b820c3b0832ee082c0e0c3b80e03b0c3830eec30e0c3b0c832e0c3830ec320cbbb082c3820b0ec20b820b0e082c3b082eee8038082ee0c082e03bb0380ec0e082f0c20b83082ee80e03b082c0a03b820b0382eec30e0c3b0c3830ee0382c30e0bb0c3830ec320b8320b082ee082c20b830a0c3bc20b082e08c3bb082c38230ec238320cb0ee80e03b082c20b8308ee08c30e0bb082c20b820b082ec320f0e830e0b0c3831eeeeee⟩

def LowPriceR5B148I95S9P112 : Quote := Quote.make 5 (Fr.frac 95 53) (Fr.frac 24 13) LowPriceR5B148I95S9P112Tree
  (by decide) (by norm_num [Fr.frac]) (by norm_num [Fr.frac]) (AllColours.PricePilot.PriceTree.fast_ok (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
end AllColours.Bounded.Block
