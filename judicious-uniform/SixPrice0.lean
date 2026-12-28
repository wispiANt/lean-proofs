module

public import Compact
public import PositiveGrid

@[expose] public section

-- Proposed by six.py. Each tree is checked in the kernel.
namespace TwoColours.Six
open Reduced Reduced.Fr
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private def plan0 : Tree := unpack (Fr.frac 621 4096)
  0xa8032a03c30c3a03c20c7bbbf

theorem price0 : ∀ ρ ∈ Set.Icc (Fr.frac 621 4096).val (Fr.frac 1437 4096).val,
    FreeBound 5 ρ (Fr.frac 115051 524288).val (Fr.frac 2475 4096).val := by
  exact positive_bound (T := plan0) (d := (Fr.frac 245601 524288)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan1 : Tree := unpack (Fr.frac 1435 4096)
  0xf02ea0200bb0c3830a0c3bc20cba82083f00e80ec30e0c3b082e830e082f082c32820f09eeef

theorem price1 : ∀ ρ ∈ Set.Icc (Fr.frac 1435 4096).val (Fr.frac 1807 4096).val,
    FreeBound 5 ρ (Fr.frac 91891 524288).val (Fr.frac 3731 8192).val := by
  exact positive_bound (T := plan1) (d := (Fr.frac 219493 524288)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan2 : Tree := unpack (Fr.frac 1805 4096)
  0x2c00ef032ea0c03a02c0e0c0bbb00ec20c3b8302e0380ef02c3820f0eec0b2082cba82082f0c3082e830282ec0e03b082e082c20bb0c83c3a83082e0282f0c282c32820b086eeef

theorem price2 : ∀ ρ ∈ Set.Icc (Fr.frac 1805 4096).val (Fr.frac 1009 2048).val,
    FreeBound 5 ρ (Fr.frac 159815 1048576).val (Fr.frac 427 1024).val := by
  exact positive_bound (T := plan2) (d := (Fr.frac 409363 1048576)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan3 : Tree := unpack (Fr.frac 63 128)
  0xec0302ef00cb2ea0c30c03ba082c30380ee082c0e0c3bbb0c380b0830eec0b0e0830ec20bb80e082f0c380b082ee082c30a0c3b820b0c82ef0c3830ec320cb830e082f0c832eec320cb2082c820b2c3ba80e082f082c20b0c3830ee820b0c0e830eec20b082e0c20bb082c23820b0ee0c3830ec30e0cbb0c820bc3a820b0382e0282f0c2830ec230e820b086eeef

theorem price3 : ∀ ρ ∈ Set.Icc (Fr.frac 63 128).val (Fr.frac 1103 2048).val,
    FreeBound 5 ρ (Fr.frac 139843 1048576).val (Fr.frac 1661 4096).val := by
  exact positive_bound (T := plan3) (d := (Fr.frac 191465 524288)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan4 : Tree := unpack (Fr.frac 551 1024)
  0x2ec03032ef00cb2ea080e082fc30c20c3ba082c30280ee082c30e0c3bbb0c0b803b03830eec0b02e0c3830ec20c3bb830e0c3b02c20b820b082ee082c20f082e820b0c3830eef082c0b820b082ec30e0c3b820b082e083c3b0c3830eeec32082cb0a082c3820b0ec3ba03820bc20b0c3830ee083c30e03bb820b0c380ee0282fc20b0382e08c20bb082c32820b08ee0c23830ec230e0c3bb082c3820bc0ba083c20b820bc20b0e0c7bbbb

theorem price4 : ∀ ρ ∈ Set.Icc (Fr.frac 551 1024).val (Fr.frac 2325 4096).val,
    FreeBound 5 ρ (Fr.frac 31965 262144).val (Fr.frac 1655 4096).val := by
  exact positive_bound (T := plan4) (d := (Fr.frac 91539 262144)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan5 : Tree := unpack (Fr.frac 2323 4096)
  0x2ec00b0830eef002c3b0eea080e082fc303c20c0bba082c0b00e8302ee082c3082e0c20bbbb0c03b820c3b0c0b80b082eec20c3b0832e02c0b820b082ec30e082c0bbb8302e0c20bb080ec30e0c3b830e0c3b0c3830eee0380ec30e082f0c3830ee80e03b08c20b83082eef0c3830ec320c3b830e0c3b0c3830eec20b082e082c20bb830e0c3b0c3830ee0c3820bc320bb082c20b820b0eeec0b0a0832c3b0a0c832c38320cb0ec20bba03820bc20b0c20b8308ee083c30e03bb820b0c2380ee0c23bc0e0b0c23830ee082c0e0bb0c3830ec230e8320b082ee08c20b830ec20b08e08c3bb0c82c38320bc20ba0c383c30e0b80e0bc20b0e08c27bbbb

theorem price5 : ∀ ρ ∈ Set.Icc (Fr.frac 2323 4096).val (Fr.frac 153 256).val,
    FreeBound 5 ρ (Fr.frac 115877 1048576).val (Fr.frac 105 256).val := by
  exact positive_bound (T := plan5) (d := (Fr.frac 10893 32768)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan6 : Tree := unpack (Fr.frac 1223 2048)
  0x2ec00b0830eef002c3b0eea082082fc0c20c3ba02c30280ee082c302e0c20bbbb0c0b8203b0c383082eec20c3b0830ee02c0b820b082ec0b0e082c20bbb830e0c0bb082c0e0c3b80e03b0c3830eee0380ec0e0f0c3830ee80e03b0c20b8308eef0c3830ec30e0c3b830e0c3b0c3830eec20cb082e0c832c20bb830e0c3b0c3830ee0c3820bc30e0bb0c832c20b820b082eeec20b0a0c832c0bb0ca0c3830ec20b830e0cb082ec20bba0820bc20b0c23830ee083c30e03bb820b0c2380ee0c23bc20b0c3830ee082c0e0bb08c3830ec20f0e830e0b082ee08c20b830ec20b082e08c3bb0c82c38320cbc20ba0c383c30e0b80e0bc20b0e08c27bbbb

theorem price6 : ∀ ρ ∈ Set.Icc (Fr.frac 1223 2048).val (Fr.frac 2565 4096).val,
    FreeBound 5 ρ (Fr.frac 26223 262144).val (Fr.frac 3481 8192).val := by
  exact positive_bound (T := plan6) (d := (Fr.frac 331643 1048576)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


end TwoColours.Six
