module

public import Compact
public import PositiveGrid

@[expose] public section

-- Proposed by six.py. Each tree is checked in the kernel.
namespace TwoColours.Six
open Reduced Reduced.Fr
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private def plan17 : Tree := unpack (Fr.frac 1835 2048)
  0x3b003b080b02eeea00b00b830380eec0f038302ee02c0e0c3b8203b0c383082eef0c3820b082ec3202cb830e082f0c830ee082c20b820b082ef082c820f2eea0380a03bc30c20ba0c0a03bb03830ec3082e0c20bb830e0c3b0c3830eec20b082e082c20bb0c832e082c238230ec320cbba0c0e03b8230380eec20b0c3a082c20bb0c3830ec320cba08c20b830ec20b0ca08c21bbbbbb

theorem price17 : ∀ ρ ∈ Set.Icc (Fr.frac 1835 2048).val (Fr.frac 237 256).val,
    FreeBound 5 ρ (Fr.frac 4685 524288).val (Fr.frac 7431 8192).val := by
  exact positive_bound (T := plan17) (d := (Fr.frac 99121 1048576)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan18 : Tree := unpack (Fr.frac 1895 2048)
  0xb00b0302eeea03038080eec300ee0c203b820b03830eef0c383080eec0b0e0832c3b8203b0c3830ee02c30e820b082ef0c3830ec0b830e0c3b082eeea08203bc03a0203bb080ec30e0c3b80e03b0c0b83082eec20b082e082c20bb082c2820b0ee082c20b820b082ec20b0e082c3bba0c0e03b830380eec20b0c20ba082c0a0bb082c20b820b082ec20b0e082c3ba082c20b823082ec30a0c3b082c3a0382c30a0c7bbbbbb

theorem price18 : ∀ ρ ∈ Set.Icc (Fr.frac 1895 2048).val (Fr.frac 1947 2048).val,
    FreeBound 5 ρ (Fr.frac 2015 524288).val (Fr.frac 4229 4096).val := by
  exact positive_bound (T := plan18) (d := (Fr.frac 65005 1048576)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan19 : Tree := unpack (Fr.frac 973 1024)
  0x3030302eeea00802ec302e00b83080eef038302ec302e080ec20cbb80b03830ee0c30e83082ef0c3830ec320cb83082e03c20bb0c80b2eeea0820bc0a020bb02c0e03b820b0c38302eec20b082e082c20bb0c3830ec20f2830e0c3b0c832ee082c0e03b820b03830eec30e0c3b0c832e0c3830ec320cbbba0203b830380eec20b0c20ba082c0a03bb080ec30e0c3b80e0c3b0c3830eec30e0c3b0c832e0c3830ec320cbba082c30e0c3b820b0c3830eec20b0c3a082c20bb0c3830ec320cba082c20b8308ec20b0c3a082c21bbbbbbb

theorem price19 : ∀ ρ ∈ Set.Icc (Fr.frac 973 1024).val (Fr.frac 1989 2048).val,
    FreeBound 5 ρ (Fr.frac 1351 1048576).val (Fr.frac 9421 8192).val := by
  exact positive_bound (T := plan19) (d := (Fr.frac 18819 524288)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan20 : Tree := unpack (Fr.frac 497 512)
  0x30300eeeea000ec0e0383082ef0830ec302e080ec30e0c0bbb83080ee0c30e83082ef0c38302ec0b082e080ec20cbb80b082e083c0e0c3bb0c3830ec320cb830e0c3b0c832eeeea00bc0a00bb0c0e03b820b03830eec3080ee02c0e03bb0c3830ec30e082f0c832e830e0c0bb082c20b820b082eee082c0e0c3b820b0c3830eec3082e0c20bb082c20b820b082ee0c20b820b082ec20b082e082c20bbbba020b830380eec30c20ba082c0a03bb0380ec30e0c3b830e0c3b0c20b83082eec20b082e082c20bb082c20b820b082ee082c20b820b080eec20b082e0830ec20bbba082c302e0c20bb820b0c20b83082eec20b082c20ba080ec30a0c20bbb0380ec30e0c3b830e0c3b0c3830eec30e0c3b0832e0c3830ec320cbba0380ec3082e0c20bb80e03b0c20b830eec20b0c3a082c20bb0c3830ec320cba082c20b82308ec20b0c3a082c21bbbbbbbb

theorem price20 : ∀ ρ ∈ Set.Icc (Fr.frac 497 512).val (Fr.frac 2021 2048).val,
    FreeBound 5 ρ (Fr.frac 139 524288).val (Fr.frac 9969 8192).val := by
  exact positive_bound (T := plan20) (d := (Fr.frac 17073 1048576)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


end TwoColours.Six
