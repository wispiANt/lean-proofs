module

public import Compact
public import PositiveGrid

@[expose] public section

-- Proposed by six.py. Each tree is checked in the kernel.
namespace TwoColours.Six
open Reduced Reduced.Fr
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private def plan7 : Tree := unpack (Fr.frac 2563 4096)
  0xec0300eef002c3b02eea02082fc0c03ba0c3082e0c0e03bbb0383080eec0b082e0c38302ec30e02c3bb8203b0c38302ee02c3082e820b082ef082c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b0eeec20b0a0c832c0bb0ca0c3830ec20b830e0cb082ec20bba083c20b0380ee083c0e0bb830380ee0c23bc3082e0c20bb0c282c30e820b082ee0c3830ec20b08e0c3bb0c82c38320cbc20ba083c30e0b80e0bc20b0e08c27bbbb

theorem price7 : ∀ ρ ∈ Set.Icc (Fr.frac 2563 4096).val (Fr.frac 2675 4096).val,
    FreeBound 5 ρ (Fr.frac 47453 524288).val (Fr.frac 3691 8192).val := by
  exact positive_bound (T := plan7) (d := (Fr.frac 315461 1048576)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan8 : Tree := unpack (Fr.frac 2673 4096)
  0xec0300eef002c3b02eea02082fc0c0ba0c082e0c203bbb0383080eec0b082e0c38302ec30e02c0bbb820b0c3830ee0c30e83082ef02c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b082eeec20b0ca0c830ec20bb0ca02c3820b0ec20b830e0c3b082ec20bba083c30380ee0c20bb830380ee0c23bc3082e0c20bb0282c230e820b082ee0c3830ec20b082e0c3bb0c832c20b8320cbc20ba083c30e0b80e0bc20b02e083c27bbbb

theorem price8 : ∀ ρ ∈ Set.Icc (Fr.frac 2673 4096).val (Fr.frac 2789 4096).val,
    FreeBound 5 ρ (Fr.frac 10615 131072).val (Fr.frac 961 2048).val := by
  exact positive_bound (T := plan8) (d := (Fr.frac 74601 262144)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan9 : Tree := unpack (Fr.frac 2787 4096)
  0xec03002eef02032c0bb032eea002fc003ba0c082e0c0e03bbb0383080eec03b0830ee0c383082ec0b082e082c20bbb8203b0c38302ee02c3082e820b0280eef082c20c3b80e03b0c3830eec30e0c3b0c830ee0c3830ec30e0c3bb80e03b0c3830ee0382c30e03bb0c3830ec30e0c3b830e0cb0c82eeec20c3b0ca02c3820b02ec20cbb02ca082c20b820b082ec320cb820b082e082c3b0c832ec320cbba03c30380ee0c0e03bb830280ee0c23bc20b082e0c20bb0c2830ec20b082e80e0b0c282ee0c20b830ec20b082e08c23bb08c3830ec20b820b0a0c3bc320cba0382c30e0b830a0bc320b082e082c27bbbb

theorem price9 : ∀ ρ ∈ Set.Icc (Fr.frac 2787 4096).val (Fr.frac 1453 2048).val,
    FreeBound 5 ρ (Fr.frac 37467 524288).val (Fr.frac 3943 8192).val := by
  exact positive_bound (T := plan9) (d := (Fr.frac 140155 524288)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan10 : Tree := unpack (Fr.frac 363 512)
  0xec0300eef0202c0bb032eea00fc00ba003a020bbb038302ec0b0830ee03830ec302e082c20bbb80b03830ee083c30e0c3bb0c20b80b080eec20b082e0c3830ec30e0c3bb820b0382e082c20bb0c3830ec30e0cb820b082eeec20c3b0c3a02c3820b02ec320cbb082ca082c20b820b082ec320cb820b082e082c23b0c832ec320cbba0c3080ee0c20bb830280ee0c23bc3082e0c20bb0c20b820bc20b082e08c23ba0c23830ec20b082e0c23bb08c3830ec320b83208f082ec320cba0382c30e03b830a0bc320b0ca082c21bbbbb

theorem price10 : ∀ ρ ∈ Set.Icc (Fr.frac 363 512).val (Fr.frac 3003 4096).val,
    FreeBound 5 ρ (Fr.frac 66945 1048576).val (Fr.frac 4109 8192).val := by
  exact positive_bound (T := plan10) (d := (Fr.frac 264947 1048576)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan11 : Tree := unpack (Fr.frac 3001 4096)
  0xec0300eef02030ec0bb032eea00fc00ba003a020bbb08302ec3080ee03830ec302e082c20bbb80b080ee083c30e0c3bb0c0b83082ec20b0830ee03830ec30e0c3bb83082e0c20bb0c3830ec30e0c3b830e0b0c382eeec20c3b02c3a02c0b820b082ec320c3bb0832ca0832c20b830e0c3b082ec20b0e082c3b830e0cb082e082c20bb08c3832ec20b2082cbba0c082e0c20bb80280ee020bbc3082e0c20bb0c20b820bc20b082e08c23ba0c3830ec20b082e08c20bbb082c238230ec320cb830e082f082ec320cba0382c30e03b830a0bc30e0cb0ca082c21bbbbb

theorem price11 : ∀ ρ ∈ Set.Icc (Fr.frac 3001 4096).val (Fr.frac 3103 4096).val,
    FreeBound 5 ρ (Fr.frac 14739 262144).val (Fr.frac 4285 8192).val := by
  exact positive_bound (T := plan11) (d := (Fr.frac 248635 1048576)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


end TwoColours.Six
