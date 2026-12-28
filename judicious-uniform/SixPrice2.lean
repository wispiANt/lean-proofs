module

public import Compact
public import PositiveGrid

@[expose] public section

-- Proposed by six.py. Each tree is checked in the kernel.
namespace TwoColours.Six
open Reduced Reduced.Fr
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private def plan12 : Tree := unpack (Fr.frac 3101 4096)
  0xec03c0c0bbb02030ec0c3bb080b2eea00fc03a003a020bbb08302ec3080ee080ec3082e082c20c3bbb83080ee083c30e0c3bb0c0b83082ec0e03b0c3830ee0c3830ec30e0c20bbb80b0380ee082c0e0bb0c3830ec3082e0c3b830e0c3b0c3830eeeec202f0830ee082c20b830e0c3b0c830eef082c0b830e082f0832ee0c3830ec30e0c3b80b0e082c3b0c3830eec20cb082e0c832c20bb820b0e0c3b0c3830ee0c3830ec30e0cbb0c82c23820b0eef0c832c3832082f0eea0c082e0c20bb80280ee020bbc3082e0c20bb0c20b80e0bc30e03b0c3830ee083c20bba0c20b830ec20b0382e082c20bbb0c382c20b820b082ec20b0e0c3b8230e082f0c832ec20b208cba0c382c308e0c3b830a0bc230e0c3b0c3a082c21bbbbb

theorem price12 : ∀ ρ ∈ Set.Icc (Fr.frac 3101 4096).val (Fr.frac 807 1024).val,
    FreeBound 5 ρ (Fr.frac 49303 1048576).val (Fr.frac 4507 8192).val := by
  exact positive_bound (T := plan12) (d := (Fr.frac 227371 1048576)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan13 : Tree := unpack (Fr.frac 1613 2048)
  0x2c0c03bb002c0bb080b2eea03c03a0203bb00ec02e02c0e0c3bb830e0c20bb080ec302e0c20bb830e0c3b0c20b83082eeec0f02e0c0b820b082ef02c382082f082ee082c20b820b082ec20b0e082c20bb820b082e082c20bb082c3820b0eef0c832c380f0e0c82f0eea002e020bb80282e020bbc0e03b0c3820bc3082e0c3ba0380ec23082e0c20bbb082c20b82308ec230e0c3b830e082f0c832ec20b2082cba0382c30e0c3b830a0bc230e0c3b0c3a082c21bbbbb

theorem price13 : ∀ ρ ∈ Set.Icc (Fr.frac 1613 2048).val (Fr.frac 1667 2048).val,
    FreeBound 5 ρ (Fr.frac 20657 524288).val (Fr.frac 2447 4096).val := by
  exact positive_bound (T := plan13) (d := (Fr.frac 26017 131072)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan14 : Tree := unpack (Fr.frac 833 1024)
  0x2c0c03bb002c0bb080b2eea0c0a020bb02c0e0c20bb80e0c3b02c0e0c3b8203b0c3830eeec30e038302ef02c382082f0832ee02c20b820b082ec20b082e082c20bb820b082e082c20bb082c20b820b08eef0c80b0ec3820f0e0c832f0eea00e03b803a020bbc0e03b0383c30e0c3ba0380ec3082e0c23bb082c20b8308ec20b0e0c3b830e082f0c3832ec320b2082c3ba082c30e0c3b82308ec2308e0c3b083c3a0c382c320dbbbbb

theorem price14 : ∀ ρ ∈ Set.Icc (Fr.frac 833 1024).val (Fr.frac 3443 4096).val,
    FreeBound 5 ρ (Fr.frac 33325 1048576).val (Fr.frac 2649 4096).val := by
  exact positive_bound (T := plan14) (d := (Fr.frac 46733 262144)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan15 : Tree := unpack (Fr.frac 3441 4096)
  0xc00bb00c0bb080b0eeea0200bb0c203b8203b0c20b80b0380eeec0e080ef0c3820f082ee0c38302ec20b082e082c20bb83082e0c20bb082c20b820b082eef0c3820b0ec0b820f0e0c832f082eea020b803a020bbc20b083c30e03ba082c3082e0c3bb0c20b830ec20b08e08c3b830e082f0c3830eec320cb0e0c82c3ba082c30e0c3b823082ec23082e0c3b083c3a0c382c30e0c7bbbbb

theorem price15 : ∀ ρ ∈ Set.Icc (Fr.frac 3441 4096).val (Fr.frac 889 1024).val,
    FreeBound 5 ρ (Fr.frac 25337 1048576).val (Fr.frac 5823 8192).val := by
  exact positive_bound (T := plan15) (d := (Fr.frac 40749 262144)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan16 : Tree := unpack (Fr.frac 1777 2048)
  0x3b00c3b080b0eeea003b003b80b0c383082eec202f0c380f082ee080ec302e0c20bb830e0c3b0c20b820b082eef0c3820b02ec20cb832082f082e082c3820b0ef0c832eea020b80a020bbc0b02c20ba082c30a0c3bb0c3830ec23082e0c20bb830e0c3b0c3830eec230e0c3b082e0c3832c20bba082c30e03b8230382ec230c3a0c23b0c82c20ba0c380ec30a0c27bbbbb

theorem price16 : ∀ ρ ∈ Set.Icc (Fr.frac 1777 2048).val (Fr.frac 459 512).val,
    FreeBound 5 ρ (Fr.frac 4337 262144).val (Fr.frac 6511 8192).val := by
  exact positive_bound (T := plan16) (d := (Fr.frac 16859 131072)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


end TwoColours.Six
