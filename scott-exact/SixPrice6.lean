module

public import Compact
public import PositiveGrid

@[expose] public section

-- Proposed by six.py. Each tree is checked in the kernel.
namespace TwoColours.Six
open Reduced Reduced.Fr
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private def plan23 : Tree := unpack (Fr.frac 4149 4096)
  0x300eee800bf02c0e080ef00ec0e0c0bb830e0280ef080ec30e0c3b830e0c3b0c38302eeee802e00b8080eef0c20b83080eec0e0c0bb082c3082e820b0c2830eee0c20b83082ec0e03b0c3830ee0c3830ec30e0c3bbb820f038302ee02c0e03b820b038302eef082c0e03b820b0c3830eec30e0c3b0c3830ee0c380b082ec0b02e082c20bbb80e082f0c383082ee082c30e0c3b820b0c3830eef082c20b820b080eec20b082e0830ec20bb80e082f0c3830ee082c20b8308ef0c3830ec320cb830e082f0c3831eeeeeeee

theorem price23 : ∀ ρ ∈ Set.Icc (Fr.frac 4149 4096).val (Fr.frac 2143 2048).val,
    FreeBound 5 ρ (Fr.frac 139 524288).val (Fr.frac 2799 2048).val := by
  exact positive_bound (T := plan23) (d := (Fr.frac 17073 1048576)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan24 : Tree := unpack (Fr.frac 1071 1024)
  0x30302eee803f00ec0e03802ef080ec30e02c3b8302e00e830ef0832c20b830e0c3b082eee802e020b8082ef0c20b80b0380eec30e0c3b082c2820b0ee0c0b83082ec20b0e082c3bb820f0c3830ee0c20b8308ef0c20b8308ec20b0e082c3b830e082f082c3820f086eeeeee

theorem price24 : ∀ ρ ∈ Set.Icc (Fr.frac 1071 1024).val (Fr.frac 2551 2048).val,
    FreeBound 5 ρ (Fr.frac 3227 1048576).val (Fr.frac 12343 8192).val := by
  exact positive_bound (T := plan24) (d := (Fr.frac 29085 524288)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


private def plan25 : Tree := unpack (Fr.frac 1275 1024)
  0x1eee

theorem price25 : ∀ ρ ∈ Set.Icc (Fr.frac 1275 1024).val (Fr.frac 2907 2048).val,
    FreeBound 5 ρ (Fr.frac 72993 1048576).val (Fr.frac 3633 1024).val := by
  exact positive_bound (T := plan25) (d := (Fr.frac 17291 65536)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


end TwoColours.Six
