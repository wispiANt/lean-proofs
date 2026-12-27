module

public import Compact
public import PositiveGrid

@[expose] public section

-- Proposed by six.py. Each tree is checked in the kernel.
namespace TwoColours.Six
open Reduced Reduced.Fr
set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

private def plan21 : Tree := unpack (Fr.frac 505 512)
  0x30302eeea000ec0e03802ef080ec302e02c0e0c0bbb8302e00e8302ef03830ec0b080ee080ec30e0c3bb8302e0c20bb03830ec30e0c3b830e0c3b0c383082eeeeea00bc203b0c20b80b0380eec3082e0c20bb00e830ec30e0c3b0c20b820b082ee830e0c3b082c20f082e820b0c3830eeee02c203b820b0380eec302e0c20bb082c30e0c3b8203b0c3830eee0c20b83082ec0e03b0c3830ee0380ec30e0c3bbbba020b830380eec30c3a02c0a03bb082c30e0c3b80e0c3b0c0b83082eec0b082e082c203bb0c3830ec30e0c3b830e0c3b0c3830eee082c0e0c3b8203b0c3830eec30e0c3b0c3830ee0c383082ec20b082e082c20bbbba082c0e0c20bb8203b0c20b820b082eec20b02c20ba080ec303a0c20bbb03830ec30e0c3b830e0c3b0c20b820b082eec0b082e082c20bb082c20b8203b082ee082c203b8203b0c3830eec30e0c3b0c3830ee0c3830ec30e0c3bbba03830ec0b082e082c20bb8302e0c20bb082c0e03b820b0c3830eeec0a03b082c203ba0c3830ec0b0c3a082c20bbb0c3830ec30e0c3b830e0c0bb0c0b820b082eec30e02c0bb0c380b02ee082c20b820b0830eec20b082e082c20bbba0c0b83082ec20b082e082c0e03bb820b082e082c20bb082c30e0c3b820b0c3830eeec0e0c3b083c203ba0c3830ec3082e082c20bbb03830ec30e0c3b830e082f0c3830eec30e0c3b0c832e0c3830ec320c3bba0c0b83082ec20b082e082c20bb83082e0c23b082c20b823082eec20b0830ee0380ec30e0c3bb02c3830a0c3bc30e082c3ba082c30e0c3b820b0c382ec30e0c3b0c830ee0c380ec30e0c27bbbbbbbbbb

theorem price21 : ∀ ρ ∈ Set.Icc (Fr.frac 505 512).val (Fr.frac 2043 2048).val,
    FreeBound 5 ρ (Fr.frac 5 524288).val (Fr.frac 5199 4096).val := by
  exact positive_bound (T := plan21) (d := (Fr.frac 1619 524288)) (by decide)
    (by norm_num [frac]) (by norm_num [frac]) (by norm_num [frac])
    (by norm_num [frac]) (by decide +kernel)


end TwoColours.Six
