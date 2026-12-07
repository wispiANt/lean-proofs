module

public import Diamond6.LinkBlock0
public import Diamond6.LinkBlock1
public import Diamond6.LinkBlock2
public import Diamond6.LinkBlock3
public import Diamond6.LinkBlock4
public import Diamond6.LinkBlock5
public import Diamond6.LinkBlock6
public import Diamond6.LinkBlock7
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Diamond6

private theorem checkBlocks (hi : Fin 8) (mid : Fin 16) (lo : Fin 256) :
    maskCertificate (4096 * hi.val + 256 * mid.val + lo.val) := by
  fin_cases hi
  · exact checkBlock0 mid lo
  · exact checkBlock1 mid lo
  · exact checkBlock2 mid lo
  · exact checkBlock3 mid lo
  · exact checkBlock4 mid lo
  · exact checkBlock5 mid lo
  · exact checkBlock6 mid lo
  · exact checkBlock7 mid lo

theorem checkMasks (m : ℕ) (hm : m < 32768) : maskCertificate m := by
  let hi : Fin 8 := ⟨m / 4096, by omega⟩
  let mid : Fin 16 := ⟨m % 4096 / 256, by omega⟩
  let lo : Fin 256 := ⟨m % 4096 % 256, by omega⟩
  have he : 4096 * hi.val + 256 * mid.val + lo.val = m := by dsimp [hi, mid, lo]; omega
  simpa only [he] using checkBlocks hi mid lo

end Diamond6
