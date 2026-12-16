module

public import OrdinaryDiversity.Finite

@[expose] public section

namespace FranklWang.Replay

def covered (a b : Nat) := ∀ n, a ≤ n → n < b → ∃ ps, check n ps = true

private theorem join {a b c} (x : covered a b) (y : covered b c) : covered a c := by
  intro n ha hc
  by_cases h : n < b
  · exact x n ha h
  exact y n (by omega) hc

private theorem single {n ps} (h : check n ps = true) : covered n (n+1) := by
  intro m hm he
  have e : m = n := by omega
  exact e.symm ▸ (show ∃ ps, check n ps = true from ⟨ps,h⟩)

theorem finite_range : covered 16 200 :=
  (join (join (join (join (join (join
    (join (single replay16) (single replay17))
    (join (single replay18)
    (join (single replay19) (single replay20)))) (join
    (join (single replay21)
    (join (single replay22) (single replay23)))
    (join (single replay24)
    (join (single replay25) (single replay26))))) (join (join
    (join (single replay27)
    (join (single replay28) (single replay29)))
    (join (single replay30)
    (join (single replay31) (single replay32)))) (join
    (join (single replay33)
    (join (single replay34) (single replay35)))
    (join (single replay36)
    (join (single replay37) (single replay38)))))) (join (join (join
    (join (single replay39) (single replay40))
    (join (single replay41)
    (join (single replay42) (single replay43)))) (join
    (join (single replay44)
    (join (single replay45) (single replay46)))
    (join (single replay47)
    (join (single replay48) (single replay49))))) (join (join
    (join (single replay50)
    (join (single replay51) (single replay52)))
    (join (single replay53)
    (join (single replay54) (single replay55)))) (join
    (join (single replay56)
    (join (single replay57) (single replay58)))
    (join (single replay59)
    (join (single replay60) (single replay61))))))) (join (join (join (join
    (join (single replay62) (single replay63))
    (join (single replay64)
    (join (single replay65) (single replay66)))) (join
    (join (single replay67)
    (join (single replay68) (single replay69)))
    (join (single replay70)
    (join (single replay71) (single replay72))))) (join (join
    (join (single replay73)
    (join (single replay74) (single replay75)))
    (join (single replay76)
    (join (single replay77) (single replay78)))) (join
    (join (single replay79)
    (join (single replay80) (single replay81)))
    (join (single replay82)
    (join (single replay83) (single replay84)))))) (join (join (join
    (join (single replay85) (single replay86))
    (join (single replay87)
    (join (single replay88) (single replay89)))) (join
    (join (single replay90)
    (join (single replay91) (single replay92)))
    (join (single replay93)
    (join (single replay94) (single replay95))))) (join (join
    (join (single replay96)
    (join (single replay97) (single replay98)))
    (join (single replay99)
    (join (single replay100) (single replay101)))) (join
    (join (single replay102)
    (join (single replay103) (single replay104)))
    (join (single replay105)
    (join (single replay106) (single replay107)))))))) (join (join (join (join (join
    (join (single replay108) (single replay109))
    (join (single replay110)
    (join (single replay111) (single replay112)))) (join
    (join (single replay113)
    (join (single replay114) (single replay115)))
    (join (single replay116)
    (join (single replay117) (single replay118))))) (join (join
    (join (single replay119)
    (join (single replay120) (single replay121)))
    (join (single replay122)
    (join (single replay123) (single replay124)))) (join
    (join (single replay125)
    (join (single replay126) (single replay127)))
    (join (single replay128)
    (join (single replay129) (single replay130)))))) (join (join (join
    (join (single replay131) (single replay132))
    (join (single replay133)
    (join (single replay134) (single replay135)))) (join
    (join (single replay136)
    (join (single replay137) (single replay138)))
    (join (single replay139)
    (join (single replay140) (single replay141))))) (join (join
    (join (single replay142)
    (join (single replay143) (single replay144)))
    (join (single replay145)
    (join (single replay146) (single replay147)))) (join
    (join (single replay148)
    (join (single replay149) (single replay150)))
    (join (single replay151)
    (join (single replay152) (single replay153))))))) (join (join (join (join
    (join (single replay154) (single replay155))
    (join (single replay156)
    (join (single replay157) (single replay158)))) (join
    (join (single replay159)
    (join (single replay160) (single replay161)))
    (join (single replay162)
    (join (single replay163) (single replay164))))) (join (join
    (join (single replay165)
    (join (single replay166) (single replay167)))
    (join (single replay168)
    (join (single replay169) (single replay170)))) (join
    (join (single replay171)
    (join (single replay172) (single replay173)))
    (join (single replay174)
    (join (single replay175) (single replay176)))))) (join (join (join
    (join (single replay177) (single replay178))
    (join (single replay179)
    (join (single replay180) (single replay181)))) (join
    (join (single replay182)
    (join (single replay183) (single replay184)))
    (join (single replay185)
    (join (single replay186) (single replay187))))) (join (join
    (join (single replay188)
    (join (single replay189) (single replay190)))
    (join (single replay191)
    (join (single replay192) (single replay193)))) (join
    (join (single replay194)
    (join (single replay195) (single replay196)))
    (join (single replay197)
    (join (single replay198) (single replay199)))))))))

end FranklWang.Replay
