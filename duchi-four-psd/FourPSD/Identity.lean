module

public import FourPSD.Blocks
public import FourPSD.Tables

@[expose] public section

namespace Four.Cert
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def signed : Expr :=
  ((((((((11471688 : ℤ) • (e 1 1 35 - e 1 0 0)
   + (47401392 : ℤ) • (e 1 2 34 - e 1 0 0)
  ) + ((17138472 : ℤ) • (e 1 3 33 - e 1 0 0)
   + (-3483732 : ℤ) • (e 1 32 32 - e 1 0 0)
  )) + (((10160808 : ℤ) • (e 2 1 35 - e 2 0 0)
   + (42586032 : ℤ) • (e 2 2 34 - e 2 0 0)
  ) + ((17376648 : ℤ) • (e 2 3 33 - e 2 0 0)
   + (-21884196 : ℤ) • (e 2 32 32 - e 2 0 0)
  ))) + ((((154894464 : ℤ) • (e 3 1 35 - e 3 0 0)
   + (224002944 : ℤ) • (e 3 2 34 - e 3 0 0)
  ) + ((235576704 : ℤ) • (e 3 3 33 - e 3 0 0)
   + (117118080 : ℤ) • (e 3 32 32 - e 3 0 0)
  )) + (((181574016 : ℤ) • (e 4 1 35 - e 4 0 0)
   + (727835136 : ℤ) • (e 4 2 34 - e 4 0 0)
  ) + ((280396416 : ℤ) • (e 4 3 33 - e 4 0 0)
   + (-301946304 : ℤ) • (e 4 32 32 - e 4 0 0)
  )))) + (((((-33685632 : ℤ) • (e 5 1 35 - e 5 0 0)
   + (98967552 : ℤ) • (e 5 2 34 - e 5 0 0)
  ) + ((118128384 : ℤ) • (e 5 3 33 - e 5 0 0)
   + (54642624 : ℤ) • (e 5 32 32 - e 5 0 0)
  )) + (((177952896 : ℤ) • (e 6 1 35 - e 6 0 0)
   + (360121728 : ℤ) • (e 6 2 34 - e 6 0 0)
  ) + ((114614016 : ℤ) • (e 6 3 33 - e 6 0 0)
   + (60017280 : ℤ) • (e 6 32 32 - e 6 0 0)
  ))) + ((((31379712 : ℤ) • (e 7 1 35 - e 7 0 0)
   + (109347840 : ℤ) • (e 7 2 34 - e 7 0 0)
  ) + ((115927680 : ℤ) • (e 7 3 33 - e 7 0 0)
   + (57936384 : ℤ) • (e 7 32 32 - e 7 0 0)
  )) + (((429658336 : ℤ) • (e 8 1 35 - e 8 0 0)
   + (415011792 : ℤ) • (e 8 2 34 - e 8 0 0)
  ) + ((181998720 : ℤ) • (e 8 3 33 - e 8 0 0)
   + ((-113792592 : ℤ) • (e 8 32 32 - e 8 0 0)
   + (132440384 : ℤ) • (e 9 1 35 - e 9 0 0)
  )))))) + ((((((480079680 : ℤ) • (e 9 2 34 - e 9 0 0)
   + (157785600 : ℤ) • (e 9 3 33 - e 9 0 0)
  ) + ((-397838592 : ℤ) • (e 9 32 32 - e 9 0 0)
   + (266111616 : ℤ) • (e 10 1 35 - e 10 0 0)
  )) + (((31824960 : ℤ) • (e 10 2 34 - e 10 0 0)
   + (145572480 : ℤ) • (e 10 3 33 - e 10 0 0)
  ) + ((66777408 : ℤ) • (e 10 32 32 - e 10 0 0)
   + (114439296 : ℤ) • (e 11 1 35 - e 11 0 0)
  ))) + ((((240108288 : ℤ) • (e 11 2 34 - e 11 0 0)
   + (103688832 : ℤ) • (e 11 3 33 - e 11 0 0)
  ) + ((-223744128 : ℤ) • (e 11 32 32 - e 11 0 0)
   + (276835200 : ℤ) • (e 12 1 35 - e 12 0 0)
  )) + (((230068992 : ℤ) • (e 12 2 34 - e 12 0 0)
   + (301972608 : ℤ) • (e 12 3 33 - e 12 0 0)
  ) + ((-449313984 : ℤ) • (e 12 32 32 - e 12 0 0)
   + (268553088 : ℤ) • (e 13 1 35 - e 13 0 0)
  )))) + (((((719945856 : ℤ) • (e 13 2 34 - e 13 0 0)
   + (228622848 : ℤ) • (e 13 3 33 - e 13 0 0)
  ) + ((119955840 : ℤ) • (e 13 32 32 - e 13 0 0)
   + (-1007319600 : ℤ) • (e 0 (dA 0) (tA 1) - e 0 (dA 1) (tA 0))
  )) + (((4799324352 : ℤ) • (e 0 (dA 0) (tA 2) - e 0 (dA 2) (tA 0))
   + (1040782320 : ℤ) • (e 0 (dA 1) (tA 2) - e 0 (dA 2) (tA 1))
  ) + ((-633958256 : ℤ) • (e 0 (dA 0) (tA 3) - e 0 (dA 3) (tA 0))
   + (481762176 : ℤ) • (e 0 (dA 1) (tA 3) - e 0 (dA 3) (tA 1))
  ))) + ((((460668672 : ℤ) • (e 0 (dA 2) (tA 3) - e 0 (dA 3) (tA 2))
   + (1380438336 : ℤ) • (e 0 (dA 0) (tA 4) - e 0 (dA 4) (tA 0))
  ) + ((105695808 : ℤ) • (e 0 (dA 1) (tA 4) - e 0 (dA 4) (tA 1))
   + (265998720 : ℤ) • (e 0 (dA 2) (tA 4) - e 0 (dA 4) (tA 2))
  )) + (((-30314496 : ℤ) • (e 0 (dA 3) (tA 4) - e 0 (dA 4) (tA 3))
   + (844136448 : ℤ) • (e 0 (dA 0) (tA 5) - e 0 (dA 5) (tA 0))
  ) + ((-119503872 : ℤ) • (e 0 (dA 1) (tA 5) - e 0 (dA 5) (tA 1))
   + ((-267356160 : ℤ) • (e 0 (dA 2) (tA 5) - e 0 (dA 5) (tA 2))
   + (343883904 : ℤ) • (e 0 (dA 3) (tA 5) - e 0 (dA 5) (tA 3))
  ))))))) + (((((((111628032 : ℤ) • (e 0 (dA 4) (tA 5) - e 0 (dA 5) (tA 4))
   + (1202968560 : ℤ) • (e 0 (dB 0) (tB 1) - e 0 (dB 1) (tB 0))
  ) + ((2540536320 : ℤ) • (e 0 (dB 0) (tB 2) - e 0 (dB 2) (tB 0))
   + (-305957568 : ℤ) • (e 0 (dB 1) (tB 2) - e 0 (dB 2) (tB 1))
  )) + (((-788412864 : ℤ) • (e 0 (dB 0) (tB 3) - e 0 (dB 3) (tB 0))
   + (1185624112 : ℤ) • (e 0 (dB 1) (tB 3) - e 0 (dB 3) (tB 1))
  ) + ((219085712 : ℤ) • (e 0 (dB 2) (tB 3) - e 0 (dB 3) (tB 2))
   + (366219264 : ℤ) • (e 0 (dB 0) (tB 4) - e 0 (dB 4) (tB 0))
  ))) + ((((194588176 : ℤ) • (e 0 (dB 1) (tB 4) - e 0 (dB 4) (tB 1))
   + (201630320 : ℤ) • (e 0 (dB 2) (tB 4) - e 0 (dB 4) (tB 2))
  ) + ((-3734016 : ℤ) • (e 0 (dB 3) (tB 4) - e 0 (dB 4) (tB 3))
   + (131376384 : ℤ) • (e 0 (dB 0) (tB 5) - e 0 (dB 5) (tB 0))
  )) + (((388088416 : ℤ) • (e 0 (dB 1) (tB 5) - e 0 (dB 5) (tB 1))
   + (-571463584 : ℤ) • (e 0 (dB 2) (tB 5) - e 0 (dB 5) (tB 2))
  ) + ((199444224 : ℤ) • (e 0 (dB 3) (tB 5) - e 0 (dB 5) (tB 3))
   + (193591872 : ℤ) • (e 0 (dB 4) (tB 5) - e 0 (dB 5) (tB 4))
  )))) + (((((514032576 : ℤ) • (e 0 (dB 0) (tB 6) - e 0 (dB 6) (tB 0))
   + (1984346800 : ℤ) • (e 0 (dB 1) (tB 6) - e 0 (dB 6) (tB 1))
  ) + ((-1098610944 : ℤ) • (e 0 (dB 2) (tB 6) - e 0 (dB 6) (tB 2))
   + (-97389600 : ℤ) • (e 0 (dB 3) (tB 6) - e 0 (dB 6) (tB 3))
  )) + (((83693952 : ℤ) • (e 0 (dB 4) (tB 6) - e 0 (dB 6) (tB 4))
   + (69153216 : ℤ) • (e 0 (dB 5) (tB 6) - e 0 (dB 6) (tB 5))
  ) + ((1239497088 : ℤ) • (e 0 (dB 0) (tB 7) - e 0 (dB 7) (tB 0))
   + (-180717696 : ℤ) • (e 0 (dB 1) (tB 7) - e 0 (dB 7) (tB 1))
  ))) + ((((292650144 : ℤ) • (e 0 (dB 2) (tB 7) - e 0 (dB 7) (tB 2))
   + (3247872 : ℤ) • (e 0 (dB 3) (tB 7) - e 0 (dB 7) (tB 3))
  ) + ((42102144 : ℤ) • (e 0 (dB 4) (tB 7) - e 0 (dB 7) (tB 4))
   + (179417088 : ℤ) • (e 0 (dB 5) (tB 7) - e 0 (dB 7) (tB 5))
  )) + (((208964832 : ℤ) • (e 0 (dB 6) (tB 7) - e 0 (dB 7) (tB 6))
   + (888744192 : ℤ) • (e 0 (dB 0) (tB 8) - e 0 (dB 8) (tB 0))
  ) + ((-384027648 : ℤ) • (e 0 (dB 1) (tB 8) - e 0 (dB 8) (tB 1))
   + ((62411520 : ℤ) • (e 0 (dB 2) (tB 8) - e 0 (dB 8) (tB 2))
   + (73049472 : ℤ) • (e 0 (dB 3) (tB 8) - e 0 (dB 8) (tB 3))
  )))))) + ((((((77491968 : ℤ) • (e 0 (dB 4) (tB 8) - e 0 (dB 8) (tB 4))
   + (129180864 : ℤ) • (e 0 (dB 5) (tB 8) - e 0 (dB 8) (tB 5))
  ) + ((581531904 : ℤ) • (e 0 (dB 6) (tB 8) - e 0 (dB 8) (tB 6))
   + (-48650496 : ℤ) • (e 0 (dB 7) (tB 8) - e 0 (dB 8) (tB 7))
  )) + (((346122048 : ℤ) • (e 0 (dB 0) (tB 9) - e 0 (dB 9) (tB 0))
   + (1193290944 : ℤ) • (e 0 (dB 1) (tB 9) - e 0 (dB 9) (tB 1))
  ) + ((-5323200 : ℤ) • (e 0 (dB 2) (tB 9) - e 0 (dB 9) (tB 2))
   + (-23023680 : ℤ) • (e 0 (dB 3) (tB 9) - e 0 (dB 9) (tB 3))
  ))) + ((((135530496 : ℤ) • (e 0 (dB 4) (tB 9) - e 0 (dB 9) (tB 4))
   + (253132800 : ℤ) • (e 0 (dB 5) (tB 9) - e 0 (dB 9) (tB 5))
  ) + ((1167054144 : ℤ) • (e 0 (dB 6) (tB 9) - e 0 (dB 9) (tB 6))
   + (-31056000 : ℤ) • (e 0 (dB 7) (tB 9) - e 0 (dB 9) (tB 7))
  )) + (((40490112 : ℤ) • (e 0 (dB 8) (tB 9) - e 0 (dB 9) (tB 8))
   + (253251264 : ℤ) • (e 0 (dB 0) (tB 10) - e 0 (dB 10) (tB 0))
  ) + ((205888896 : ℤ) • (e 0 (dB 1) (tB 10) - e 0 (dB 10) (tB 1))
   + ((135475552 : ℤ) • (e 0 (dB 2) (tB 10) - e 0 (dB 10) (tB 2))
   + (110876160 : ℤ) • (e 0 (dB 3) (tB 10) - e 0 (dB 10) (tB 3))
  ))))) + (((((-15072576 : ℤ) • (e 0 (dB 4) (tB 10) - e 0 (dB 10) (tB 4))
   + (-135666624 : ℤ) • (e 0 (dB 5) (tB 10) - e 0 (dB 10) (tB 5))
  ) + ((-357420864 : ℤ) • (e 0 (dB 6) (tB 10) - e 0 (dB 10) (tB 6))
   + (21832320 : ℤ) • (e 0 (dB 7) (tB 10) - e 0 (dB 10) (tB 7))
  )) + (((-61414848 : ℤ) • (e 0 (dB 8) (tB 10) - e 0 (dB 10) (tB 8))
   + (-16721664 : ℤ) • (e 0 (dB 9) (tB 10) - e 0 (dB 10) (tB 9))
  ) + ((274966080 : ℤ) • (e 0 (dB 0) (tB 11) - e 0 (dB 11) (tB 0))
   + (-270815232 : ℤ) • (e 0 (dB 1) (tB 11) - e 0 (dB 11) (tB 1))
  ))) + ((((102662784 : ℤ) • (e 0 (dB 2) (tB 11) - e 0 (dB 11) (tB 2))
   + (-9524928 : ℤ) • (e 0 (dB 3) (tB 11) - e 0 (dB 11) (tB 3))
  ) + ((-39031296 : ℤ) • (e 0 (dB 4) (tB 11) - e 0 (dB 11) (tB 4))
   + (-87872064 : ℤ) • (e 0 (dB 5) (tB 11) - e 0 (dB 11) (tB 5))
  )) + (((-243594240 : ℤ) • (e 0 (dB 6) (tB 11) - e 0 (dB 11) (tB 6))
   + (17720640 : ℤ) • (e 0 (dB 7) (tB 11) - e 0 (dB 11) (tB 7))
  ) + ((-1156992 : ℤ) • (e 0 (dB 8) (tB 11) - e 0 (dB 11) (tB 8))
   + ((-15417024 : ℤ) • (e 0 (dB 9) (tB 11) - e 0 (dB 11) (tB 9))
   + (4892736 : ℤ) • (e 0 (dB 10) (tB 11) - e 0 (dB 11) (tB 10))
  ))))))))
-- Reserve one unit of the first diagonal for strict positivity.
def cut : Tri → Tri
  | (a::r)::ss => ((a-1)::r)::ss
  | _ => []
def smallF := cut (mF.map (List.map (fun t => t / 4)))
theorem okSmall : check 8 1 smallF := by decide +kernel

def t_UAAAB : Expr := pair mUAAAB bUAAAB [0, 1, 2, 3, 4, 5, 6, 7]
def t_UAABA : Expr := pair mUAABA bUAABA [0, 1, 2, 3, 4, 5, 6, 7]
def t_UAABB : Expr := pair mUAABB bUAABB [0, 1, 2, 3, 4, 5, 6, 7]
def t_UABBA : Expr := pair mUABBA bUABBA [0, 1, 2, 3, 4, 5, 6, 7]
def t_UABAB : Expr := pair mUABAB bUABAB [0, 1, 2, 3, 4, 5, 6, 7]
def t_UAABC : Expr := pair mUAABC bUAABC [0, 1, 2, 3, 4, 5, 6, 7]
def t_UAABD : Expr := pair mUAABD bUAABD [0, 1, 2, 3, 4, 5, 6, 7]
def t_UABBC : Expr := pair mUABBC bUABBC [0, 1, 2, 3, 4, 5, 6, 7]
def t_UABBD : Expr := pair mUABBD bUABBD [0, 1, 2, 3, 4, 5, 6, 7]
def t_UBABC : Expr := pair mUBABC bUBABC [0, 1, 2, 3, 4, 5, 6, 7]
def t_UABCA : Expr := pair mUABCA bUABCA [0, 1, 2, 3, 4, 5, 6, 7]
def t_NAAAA : Expr := pair mNAAAA bNAAAA [0, 1, 2]
def t_NBBBB : Expr := pair mNBBBB bNBBBB [0, 1, 2]
def t_NAAAB : Expr := pair mNAAAB (diff bNAAAB (.inl 0)) [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
def t_NAABA : Expr := pair mNAABA (diff bNAABA (.inl 0)) [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
def t_NAABB : Expr := pair mNAABB (diff bNAABB (.inl 0)) [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
def t_NABBA : Expr := pair mNABBA bNABBA [0, 1, 2]
def t_NABAB : Expr := pair mNABAB (diff bNABAB (.inl 0)) [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
def t_NAABC : Expr := pair mNAABC (diff bNAABC (.inl 0)) [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
def t_NAABD : Expr := pair mNAABD (diff bNAABD (.inl 0)) [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
def t_NABBC : Expr := pair mNABBC (diff bNABBC (.inl 0)) [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
def t_NABBD : Expr := pair mNABBD (diff bNABBD (.inl 0)) [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
def t_NBABC : Expr := pair mNBABC (diff bNBABC (.inl 0)) [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
def t_NABCA : Expr := pair mNABCA (diff bNABCA (.inl 0)) [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
def t_LA : Expr := pair mLA (diff bLA (0)) [1, 2, 3, 4, 5]
def t_M1A : Expr := pair mM1A (diff bM1A (.inl 0)) [.inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]
def t_M2A : Expr := pair mM2A (diff bM2A (.inl 0)) [.inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3]
def t_LB : Expr := pair mLB (diff bLB (0)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def t_M1B : Expr := pair mM1B (diff bM1B (.inl 0)) [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]
def t_M2B : Expr := pair mM2B (diff bM2B (.inl 0)) [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]
def t_R : Expr := pair mR (diff bR (.inl 0)) [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]
def t_RAAAB : Expr := pair mRAAAB (diff bRAAAB (.inl 0)) [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]
def t_RAABA : Expr := pair mRAABA (diff bRAABA (.inl 0)) [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]
def t_RAABC : Expr := pair mRAABC (diff bRAABC (.inl 0)) [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]
def t_F : Expr := pair smallF bF [0, 1, 2, 3, 4, 5, 6, 7]
def r_AAAA : Expr := pair mresAAAA (diff (e 1) 0) [1, 2, 3, 32, 33, 34, 35]
def r_BBBB : Expr := pair mresBBBB (diff (e 2) 0) [1, 2, 3, 32, 33, 34, 35]
def r_AAAB : Expr := pair mresAAAB (diff (e 3) 0) [1, 2, 3, 32, 33, 34, 35]
def r_AABA : Expr := pair mresAABA (diff (e 4) 0) [1, 2, 3, 32, 33, 34, 35]
def r_AABB : Expr := pair mresAABB (diff (e 5) 0) [1, 2, 3, 32, 33, 34, 35]
def r_ABBA : Expr := pair mresABBA (diff (e 6) 0) [1, 2, 3, 32, 33, 34, 35]
def r_ABAB : Expr := pair mresABAB (diff (e 7) 0) [1, 2, 3, 32, 33, 34, 35]
def r_AABC : Expr := pair mresAABC (diff (e 8) 0) [1, 2, 3, 32, 33, 34, 35]
def r_AABD : Expr := pair mresAABD (diff (e 9) 0) [1, 2, 3, 32, 33, 34, 35]
def r_ABBC : Expr := pair mresABBC (diff (e 10) 0) [1, 2, 3, 32, 33, 34, 35]
def r_ABBD : Expr := pair mresABBD (diff (e 11) 0) [1, 2, 3, 32, 33, 34, 35]
def r_BABC : Expr := pair mresBABC (diff (e 12) 0) [1, 2, 3, 32, 33, 34, 35]
def r_ABCA : Expr := pair mresABCA (diff (e 13) 0) [1, 2, 3, 32, 33, 34, 35]
def r_G : Expr := pair mresG (diff (e 0) 4) [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 43, 42, 41, 40, 44, 46, 45, 47, 49, 48, 37, 36, 38, 39, 2, 34, 35, 3, 1, 33, 0, 32]
def r_Z : Expr := pair mresZ (diff (e 14) 0) [1, 2, 3, 32, 33, 34, 35]
def r_TA : Expr := pair mresTA (diff (e 15) 0) [35, 1, 2]
def r_TB : Expr := pair mresTB (diff (e 16) 1) [34, 2, 35, 0, 3, 33, 32]
def positive : Expr :=
  (((((t_UAAAB + t_UAABA) + (t_UAABB + t_UABBA)) + ((t_UABAB + t_UAABC) + (t_UAABD + t_UABBC))) + (((t_UABBD + t_UBABC) + (t_UABCA + t_NAAAA)) + ((t_NBBBB + t_NAAAB) + (t_NAABA + (t_NAABB + t_NABBA))))) + ((((t_NABAB + t_NAABC) + (t_NAABD + t_NABBC)) + ((t_NABBD + t_NBABC) + (t_NABCA + (t_LA + t_M1A)))) + (((t_M2A + t_LB) + (t_M1B + t_M2B)) + ((t_R + t_RAAAB) + (t_RAABA + (t_RAABC + t_F))))))
def residual : Expr :=
  ((((r_AAAA + r_BBBB) + (r_AAAB + r_AABA)) + ((r_AABB + r_ABBA) + (r_ABAB + r_AABC))) + (((r_AABD + r_ABBC) + (r_ABBD + r_BABC)) + ((r_ABCA + r_Z) + (r_TA + r_TB))))
def total := (4 : ℤ) • (signed + positive + bF 0 0) + (2 : ℤ) • residual + r_G
theorem identity : (accum total 1 .nil).ok := by decide +kernel
end Four.Cert
