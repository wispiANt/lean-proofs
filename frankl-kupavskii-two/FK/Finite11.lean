module
public import FK.FiniteData11
public import FK.FiniteCheck
@[expose] public section
namespace FK.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Row11

private def y0 : ℕ := bit x11
private def o0 : ℕ := padding (Nat.choose 11 3) ||| remove 11 3 P11 mask11 (bit x11) [103082360928, 77311770705]
private def y1 : ℕ := y0 ||| bit 32
private def o1 : ℕ := o0 ||| remove 11 3 P11 mask11 (y0 ||| bit 32) [96639713312, 76238323744]
private def c1 : Charges := (.join (.join (.join (.pair 86975316003) (.join (.pair 86975283236) (.pair 86975348773))) (.join (.join (.pair 86975381542) (.pair 95565938727)) (.join (.pair 118115205160) (.pair 123484078121)))) (.join (.join (.join (.pair 139590697002) (.pair 100934811691)) (.join (.pair 86975250476) (.pair 34362490941))) (.join (.join (.pair 34362458174) (.pair 34362523711)) (.join (.pair 34362556480) (.pair 34362589249)))))
private theorem p1 : Result 11 3 P11 x11 mask11 70 y1 o1 :=
  leaf c1 (by decide +kernel)

private def y2 : ℕ := y0
private def o2 : ℕ := o0 ||| cone P11 mask11 32 11
private def c2 : Charges := (.join (.join (.join (.join (.pair 124557852678) (.pair 140664471559)) (.join (.pair 144959569928) (.pair 155697315854))) (.join (.join (.pair 128852951055) (.pair 102008586261)) (.join (.pair 106303684630) (.pair 97713487902)))) (.join (.join (.join (.pair 120262754335) (.pair 121336528931)) (.join (.pair 61207543865) (.pair 67648815167))) (.join (.join (.pair 68723245120) (.pair 122410303554)) (.join (.pair 98787262531) (.pair 99861037127)))))
private theorem p2 : Result 11 3 P11 x11 mask11 70 y2 o2 :=
  leaf c2 (by decide +kernel)

private theorem p0 : Result 11 3 P11 x11 mask11 70 y0 o0 :=
  cut 32 [96639713312, 76238323744] (by decide +kernel) p1 p2

end Row11

theorem bound11 {F : Finset ℕ} (h : Context 11 3 P11 x11 mask11 F) : F.card ≤ 70 :=
  start [103082360928, 77311770705] (by decide) (by decide) (by decide +kernel) Row11.p0 h

end FK.Finite
