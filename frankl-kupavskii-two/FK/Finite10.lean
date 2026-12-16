module
public import FK.FiniteData10
public import FK.FiniteCheck
@[expose] public section
namespace FK.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Row10

private def y0 : ℕ := bit x10
private def o0 : ℕ := padding (Nat.choose 10 3) ||| remove 10 3 P10 mask10 (bit x10) [82680643661, 63352700992]
private def y1 : ℕ := y0 ||| bit 76
private def o1 : ℕ := o0 ||| remove 10 3 P10 mask10 (y0 ||| bit 76) [55836278860, 33288093772, 20403585100]
private def c1 : Charges := (.join (.pair 97713487878) (.pair 108451233799))
private theorem p1 : Result 10 3 P10 x10 mask10 60 y1 o1 :=
  leaf c1 (by decide +kernel)

private def y2 : ℕ := y0
private def o2 : ℕ := o0 ||| cone P10 mask10 76 10
private def y3 : ℕ := y2 ||| bit 26
private def o3 : ℕ := o2 ||| remove 10 3 P10 mask10 (y2 ||| bit 26) [78385545242, 65500348442]
private def y4 : ℕ := y3 ||| bit 33
private def o4 : ℕ := o3 ||| remove 10 3 P10 mask10 (y3 ||| bit 33) [76237996065, 57984155681]
private def c4 : Charges := (.join (.pair 35436265511) (.pair 35435773997))
private theorem p4 : Result 10 3 P10 x10 mask10 60 y4 o4 :=
  leaf c4 (by decide +kernel)

private def y5 : ℕ := y3
private def o5 : ℕ := o3 ||| cone P10 mask10 33 10
private def y6 : ℕ := y5 ||| bit 52
private def o6 : ℕ := o5 ||| remove 10 3 P10 mask10 (y5 ||| bit 52) [81606869044, 118113697844, 71941554228, 80532340788]
private def c6 : Charges := (.join (.pair 55836737563) (.join (.pair 68721377308) (.pair 55836901405)))
private theorem p6 : Result 10 3 P10 x10 mask10 60 y6 o6 :=
  leaf c6 (by decide +kernel)

private def y7 : ℕ := y5
private def o7 : ℕ := o5 ||| cone P10 mask10 52 10
private def y8 : ℕ := y7 ||| bit 72
private def o8 : ℕ := o7 ||| remove 10 3 P10 mask10 (y7 ||| bit 72) [60131377224, 119187439688, 50466717768, 30067130440]
private def c8 : Charges := .nil
private theorem p8 : Result 10 3 P10 x10 mask10 60 y8 o8 :=
  leaf c8 (by decide +kernel)

private def y9 : ℕ := y7
private def o9 : ℕ := o7 ||| cone P10 mask10 72 10
private def y10 : ℕ := y9 ||| bit 68
private def o10 : ℕ := o9 ||| remove 10 3 P10 mask10 (y9 ||| bit 68) [59057602628, 118113697860, 54761685060, 107376410692]
private def c10 : Charges := (.pair 73016213527)
private theorem p10 : Result 10 3 P10 x10 mask10 60 y10 o10 :=
  leaf c10 (by decide +kernel)

private def y11 : ℕ := y9
private def o11 : ℕ := o9 ||| cone P10 mask10 68 10
private def c11 : Charges := (.join (.pair 68721377308) (.join (.pair 68721279007) (.pair 50469142575)))
private theorem p11 : Result 10 3 P10 x10 mask10 60 y11 o11 :=
  leaf c11 (by decide +kernel)

private theorem p9 : Result 10 3 P10 x10 mask10 60 y9 o9 :=
  cut 68 [59057602628, 118113697860, 54761685060, 107376410692] (by decide +kernel) p10 p11

private theorem p7 : Result 10 3 P10 x10 mask10 60 y7 o7 :=
  cut 72 [60131377224, 119187439688, 50466717768, 30067130440] (by decide +kernel) p8 p9

private theorem p5 : Result 10 3 P10 x10 mask10 60 y5 o5 :=
  cut 52 [81606869044, 118113697844, 71941554228, 80532340788] (by decide +kernel) p6 p7

private theorem p3 : Result 10 3 P10 x10 mask10 60 y3 o3 :=
  cut 33 [76237996065, 57984155681] (by decide +kernel) p4 p5

private def y12 : ℕ := y2
private def o12 : ℕ := o2 ||| cone P10 mask10 26 10
private def c12 : Charges := .nil
private theorem p12 : Result 10 3 P10 x10 mask10 60 y12 o12 :=
  leaf c12 (by decide +kernel)

private theorem p2 : Result 10 3 P10 x10 mask10 60 y2 o2 :=
  cut 26 [78385545242, 65500348442] (by decide +kernel) p3 p12

private theorem p0 : Result 10 3 P10 x10 mask10 60 y0 o0 :=
  cut 76 [55836278860, 33288093772, 20403585100] (by decide +kernel) p1 p2

end Row10

theorem bound10 {F : Finset ℕ} (h : Context 10 3 P10 x10 mask10 F) : F.card ≤ 60 :=
  start [82680643661, 63352700992] (by decide) (by decide) (by decide +kernel) Row10.p0 h

end FK.Finite
