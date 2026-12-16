module
public import FK.FiniteData12
public import FK.FiniteCheck
@[expose] public section
namespace FK.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Row12

private def y0 : ℕ := bit x12
private def o0 : ℕ := padding (Nat.choose 12 3) ||| remove 12 3 P12 mask12 (bit x12) [125631627381, 92344615012]
private def y1 : ℕ := y0 ||| bit 36
private def o1 : ℕ := o0 ||| remove 12 3 P12 mask12 (y0 ||| bit 36) [118115205156, 91271331876]
private def y2 : ℕ := y1 ||| bit 80
private def o2 : ℕ := o1 ||| remove 12 3 P12 mask12 (y1 ||| bit 80) [119188979792, 44026691664, 109522845776, 111671771216]
private def c2 : Charges := .nil
private theorem p2 : Result 12 3 P12 x12 mask12 80 y2 o2 :=
  leaf c2 (by decide +kernel)

private def y3 : ℕ := y1
private def o3 : ℕ := o1 ||| cone P12 mask12 80 12
private def y4 : ℕ := y3 ||| bit 109
private def o4 : ℕ := o3 ||| remove 12 3 P12 mask12 (y3 ||| bit 109) [86975742061, 204014223469, 71941881965, 48321953901]
private def c4 : Charges := .nil
private theorem p4 : Result 12 3 P12 x12 mask12 80 y4 o4 :=
  leaf c4 (by decide +kernel)

private def y5 : ℕ := y3
private def o5 : ℕ := o3 ||| cone P12 mask12 109 12
private def y6 : ℕ := y5 ||| bit 103
private def o6 : ℕ := o5 ||| remove 12 3 P12 mask12 (y5 ||| bit 103) [86975742055, 199719256167, 78384332903, 178244517991]
private def c6 : Charges := (.join (.pair 110597767209) (.join (.pair 110598946858) (.pair 110599864363)))
private theorem p6 : Result 12 3 P12 x12 mask12 80 y6 o6 :=
  leaf c6 (by decide +kernel)

private def y7 : ℕ := y5
private def o7 : ℕ := o5 ||| cone P12 mask12 103 12
private def y8 : ℕ := y7 ||| bit 46
private def o8 : ℕ := o7 ||| remove 12 3 P12 mask12 (y7 ||| bit 46) [117041430574, 84828880942]
private def c8 : Charges := (.join (.join (.pair 49396580410) (.pair 49395662914)) (.join (.pair 49395466312) (.pair 49395433545)))
private theorem p8 : Result 12 3 P12 x12 mask12 80 y8 o8 :=
  leaf c8 (by decide +kernel)

private def y9 : ℕ := y7
private def o9 : ℕ := o7 ||| cone P12 mask12 46 12
private def c9 : Charges := .nil
private theorem p9 : Result 12 3 P12 x12 mask12 80 y9 o9 :=
  leaf c9 (by decide +kernel)

private theorem p7 : Result 12 3 P12 x12 mask12 80 y7 o7 :=
  cut 46 [117041430574, 84828880942] (by decide +kernel) p8 p9

private theorem p5 : Result 12 3 P12 x12 mask12 80 y5 o5 :=
  cut 103 [86975742055, 199719256167, 78384332903, 178244517991] (by decide +kernel) p6 p7

private theorem p3 : Result 12 3 P12 x12 mask12 80 y3 o3 :=
  cut 109 [86975742061, 204014223469, 71941881965, 48321953901] (by decide +kernel) p4 p5

private theorem p1 : Result 12 3 P12 x12 mask12 80 y1 o1 :=
  cut 80 [119188979792, 44026691664, 109522845776, 111671771216] (by decide +kernel) p2 p3

private def y10 : ℕ := y0
private def o10 : ℕ := o0 ||| cone P12 mask12 36 12
private def c10 : Charges := (.join (.join (.join (.join (.pair 154623541254) (.pair 177172807687)) (.join (.pair 182541680648) (.pair 198648299529))) (.join (.join (.pair 159992414223) (.pair 124557852695)) (.join (.pair 129926725656) (.pair 119188979746)))) (.join (.join (.join (.pair 149254668323) (.pair 150328442920)) (.join (.pair 73019818052) (.pair 80534405195))) (.join (.join (.pair 81609064524) (.pair 151402217551)) (.join (.pair 152475992144) (.pair 120262754389)))))
private theorem p10 : Result 12 3 P12 x12 mask12 80 y10 o10 :=
  leaf c10 (by decide +kernel)

private theorem p0 : Result 12 3 P12 x12 mask12 80 y0 o0 :=
  cut 36 [118115205156, 91271331876] (by decide +kernel) p1 p10

end Row12

theorem bound12 {F : Finset ℕ} (h : Context 12 3 P12 x12 mask12 F) : F.card ≤ 80 :=
  start [125631627381, 92344615012] (by decide) (by decide) (by decide +kernel) Row12.p0 h

end FK.Finite
