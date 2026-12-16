module
public import FK.Tables
public import FK.Finite

@[expose] public section
namespace FK.Finite

theorem upper10 : ShiftedUpper 10 3 60 :=
  transfer (by decide) (by decide +kernel) codes10 masks10 (x := x10)
    (by decide +kernel) (by decide +kernel) bound10

theorem upper11 : ShiftedUpper 11 3 70 :=
  transfer (by decide) (by decide +kernel) codes11 masks11 (x := x11)
    (by decide +kernel) (by decide +kernel) bound11

theorem upper12 : ShiftedUpper 12 3 80 :=
  transfer (by decide) (by decide +kernel) codes12 masks12 (x := x12)
    (by decide +kernel) (by decide +kernel) bound12

theorem upper13 : ShiftedUpper 13 4 365 :=
  transfer (by decide) (by decide +kernel) codes13 masks13 (x := x13)
    (by decide +kernel) (by decide +kernel) bound13

theorem upper14 : ShiftedUpper 14 4 455 :=
  transfer (by decide) (by decide +kernel) codes14 masks14 (x := x14)
    (by decide +kernel) (by decide +kernel) bound14

theorem upper15 : ShiftedUpper 15 4 567 :=
  transfer (by decide) (by decide +kernel) codes15 masks15 (x := x15)
    (by decide +kernel) (by decide +kernel) bound15

theorem upper16 : ShiftedUpper 16 5 2256 :=
  transfer (by decide) (by decide +kernel) codes16 masks16 (x := x16)
    (by decide +kernel) (by decide +kernel) bound16

theorem upper17 : ShiftedUpper 17 5 2976 :=
  transfer (by decide) (by decide +kernel) codes17 masks17 (x := x17)
    (by decide +kernel) (by decide +kernel) bound17

theorem upper19 : ShiftedUpper 19 6 14295 :=
  transfer (by decide) (by decide +kernel) codes19 masks19 (x := x19)
    (by decide +kernel) (by decide +kernel) bound19

end FK.Finite
