module

public import Chord.KBoxTaylor
public import Chord.KBoxSound2

@[expose] public section

/-! The derivative of the second curvature term at δ = (2-m)/3 for a ≤ 1/4. There it vanishes at a = 0,
so the cancellation is done by hand and the test bounds the expression times Y/a². -/

open Set

namespace Chord.AnalyticKernel.MeanBox

noncomputable def k₀test (a₀ a₁ m₀ m₁ : Nat) (_ : Bounds) (_ : Unit) : Bool :=
  ite' (Nat.ble a₁ 256)
  (seq (dnl 699051 349525 m₁) fun d₀ => seq (dnh 699051 349525 m₀) fun d₁ => seq (Nat.mul a₁ a₁) fun aa =>
  -- J a, I a, Y, e^{-a}
  seq (Nat.sub 524288 (Nat.succ (Nat.div (Nat.mul a₁ 1024) 6))) fun v₀ =>
  seq (Nat.add (Nat.sub 524288 (Nat.div (Nat.mul a₀ 1024) 6)) (Nat.succ (Nat.div aa 24))) fun v₁ =>
  seq (Nat.sub 1048576 (ah a₁ v₁)) fun y₀ => seq (Nat.sub 1048576 (al a₀ v₀)) fun y₁ =>
  seq (al a₀ y₀) fun Y₀ => seq (ah a₁ y₁) fun Y₁ => seq (Nat.sub 1048576 Y₀) fun E₁ =>
  -- the remainder of s = 2D-m·ra
  seq (Nat.div (Nat.mul m₀ (Nat.sub 32768 m₀)) 3072) fun t₀ =>
  seq (Nat.succ (Nat.div (Nat.mul m₁ (Nat.sub 32768 m₁)) 3072)) fun t₁ =>
  seq (Nat.sub (Nat.div d₀ 2) (ah a₁ (Nat.add t₁ (Nat.mul a₁ 64)))) fun s₀ =>
  seq (Nat.add (Nat.sub (Nat.succ (Nat.div d₁ 2)) (al a₀ t₀)) (Nat.succ (Nat.div aa 16))) fun s₁ =>
  -- ratio, excess
  seq (Nat.sub 87381 (Nat.succ (Nat.div (Nat.mul m₁ 64) 6))) fun w₀ =>
  seq (Nat.sub (Nat.add 524288 (al a₀ w₀)) (Nat.succ (Nat.div aa 40))) fun ra₀ =>
  seq (Nat.add (Nat.add 524288 (ah a₁ (Nat.sub 87382 (Nat.div (Nat.mul m₀ 64) 6)))) (Nat.succ (Nat.div aa 40))) fun ra₁ =>
  seq (Nat.sub 524288 (Nat.add (ah a₁ (Nat.succ (Nat.div (Nat.mul (Nat.add 16384 m₁) 64) 6))) (Nat.succ (Nat.div aa 160)))) fun k₀ =>
  seq (Nat.add (Nat.sub 524288 (al a₀ (Nat.div (Nat.mul (Nat.add 16384 m₀) 64) 6))) (Nat.succ (Nat.div (Nat.mul 3 aa) 80))) fun k₁ =>
  seq (al a₀ ra₀) fun r₀ => seq (Nat.add r₀ k₀) fun Q₀ => seq (Nat.add (ah a₁ ra₁) k₁) fun Q₁ =>
  seq (Nat.sub (Nat.add (Nat.div d₀ 2) (al a₀ w₀)) (Nat.succ (Nat.div aa 20))) fun q₀ =>
  seq (Nat.add (Nat.add (Nat.succ (Nat.div d₁ 2)) (ah a₁ 87382)) (Nat.succ (Nat.div aa 20))) fun q₁ =>
  -- multipliers
  seq (dnl 10695 2097 m₁) fun β₀ => seq (dnh 10695 2097 m₀) fun β₁ =>
  seq (upl 110729 134217 m₀) fun F₀ => seq (Nat.add (uph 110729 134217 m₁) (mh β₁ aa)) fun F₁ =>
  seq (Nat.sub (Nat.add 1747626 (Nat.div (Nat.mul 1492473 (Nat.div (Nat.mul m₁ m₁) 16384)) 16384))
    (Nat.succ (Nat.div (Nat.mul 2097153 m₁) 16384))) fun V =>
  seqI (Int.sub (Int.add (Int.ofNat v₁) (ih y₀ y₁ (Int.subNatNat 1048576 (Nat.add d₀ (Nat.mul 2 q₀)))))
    (il Y₀ Y₁ (Int.subNatNat v₀ (Nat.mul 2 (mh q₁ y₁))))) fun br =>
  seqI (Int.add (ih (Nat.sub 1048576 (mh d₁ Y₁)) (Nat.sub 1048576 (ml d₀ Y₀)) (Int.subNatNat (Nat.succ (Nat.mul a₁ 64)) t₀))
    (ih (Nat.div d₀ 2) (Nat.succ (Nat.div d₁ 2)) br)) fun j =>
  seqI (Int.subNatNat (Nat.add (Nat.add (ml (Nat.sub 1048576 d₁) r₀) (ml (Nat.mul m₀ 64) r₀)) (Nat.mul 2 k₀))
    (Nat.add ra₁ 2097152)) fun L =>
  seqI (il β₀ β₁ L) fun L =>
  seqI (Int.add (Int.add L L) (Int.ofNat (ml F₀ (ml (Nat.div (Nat.mul V 49) 50) y₀)))) fun A =>
  seq (mh d₁ (Nat.sub (Nat.mul 4 d₁) 1048576)) fun g =>
  seqI (Int.subNatNat (Nat.mul 6 (ml s₀ d₀)) (Nat.mul 2 (mh g (Nat.add (mh s₁ Y₁) (mh (mh Q₁ E₁) y₁))))) fun K =>
  isNN (Int.sub (Int.add (il y₀ y₁ A) (il (ml Q₀ y₀) (mh Q₁ y₁) K))
    (ih (Nat.sub (Nat.mul 6 Q₀) (Nat.add (uph 419430 251658 m₁) F₁)) (Nat.sub (Nat.mul 6 Q₁) (Nat.add (upl 419430 251658 m₀) F₀)) j))) false

theorem k₀Cover0 : coverG k₀test false 24 0 256 0 1792 [()] = true := by decide +kernel
theorem k₀Cover1 : coverG k₀test false 24 0 256 1792 6912 [()] = true := by decide +kernel
theorem k₀Cover2 : coverG k₀test false 24 0 256 6912 8192 [()] = true := by decide +kernel

end Chord.AnalyticKernel.MeanBox
