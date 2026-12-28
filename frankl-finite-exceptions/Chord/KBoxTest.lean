module

public import Chord.KBoxNum

@[expose] public section

/-! The integer tests for the two curvature estimates, at one end of the δ range. -/

namespace Chord.AnalyticKernel.MeanBox

/-- δ = dp-dq·m, variance v₀-v₁m+v₂m², cap from n₀+n₁m, as in `ETest`. -/
structure KTest where
  (dp dq v₀ v₁ v₂ n₀ n₁ : Nat)

/-- Continuation: bounds of δ, of j, of the cap, the weight, b₂, F and 2-κ. -/
noncomputable def kcommon (a₀ a₁ m₀ m₁ rl rh kl q₀ p₀ : Nat) (T : KTest)
    (k : Nat → Nat → Int → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  KTest.rec (fun dp dq v₀ v₁ v₂ n₀ n₁ =>
  seq (dnl dp dq m₁) fun d₀ => seq (dnh dp dq m₀) fun d₁ =>
  seqI (Int.add (il rl rh (Int.subNatNat 1048576 d₁)) (Int.ofNat kl)) fun j =>
  seq (Nat.sub (Nat.add v₀ (Nat.div (Nat.mul v₂ (Nat.div (Nat.mul m₁ m₁) 16384)) 16384))
    (Nat.succ (Nat.div (Nat.mul v₁ m₁) 16384))) fun V =>
  seq (Nat.add n₀ (Nat.div (Nat.add (Nat.mul n₁ m₁) 16383) 16384)) fun y =>
  seq (Nat.succ (Nat.div (Nat.mul y (Nat.sub 1048576 y)) 1048576)) fun ν =>
  seq (ml V (Nat.div (Nat.mul p₀ 1048576) (Nat.succ (Nat.add q₀ (Nat.div (Nat.mul ν p₀) 1048576))))) fun W =>
  seq (dnl 10695 2097 m₁) fun β₀ => seq (dnh 10695 2097 m₀) fun β₁ =>
  seq (Nat.add (upl 110729 134217 m₀) (ml β₀ (Nat.mul a₀ a₀))) fun F₀ =>
  seq (Nat.add (uph 110729 134217 m₁) (mh β₁ (Nat.mul a₁ a₁))) fun F₁ =>
  seq (upl 419430 251658 m₀) fun c₀ => seq (uph 419430 251658 m₁) fun c₁ =>
  k d₀ d₁ j ν W β₀ β₁ F₀ F₁ c₀ c₁) T

noncomputable def k₁test (a₀ a₁ m₀ m₁ : Nat) (B : Bounds) (T : KTest) : Bool :=
  Bounds.rec (fun ral rah _ _ rl rh kl _ _ _ q₀ p₀ _ =>
  kcommon a₀ a₁ m₀ m₁ rl rh kl q₀ p₀ T fun _ d₁ j _ W _ _ _ F₁ _ c₁ =>
  seq (dnl 319396 401604 m₁) fun A₀ => seq (dnh 319396 401604 m₀) fun A₀' =>
  seq (dnl 13421 12163 m₁) fun A₁ => seq (ah a₁ (dnh 13421 12163 m₀)) fun A₁' =>
  seqI (Int.sub (Int.add (il rl rh (Int.add (Int.subNatNat 2097152 (Nat.mul 2 d₁)) (Int.ofNat (Nat.mul m₀ 64))))
    (Int.ofNat (Nat.mul 3 kl))) (Int.ofNat (Nat.add (Nat.add c₁ A₀') (Nat.add (Nat.mul 2 A₁') F₁)))) fun x =>
  seqI (Int.add j (Int.subNatNat W 1048576)) fun L =>
  isNN (Int.add (il ral rah x) (il (Nat.add A₀ (al a₀ A₁)) (Nat.add A₀' A₁') L))) B

noncomputable def k₂test (a₀ a₁ m₀ m₁ : Nat) (B : Bounds) (T : KTest) : Bool :=
  Bounds.rec (fun ral rah _ _ rl rh kl kh Dl Dh q₀ p₀ gah =>
  ite' (Nat.ble a₁ 16384) (prim (Nat.mul a₀ 2097152) fun e₀ _ _ => prim (Nat.mul a₁ 2097152) fun e₁ _ _ =>
  seq (Nat.div (Nat.sub e₁ 2048) 2048) fun E₀ => seq (Nat.add (Nat.div e₀ 2048) 2) fun E₁ =>
  seq (Nat.sub 1048576 E₁) fun Y₀ => seq (Nat.sub 1048576 E₀) fun Y₁ =>
  seq (Nat.sub 1048576 (Nat.add (Nat.div e₁ 2048) 2)) fun Ya =>
  ite' (Nat.ble Ya 0) false
  (kcommon a₀ a₁ m₀ m₁ rl rh kl q₀ p₀ T fun d₀ d₁ j ν W β₀ β₁ F₀ F₁ c₀ c₁ =>
  seq (Nat.mul m₀ 64) fun M₀ => seq (Nat.mul m₁ 64) fun M₁ =>
  seq (ml (Nat.div (Nat.mul (Nat.mul a₀ 1024) 1048576) (Nat.sub 1048576 (Nat.div (Nat.sub e₀ 2048) 2048)))
    (Nat.sub (Nat.mul 2 Dl) (mh M₁ rah))) fun P₀ =>
  seq (mh (Nat.succ (Nat.div (Nat.mul (Nat.mul a₁ 1024) 1048576) Ya)) (Nat.sub (Nat.mul 2 Dh) (ml M₀ ral))) fun P₁ =>
  seq (Nat.add rl kl) fun Q₀ => seq (Nat.add rh kh) fun Q₁ =>
  seq (Nat.add c₀ F₀) fun G₀ => seq (Nat.add c₁ F₁) fun G₁ =>
  seq (Nat.sub (Nat.add (Nat.mul 3 d₀) 2097152) M₁) fun g₁ =>
  seq (mh d₁ (Nat.sub (Nat.add d₁ 1048576) M₀)) fun g₂ =>
  seqI (Int.subNatNat (Nat.add 3145728 (mh g₂ (mh Y₁ Y₁))) (ml g₁ Y₀)) fun h =>
  seqI (ih Q₀ Q₁ h) fun h =>
  seqI (Int.sub (il G₀ G₁ (Int.subNatNat 1048576 (mh d₁ Y₁))) (Int.add h h)) fun br =>
  seqI (Int.sub (il Q₀ Q₁ (Int.subNatNat g₁ (Nat.mul 2 (mh g₂ Y₁)))) (Int.ofNat (mh G₁ d₁))) fun inn =>
  seqI (Int.add (Int.subNatNat (Nat.add W (Nat.add (ml M₀ rl) kl)) 2097152) j) fun L =>
  seqI (il (al a₀ β₀) (ah a₁ β₁) L) fun t₃ =>
  seq (Nat.add 1048576 (mh ν (ah a₁ gah))) fun den =>
  isNN (Int.add (Int.add (il P₀ P₁ br) (il (ml E₀ Q₀) (mh E₁ Q₁) inn))
    (Int.add (Int.add t₃ t₃) (Int.subNatNat (ml F₀ (Nat.div (Nat.mul (Nat.div (Nat.mul W 1048576) (Nat.succ rh)) 1048576) den))
      (Nat.mul 2 (mh β₁ rh))))))) false) B

end Chord.AnalyticKernel.MeanBox
