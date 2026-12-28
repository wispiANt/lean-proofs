module



@[expose] public section

/-! Integer checker for the slope boxes. Natural numbers only, every shared
value is forced to a literal by `seq` before it is used, so each kernel does
one big-number step per operation. a is in units of 2^-10, m of 2^-14, the
exponentials of 2^-31 and the tests of 2^-20. -/

namespace Chord.AnalyticKernel.MeanBox

noncomputable def seq (n : Nat) (k : Nat → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

theorem seq_eq (n : Nat) (k : Nat → Bool) : seq n k = k n := by cases n <;> rfl

noncomputable def ite' (c x y : Bool) : Bool := Bool.rec y x c
theorem ite'_eq (c x y : Bool) : ite' c x y = if c then x else y := by cases c <;> rfl

/-- M(y) = (e^{-y}-1+y)/y² for y ≤ 1/2 -/
def horner (y : Nat) : Nat :=
  Nat.div (Nat.sub 2147483648 (Nat.div (Nat.mul y
    (Nat.sub 2147483648 (Nat.div (Nat.mul y
    (Nat.sub 2147483648 (Nat.div (Nat.mul y
    (Nat.sub 2147483648 (Nat.div (Nat.mul y
    (Nat.sub 2147483648 (Nat.div (Nat.mul y
    (Nat.sub 2147483648 (Nat.div (Nat.mul y
    (Nat.sub 2147483648 (Nat.div (Nat.mul y
    (Nat.sub 2147483648 (Nat.div y 10)))
    19327352832))) 17179869184))) 15032385536))) 12884901888))) 10737418240))) 8589934592))) 6442450944)) 2

def sq (e : Nat) : Nat := Nat.div (Nat.mul e e) 2147483648

/-- continuation receives e^{-x}, ψ(x), M(x) -/
noncomputable def prim (x : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  ite' (Nat.ble x 1073741824)
    (seq (horner x) fun M => seq (Nat.sub 2147483648 (Nat.div (Nat.mul x M) 2147483648)) fun s =>
      seq (Nat.sub 2147483648 (Nat.div (Nat.mul x s) 2147483648)) fun E => k E s M)
    (seq (Nat.div x 32) fun y =>
      seq (Nat.sub 2147483648 (Nat.div (Nat.mul y
        (Nat.sub 2147483648 (Nat.div (Nat.mul y (horner y)) 2147483648))) 2147483648)) fun e =>
      seq (sq e) fun e => seq (sq e) fun e => seq (sq e) fun e => seq (sq e) fun e => seq (sq e) fun E =>
      seq (Nat.div (Nat.mul (Nat.sub 2147483648 E) 2147483648) x) fun s =>
      seq (Nat.div (Nat.mul (Nat.sub 2147483648 s) 2147483648) x) fun M => k E s M)

/-- continuation receives N₀, N₁, Y, e^{-u} -/
noncomputable def corner (a u : Nat) (k : Nat → Nat → Nat → Nat → Bool) : Bool :=
  prim u fun E s M => ite' (Nat.ble u a)
    (prim (Nat.sub a u) fun Ev sv Mv =>
      seq (Nat.sub s (Nat.div (Nat.mul E sv) 2147483648)) fun N₀ =>
      seq (Nat.sub M (Nat.div (Nat.mul E (Nat.sub sv Mv)) 2147483648)) fun N₁ =>
      seq (Nat.sub 2147483648 (Nat.div (Nat.mul E Ev) 2147483648)) fun Y => k N₀ N₁ Y E)
    (prim (Nat.sub u a) fun _ sw Mw => prim a fun Ea _ _ =>
      seq (Nat.sub s (Nat.div (Nat.mul Ea sw) 2147483648)) fun N₀ =>
      seq (Nat.sub M (Nat.div (Nat.mul Ea Mw) 2147483648)) fun N₁ =>
      seq (Nat.sub 2147483648 Ea) fun Y => k N₀ N₁ Y E)

structure Test where
  (lo : Bool)
  (fp fn tp tn k₁ v₀ v₁ n₀ n₁ A₀ A₁ b hm : Nat)

structure Bounds where
  (ral rah Rl Rh rl rh kl kh Dl Dh q₀ p₀ gah : Nat)

noncomputable def test (pos : Bool) (a₀ a₁ m₀ m₁ : Nat) (B : Bounds) (T : Test) : Bool :=
  Bounds.rec (fun ral rah Rl Rh rl rh kl kh Dl Dh q₀ p₀ gah =>
  Test.rec (fun lo fp fn tp tn k₁ v₀ v₁ n₀ n₁ A₀ A₁ b hm =>
  seq (Nat.add A₀ (Nat.div (Nat.mul A₁ a₀) 1024)) fun Al =>
  seq (Nat.add A₀ (Nat.succ (Nat.div (Nat.mul A₁ a₁) 1024))) fun Ah =>
  seq (Nat.sub v₀ (Nat.succ (Nat.div (Nat.mul v₁ m₁) 16384))) fun V =>
  seq (Nat.add n₀ (Nat.div (Nat.add (Nat.mul n₁ m₁) 16383) 16384)) fun y =>
  seq (Nat.add kl (Nat.div (Nat.mul fp rl) 1048576)) fun j₁ =>
  seq (Nat.succ (Nat.div (Nat.mul fn rh) 1048576)) fun j₂ =>
  seq (Nat.div (Nat.mul Al V) 1048576) fun av =>
  seq (Nat.succ (Nat.div (Nat.mul b 1048576) V)) fun bv =>
  seq (Nat.div (Nat.mul p₀ 1048576) (Nat.succ (Nat.add q₀ (Nat.div (Nat.mul
    (Nat.succ (Nat.div (Nat.mul y (Nat.sub 1048576 y)) 1048576)) p₀) 1048576)))) fun sat =>
  seq (Nat.add (Nat.mul (Nat.add tp (Nat.div (Nat.mul k₁ m₀) 16384)) 1048576)
    (Bool.rec (Nat.mul (Nat.sub j₁ j₂) (Nat.sub Al Rh)) (Nat.mul (Nat.sub j₁ j₂) (Nat.add Al Rl)) lo)) fun P =>
  seq (Nat.add (Nat.add (Nat.mul (Nat.add tn Ah) 1048576) (Nat.add (Nat.mul A₀ rah) (Nat.mul (Nat.mul 2 A₁) rh)))
    (Bool.rec (Nat.add (Nat.mul (Nat.sub j₂ j₁) (Nat.sub Ah Rl))
        (Nat.mul (Nat.sub (Nat.succ (Nat.add kh (Nat.div (Nat.mul fp rh) 1048576)))
          (Nat.div (Nat.mul fn rl) 1048576)) (Nat.sub Rh Al)))
      (Nat.mul (Nat.sub j₂ j₁) (Nat.add Ah Rh)) lo)) fun N =>
  ite' (Bool.rec (Bool.rec false true pos) (Bool.rec true false pos) lo)
    (Nat.ble (Nat.add N (Nat.mul bv (Nat.sub (Nat.add (Nat.succ (Nat.div (Nat.mul fn rah) 1048576)) Dh)
        (Nat.div (Nat.mul fp ral) 1048576))))
      (Nat.add P (Nat.mul (Nat.add av (Nat.div (Nat.mul b 1024) a₁)) sat)))
    (seq (Nat.add N (Nat.mul bv (Nat.sub (Nat.succ (Nat.div (Nat.mul fp rah) 1048576))
        (Nat.add (Nat.div (Nat.mul fn ral) 1048576) Dl)))) fun N =>
      ite' (Nat.ble (Nat.mul b 1024) (Nat.mul av a₀))
        (Nat.ble N (Nat.add P (Nat.mul (Nat.sub av (Nat.succ (Nat.div (Nat.mul b 1024) a₀))) sat)))
        (Nat.ble (Nat.add N (Nat.mul (Nat.add 1048576 hm) (Nat.sub (Nat.succ (Nat.div (Nat.mul b gah) 1048576))
          (Nat.div (Nat.mul av p₀) q₀)))) P))) T) B

noncomputable def min' (x y : Nat) : Nat := Bool.rec y x (Nat.ble x y)
noncomputable def max' (x y : Nat) : Nat := Bool.rec x y (Nat.ble x y)

/-- Bounds from the values at the two corners, with `th₀ ≤ θ ≤ th₁` in units 2^-14. -/
noncomputable def finish (a₀ a₁ th₀ th₁ N₀ N₁ Y₁ q₀ ral Rh q₁ x₀ rl p₀ : Nat) (k : Bounds → Bool) : Bool :=
  seq (Nat.succ (Nat.div (Nat.mul (Nat.add N₀ 2048) 1048576) (Nat.sub Y₁ 2048))) fun rah =>
  seq (Nat.div (Nat.mul (Nat.sub N₁ 2048) 1048576) (Nat.add N₀ 2048)) fun Rl =>
  seq (Nat.div (Nat.mul ral (Nat.div (Nat.mul (Nat.mul a₁ (Nat.sub 2147483648 (Nat.add Y₁ 2048))) 1024)
    (Nat.add Y₁ 2048))) 1048576) fun kl =>
  seq (min' 524288 (Nat.succ (Nat.div (Nat.mul rah x₀) 1048576))) fun kh =>
  seq (Nat.succ (Nat.div (Nat.mul a₁ rah) 1024)) fun rh =>
  seq (Nat.div (Nat.mul (Nat.sub 524288 kh) 1024) a₁) fun D₁ =>
  seq (Nat.succ (Nat.div (Nat.mul (Nat.sub 524288 kl) 1024) a₀)) fun D₂ =>
  seq (Nat.add (Nat.div q₀ 2048) 2) fun q₀ =>
  seq (Bool.rec (Nat.succ (Nat.div (Nat.mul rah (Nat.add Y₁ 2048)) (Nat.sub q₁ 2048))) 1152921504606846976
    (Nat.ble q₁ 2048)) fun gah =>
  ite' (Nat.ble a₁ 1024)
    (seq (max' D₁ (Nat.sub (Nat.div (Nat.mul (Nat.add 16384 th₀) 64) 6) (Nat.mul a₁ 128))) fun Dl =>
     seq (Nat.succ (Nat.add (Nat.div (Nat.mul (Nat.add 16384 th₁) 64) 6) (Nat.mul a₁ 128))) fun D₄ =>
     seq (Bool.rec (min' D₂ D₄) D₄ (Nat.ble a₀ 0)) fun Dh =>
     k ⟨ral,rah,Rl,Rh,rl,rh,kl,kh,Dl,Dh,q₀,p₀,gah⟩)
    (k ⟨ral,rah,Rl,Rh,rl,rh,kl,kh,D₁,D₂,q₀,p₀,gah⟩)

/-- `u` is θ₁a₁ in units 2^-24 -/
noncomputable def bounds (a₀ a₁ th₀ th₁ u : Nat) (k : Bounds → Bool) : Bool :=
  corner (Nat.mul a₁ 2097152) (Nat.mul (Nat.mul th₀ a₀) 128) fun N₀ N₁ Y₁ q₀ =>
  ite' (Nat.ble a₀ 0)
    (seq (Nat.sub 524287 (Nat.div u 96)) fun ral => seq (Nat.add (Nat.div u 192) 699052) fun Rh =>
      seq (Nat.sub 2147483648 (Nat.mul u 128)) fun q₁ =>
      finish a₀ a₁ th₀ th₁ N₀ N₁ Y₁ q₀ ral Rh q₁ 1048576 0 0 k)
    (corner (Nat.mul a₀ 2097152) (Nat.mul u 128) fun M₀ M₁ Y₀ q₁ =>
      seq (Nat.div (Nat.mul (Nat.sub M₀ 2048) 1048576) (Nat.add Y₀ 2048)) fun ral =>
      seq (Bool.rec (Nat.succ (Nat.div (Nat.mul (Nat.add M₁ 2048) 1048576) (Nat.sub M₀ 2048))) 1048576
        (Nat.ble M₀ 2048)) fun Rh =>
      seq (Nat.succ (Nat.div (Nat.mul (Nat.mul a₀ (Nat.add (Nat.sub 2147483648 Y₀) 2048)) 1024) (Nat.sub Y₀ 2048))) fun x₀ =>
      seq (Nat.div (Nat.mul a₀ ral) 1024) fun rl =>
      seq (Nat.div (Nat.mul rl (Nat.sub Y₀ 2048)) 2147483648) fun p₀ =>
      finish a₀ a₁ th₀ th₁ N₀ N₁ Y₁ q₀ ral Rh q₁ x₀ rl p₀ k)

noncomputable def bounds' (pos : Bool) (a₀ a₁ m₀ m₁ : Nat) (k : Bounds → Bool) : Bool :=
  seq (Bool.rec m₀ (Nat.sub 16384 m₁) pos) fun th₀ => seq (Bool.rec m₁ (Nat.sub 16384 m₀) pos) fun th₁ =>
  seq (Nat.mul th₁ a₁) fun u => bounds a₀ a₁ th₀ th₁ u k

noncomputable def filterK (f : Test → Bool) (T : List Test) : (List Test → Bool) → Bool :=
  List.rec (fun k => k []) (fun t _ ih k => ite' (f t) (ih k) (ih fun l => k (t :: l))) T

/-- Bisection. Tests which hold on a box are dropped before it is divided. A box starting at 0 is used
only when a₁ ≤ 1 and θ₁a₁ ≤ 1/4. -/
noncomputable def cover (pos : Bool) (fuel : Nat) : Nat → Nat → Nat → Nat → List Test → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) (fun _ ih a₀ a₁ m₀ m₁ T =>
    let split (F : List Test) : Bool := List.rec true (fun _ _ _ =>
      ite' (Nat.ble (Nat.mul (Nat.sub a₁ a₀) 16384) (Nat.mul (Nat.mul 2 (Nat.sub m₁ m₀)) (max' 512 a₀)))
        (seq (Nat.div (Nat.add m₀ m₁) 2) fun c => ite' (ih a₀ a₁ m₀ c F) (ih a₀ a₁ c m₁ F) false)
        (seq (Nat.div (Nat.add a₀ a₁) 2) fun c => ite' (ih a₀ c m₀ m₁ F) (ih c a₁ m₀ m₁ F) false)) F
    ite' (Bool.rec true (Bool.rec false (Nat.ble (Nat.mul (Bool.rec m₁ (Nat.sub 16384 m₀) pos) a₁) 4194304)
        (Nat.ble a₁ 1024)) (Nat.ble a₀ 0))
      (bounds' pos a₀ a₁ m₀ m₁ fun B => filterK (test pos a₀ a₁ m₀ m₁ B) T split) (split T)) fuel

end Chord.AnalyticKernel.MeanBox
