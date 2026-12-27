module
public import OneSixteenth.CertCore

@[expose] public section

/-! Shift each Krawtchouk column by its zeroth entry. All intermediate
columns and their nonnegative linear combinations then live in Nat.
Only the final list needs conversion back to signed coefficients. -/
namespace FangHuang.Shift

def go (N M D : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, b => [b]
  | f+1, j, a, b => b :: go N M D f (j+1) b ((N*b + D - (M*b + j*a))/(f+1))

def offset (N m : ℕ) := (binGo N m).1
def raw (N m : ℕ) :=
  let C := offset N m
  go N (2*m) (2*m*C) N 0 0 (2*C)

def decode (C : ℕ) (l : List ℕ) := l.map fun (b : ℕ) => (b:ℤ) - C
def colZ (N m : ℕ) := decode (offset N m) (raw N m)

theorem step (j f m : ℕ) :
    kr (j+1) f m * (f+1) =
      (((j+(f+1):ℕ):ℤ) - 2*m) * kr j (f+1) m - j * kr (j-1) (f+2) m := by
  cases j with
  | zero => simpa [kr_zero_left] using kr_one f m
  | succ j =>
    rw [Nat.succ_sub_one, show j+1+(f+1) = j+f+2 by omega]
    have h := kr_rec j f m
    push_cast at h ⊢
    linarith

theorem advance (N m f j a b : ℕ) (hn : j + (f+1) = N)
    (ha : (j:ℤ) * a = j * (kr (j-1) (f+2) m + N.choose m))
    (hb : (b:ℤ) = kr j (f+1) m + N.choose m) :
    (((N*b + 2*m*N.choose m - (2*m*b + j*a))/(f+1) : ℕ) : ℤ) =
      kr (j+1) f m + N.choose m := by
  let z : ℤ := kr (j+1) f m + N.choose m
  have hz : 0 ≤ z := by
    have h := (abs_le.mp (kr_abs_le (j+1) f m)).1
    rw [show j+1+f = N by omega] at h
    unfold z
    omega
  have ez : (z.toNat:ℤ) = z := Int.toNat_of_nonneg hz
  have id : N*b + 2*m*N.choose m = 2*m*b + j*a + z.toNat*(f+1) := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [ez, ha, hb]
    have h := step j f m
    rw [hn] at h
    have hj : (j:ℤ) + (f+1) = N := by omega
    unfold z
    linear_combination -h - (N.choose m : ℤ) * hj
  rw [id, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (Nat.succ_pos f)]
  exact ez

theorem go_get (N m f j a b : ℕ) (hn : j + f = N)
    (ha : (j:ℤ) * a = j * (kr (j-1) (f+1) m + N.choose m))
    (hb : (b:ℤ) = kr j f m + N.choose m) (i : ℕ) (hi : i ≤ f) :
    (decode (N.choose m) (go N (2*m) (2*m*N.choose m) f j a b)).getD i 0 =
      kr (j+i) (f-i) m := by
  induction f generalizing i j a b with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [decode, go, hb]
  | succ f ih =>
    cases i with
    | zero => simp [decode, go, hb]
    | succ i =>
      rw [go, decode, List.map_cons, List.getD_cons_succ]
      simpa only [decode, Nat.succ_sub_succ_eq_sub, Nat.add_assoc, Nat.add_comm 1 i] using
        ih (j+1) b _ (by omega) (by rw [Nat.add_sub_cancel, hb])
          (advance N m f j a b hn ha hb) i (by omega)

theorem go_length (N M D f j a b : ℕ) : (go N M D f j a b).length = f+1 := by
  induction f generalizing j a b with
  | zero => rfl
  | succ f ih => rw [go, List.length_cons, ih]

theorem raw_length (N m : ℕ) : (raw N m).length = N+1 := go_length ..

theorem colZ_eq (N m : ℕ) : colZ N m = col N m := by
  have hl : (colZ N m).length = N+1 := by simp [colZ, decode, raw_length]
  apply List.ext_getElem
  · rw [hl, col_length]
  intro i hi hi'
  have le : i ≤ N := by omega
  have e : (colZ N m).getD i 0 = (col N m).getD i 0 := by
    rw [col_get _ _ _ le]
    simp only [colZ, raw, offset, binGo_eq]
    simpa using go_get N m N 0 0 (2*N.choose m) (by omega) (by simp)
      (by rw [kr_zero_left]; push_cast; ring) i le
  simpa [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using e

def addMul (c : ℕ) : List ℕ → List ℕ → List ℕ
  | a :: l, b :: r => (b + c*a) :: addMul c l r
  | _, r => r

def sumRaw (N : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => List.replicate (N+1) 0
  | p :: ps => addMul p.2 (raw N p.1) (sumRaw N ps)

def total (N : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => total N ps + p.2 * offset N p.1

def combZ (N : ℕ) (ps : List (ℕ × ℕ)) := decode (total N ps) (sumRaw N ps)

theorem decode_addMul (c A B : ℕ) (l r : List ℕ) (h : l.length = r.length) :
    decode (B+c*A) (addMul c l r) = axpy c (decode A l) (decode B r) := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [decode, axpy, addMul]
  | cons a l ih =>
    rcases r with _ | ⟨b, r⟩
    · simp at h
    have e := ih r (by simpa using h)
    simp only [decode] at e
    simp only [addMul, decode, List.map_cons, axpy, e, List.cons.injEq, and_true]
    push_cast
    ring

theorem combZ_eq (N : ℕ) (ps) : combZ N ps = comb N ps := by
  induction ps with
  | nil => simp [combZ, total, sumRaw, comb, decode]
  | cons p ps ih =>
    have h : (raw N p.1).length = (sumRaw N ps).length := by
      have h := congrArg List.length ih
      simpa [combZ, decode, comb_length, raw_length] using h.symm
    unfold combZ
    rw [total, sumRaw, decode_addMul _ _ _ _ _ h, comb, ← colZ_eq, ← ih]
    rfl

end FangHuang.Shift
