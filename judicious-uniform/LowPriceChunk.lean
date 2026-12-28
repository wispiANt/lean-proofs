module

public import SharedQuote

@[expose] public section

/-! Rows can be validated in independently replayable chunks. A dyadic
address supplies both the root bounds and the offset for decoding cuts. -/
open TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.PricePilot

structure Strip where
  trials : ℕ
  lo : Fr
  hi : Fr
  slack : Fr
  cap : Fr
  d : Fr
  z : Fr

namespace Strip

def box (q : Strip) (i m j n : ℕ) : Bounds :=
  ⟨frac i m,frac (i+1) m,(frac j n).div q.lo,(frac (j+1) n).div q.lo⟩

def Valid (q : Strip) (i m j n : ℕ) :=
  (q.box i m j n).box.Valid q.trials q.lo.val q.hi.val q.slack.val q.cap.val

variable {q : Strip} {i m j n : ℕ}

theorem left (a : q.Valid (2*i) (2*m) j n) (b : q.Valid (2*i+1) (2*m) j n) :
    q.Valid i m j n := by
  simp only [Valid,box,Bounds.box,vdiv,frac,vnat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one] at a b ⊢
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at a
  rw [show 2*(i:ℝ)+1+1 = 2*(i+1) by ring,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at b
  exact Box.Valid.split_s (c := (2*(i:ℝ)+1)/(2*m)) a b

theorem right (a : q.Valid i m (2*j) (2*n)) (b : q.Valid i m (2*j+1) (2*n)) :
    q.Valid i m j n := by
  simp only [Valid,box,Bounds.box,vdiv,frac,vnat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one] at a b ⊢
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at a
  rw [show 2*(j:ℝ)+1+1 = 2*(j+1) by ring,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at b
  exact Box.Valid.split_t (c := (2*(j:ℝ)+1)/(2*n)/q.lo.val) a b

private def decode (l : Fr) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Tree × ℕ
  | 0, code, _, _, _, _ => (.leaf, code)
  | depth+1, code, i, m, j, n =>
    let rest := code / 4
    if code % 4 = 0 then (.leaf,rest)
    else if code % 4 = 1 then (.base,rest)
    else if code % 4 = 2 then
      let a := decode l depth rest (2*i) (2*m) j n
      let b := decode l depth a.2 (2*i+1) (2*m) j n
      (.s (frac (2*i+1) (2*m)) a.1 b.1,b.2)
    else
      let a := decode l depth rest i m (2*j) (2*n)
      let b := decode l depth a.2 i m (2*j+1) (2*n)
      (.t ((frac (2*j+1) (2*n)).div l) a.1 b.1,b.2)


def check (q : Strip) (i m j n code : ℕ) :=
  let tree := (decode q.lo 64 code i m j n).1
  let B := q.box i m j n
  if q.slack.le (nat 0) then
    originTest q.trials q.lo q.hi q.cap q.d q.z &&
    tree.check q.trials q.lo q.hi q.cap q.d B
  else
    (q.d.pow 2).le q.slack &&
    tree.positive q.trials q.lo q.hi q.slack q.cap q.d B

theorem piece (q : Strip) (i m j n code : ℕ) (hm : 0 < q.trials)
    (hl : 0 < q.lo.val) (hr : 0 < q.hi.val) (ok : q.check i m j n code) :
    q.Valid i m j n := by
  unfold Valid
  simp only [check,vle,vnat,Nat.cast_zero] at ok
  split at ok
  next h =>
    rw [le_antisymm h q.slack.nn]
    rw [Bool.and_eq_true] at ok
    exact Tree.sound hm hl hr (origin_ok hm hl hr ok.1) ok.2
  next h =>
    rw [Bool.and_eq_true] at ok
    exact Tree.positive_sound hm hl hr (not_le.mp h) (by simpa using ok.1) ok.2

def quote (q : Strip) (hl : 0 < q.lo.val) (ok : q.Valid 0 1 0 1) : Quote :=
  ⟨q.trials,q.lo,q.hi,q.slack,q.cap,hl,by
    unfold Valid at ok
    apply ok.root hl <;> simp [box,Bounds.box,frac]⟩

end Strip
end AllColours.PricePilot
