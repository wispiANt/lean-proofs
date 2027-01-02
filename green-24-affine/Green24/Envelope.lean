module

public import Green24.Histogram

@[expose] public section

namespace Green24

/-- On the increasing linear segment of the minority cap the
largest score occurs at one of the two ends. -/
theorem endpoint {d r l v t : Nat} (a : l ≤ v) (b : v ≤ t) (c : t ≤ r) :
    d*v+H (r-v) ≤ max (d*l+H (r-l)) (d*t+H (r-t)) := by
  have l' : r-l=(r-v)+(v-l) := by omega
  have v' : r-v=(r-t)+(t-v) := by omega
  by_cases h : 3*d ≤ (r-l)+(r-v)
  · have p := Nat.mul_le_mul_right (v-l) h
    have e : 3*(d*v)+(r-v)*(r-v) ≤ 3*(d*l)+(r-l)*(r-l) := by
      have x : d*v=d*l+d*(v-l) := by rw [← Nat.mul_add]; congr 1; omega
      rw [l'] at p ⊢
      rw [x]
      grind
    unfold H
    omega
  · have p := Nat.mul_le_mul_right (t-v) (show (r-v)+(r-t) ≤ 3*d by omega)
    have e : 3*(d*v)+(r-v)*(r-v) ≤ 3*(d*t)+(r-t)*(r-t) := by
      have x : d*t=d*v+d*(t-v) := by rw [← Nat.mul_add]; congr 1; omega
      rw [v'] at p ⊢
      rw [x]
      grind
    unfold H
    omega

def envelope (r d z l : Nat) :=
  let p := min r (z/d)
  max (min z (d*l)+H (r-l))
    (max (if l ≤ p then d*p+H (r-p) else 0) (if p < r then z+H (r-(p+1)) else 0))

theorem envelope_bound {r d z l v y : Nat} (a : l ≤ v) (b : v ≤ r)
    (slope : y ≤ d*v) (bound : y ≤ z) (dp : 0 < d) :
    y+H (r-v) ≤ envelope r d z l := by
  let p := min r (z/d)
  change _ ≤ max _ (max (if l ≤ p then d*p+H (r-p) else 0) (if p < r then z+H (r-(p+1)) else 0))
  by_cases h : v ≤ p
  · have z' := (Nat.le_div_iff_mul_le dp).mp (show l ≤ z/d by unfold p at h; omega)
    rw [Nat.mul_comm l] at z'
    rw [if_pos (show l ≤ p by omega)]
    have e := endpoint (d := d) a h (show p ≤ r by unfold p; omega)
    omega
  · rw [if_pos (show p < r by omega)]
    have := hmono (show r-v ≤ r-(p+1) by omega)
    omega

def tailTotal (a b c : Cell) := a.d*b.mass + b.d*c.mass + c.d*a.mass

theorem tail_envelope (a b c : Cell) {m u v l : Nat} (lv : l ≤ v) (vm : v+u ≤ m)
    (dp : 0 < a.d+b.d+c.d) :
    tailScore a b c m u v ≤
      envelope (m-u) (a.d+b.d+c.d) (tailTotal a b c) l := by
  unfold tailScore
  rw [← Nat.sub_sub]
  apply envelope_bound lv (by omega) _ _ dp
  · have aux (x y : Nat) : kernel x y v ≤ x*v :=
      Nat.le_trans (kernel_slope x y v) (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (aux _ _) (aux _ _)) (aux _ _)
  · exact Nat.add_le_add (Nat.add_le_add (kernel_product _ _ _) (kernel_product _ _ _))
      (kernel_product _ _ _)

def envelopeScore (a b c : Cell) (m n : Nat) (paid : Bool) :=
  peak n fun u => histSlot a b c paid u +
    envelope (m-u) (a.d+b.d+c.d) (tailTotal a b c) (if u=0 then 1 else 0)

theorem hist_envelope (a b c : Cell) (m n : Nat) (paid : Bool) (dp : 0 < a.d+b.d+c.d)
    (np : 0 < n) (nm : n ≤ m) :
    histScore a b c m n paid ≤ envelopeScore a b c m n paid := by
  apply peak_le
  intro u hu
  apply Nat.le_trans _ (peak_ok hu)
  apply Nat.add_le_add_left
  split
  · rename_i h
    apply peak_le
    intro v hv
    exact tail_envelope a b c (by omega) (by omega) dp
  · rename_i h
    apply peak_le
    intro v hv
    exact tail_envelope a b c (by omega) (by omega) dp

def envelopeCost (m : Nat) (h : Profile) (paid : Bool) :=
  let n := cutoff m h
  let d := h.sum.d
  let r := min (K d) h.dSquares + h.dot + d*d/2
  let t := if paid then K h.sum.c+r else
    min (min (K m) (coarseInside h)) (min (K h.sum.c) h.cSquares+r)
  t + pairPeak m (envelopeScore h.a h.c h.b m n paid) (envelopeScore h.a h.b h.c m n paid)

theorem cost_bound (m : Nat) (h : Profile) (paid : Bool) (dp : 0 < h.sum.d) (lo : 4 ≤ m) :
    histCost m h paid ≤ envelopeCost m h paid := by
  have s : 0 < h.a.d+h.b.d+h.c.d := dp
  have np : 0 < cutoff m h := by unfold cutoff; split <;> omega
  have nm : cutoff m h ≤ m := by unfold cutoff; split <;> omega
  have l := hist_envelope h.a h.c h.b m _ paid (by omega) np nm
  have r := hist_envelope h.a h.b h.c m _ paid s np nm
  unfold histCost envelopeCost
  apply Nat.add_le_add_left
  unfold pairPeak
  omega

def screenRow (m : Nat) (a b c : Cell) :=
  let h := Profile.mk a b c
  if h.sum.d=0 ∨ h.sum.c<h.sum.d then true else
  decide (envelopeCost m h false ≤ m*m) || decide (envelopeCost m h true ≤ m*m) ||
    histRows m a b c

theorem row_sound (m : Nat) (a b c : Cell) (lo : 4 ≤ m)
    (test : screenRow m a b c = true) : histRows m a b c = true := by
  unfold screenRow at test
  dsimp only at test
  unfold histRows
  dsimp only
  split
  · rfl
  rename_i h
  rw [if_neg h] at test
  rw [Bool.or_eq_true,Bool.or_eq_true] at test
  rcases test with (q|q)|q
  · have p := cost_bound m ⟨a,b,c⟩ false (by omega) lo
    exact (Bool.or_eq_true _ _).mpr (.inl ((Bool.or_eq_true _ _).mpr
      (.inl (decide_eq_true (Nat.le_trans p (of_decide_eq_true q))))))
  · have p := cost_bound m ⟨a,b,c⟩ true (by omega) lo
    exact (Bool.or_eq_true _ _).mpr (.inl ((Bool.or_eq_true _ _).mpr
      (.inr (decide_eq_true (Nat.le_trans p (of_decide_eq_true q))))))
  · unfold histRows at q
    dsimp only at q
    rw [if_neg h] at q
    exact q

def screenPair (m i j x y : Nat) :=
  let a := Cell.mk x 0 (i-x)
  let b := Cell.mk y 0 (j-y)
  if a.key ≤ b.key then coarseRow (m-i-j) fun c =>
    if b.key ≤ c.key then screenRow m a b c else true
  else true

def screenBatch (m i j : Nat) :=
  every i fun x => every j (screenPair m i j x)

theorem checked_batch {m i j : Nat} (lo : 4 ≤ m) (ok : screenBatch m i j = true) :
    histBatch m i j = true := by
  unfold histBatch coarseRow
  refine every_mono ok fun x hx => every_mono hx fun y hy => ?_
  unfold screenPair at hy
  dsimp only at hy
  split at hy
  · rename_i h
    refine every_mono hy fun z hz => ?_
    dsimp only at hz ⊢
    split at hz
    · rename_i t
      rw [if_pos ⟨h,t⟩]
      exact row_sound _ _ _ _ lo hz
    rename_i t
    rw [if_neg (by omega)]
  · rename_i h
    apply every_mono (n := m-i-j) (f := fun _ => true) (by
      generalize m-i-j=k
      induction k with
      | zero => rfl
      | succ k ih => simpa [every] using ih)
    intro z _
    dsimp only
    rw [if_neg (by omega)]

def screenedSize (m : Nat) := every m fun i => every (m-i) (screenBatch m i)

theorem screen_split {m : Nat} (lo : 4 ≤ m) (ne : m ≠ 7)
    (ok : screenedSize m = true) : SplitStep m :=
  split_of_hist ne (every_mono ok (fun _ hi => every_mono hi (fun _ hj => checked_batch lo hj)))

end Green24
