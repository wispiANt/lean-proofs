module

public import OrdinaryDiversity.Replay
public import OrdinaryDiversity.Caps

@[expose] public section

namespace FranklWang.Replay

/-- Soundness of a box is conditional on its validity flag. Successful
comparison checks the flag of both operands. Values here are in raw ticks. -/
def Holds (a : Box) (x : ℝ) :=
  a.ok = true → (a.l : ℝ) ≤ x ∧ x ≤ (a.h : ℝ)

variable {a b : Box} {x y : ℝ}

private theorem Spos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by decide)

theorem Holds.strict (h : Holds a x) (g : Holds b y) (e : lt a b = true) : x < y := by
  simp only [lt,Bool.and_eq_true,decide_eq_true_eq] at e
  exact lt_of_le_of_lt (h e.1.1).2 (lt_of_lt_of_le (by exact_mod_cast e.2) (g e.1.2).1)

private theorem floor_le (n : Nat) {d : Nat} (hd : 0 < d) :
    ((n/d : Nat) : ℝ) ≤ (n : ℝ)/d := by
  rw [le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
  exact_mod_cast Nat.div_mul_le_self n d

private theorem ceil_ge (n : Nat) {d : Nat} (hd : 0 < d) :
    (n : ℝ)/d ≤ (((n+d-1)/d : Nat) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
  have g := Nat.lt_mul_div_succ (n+d-1) hd
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d] at g
  exact_mod_cast (show n ≤ (n+d-1)/d*d by omega)

theorem dot_holds (n : Nat) : Holds (dot n) n := fun _ => ⟨le_rfl,le_rfl⟩

theorem frac_holds (n d : Nat) : Holds (frac n d) ((n : ℝ)*S/d) := by
  intro ok
  have hd : 0 < d := of_decide_eq_true ok
  rw [← Nat.cast_mul]
  exact ⟨floor_le _ hd,ceil_ge _ hd⟩

theorem Holds.add (h : Holds a x) (g : Holds b y) : Holds (a+b) (x+y) := by
  intro ok
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from ok)
  change ((a.l+b.l : Nat) : ℝ) ≤ _ ∧ _ ≤ ((a.h+b.h : Nat) : ℝ)
  rw [Nat.cast_add,Nat.cast_add]
  exact ⟨add_le_add (h p).1 (g q).1,add_le_add (h p).2 (g q).2⟩

theorem Holds.sub (h : Holds a x) (g : Holds b y) : Holds (a-b) (x-y) := by
  intro ok
  change (a.ok && b.ok && b.h ≤ a.l) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨l,u⟩ := h ok.1.1
  obtain ⟨m,v⟩ := g ok.1.2
  have e : b.l ≤ a.h := by
    exact_mod_cast (m.trans (v.trans ((show (b.h : ℝ) ≤ a.l by exact_mod_cast ok.2).trans
      (l.trans u))))
  change ((a.l-b.h : Nat) : ℝ) ≤ _ ∧ _ ≤ ((a.h-b.l : Nat) : ℝ)
  rw [Nat.cast_sub ok.2,Nat.cast_sub e]
  exact ⟨sub_le_sub l v,sub_le_sub u m⟩

theorem Holds.product (h : Holds a x) (g : Holds b y) : Holds (a*b) (x*y/S) := by
  intro ok
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from ok)
  have sp : 0 < S := by decide
  have lo := floor_le (a.l*b.l) sp
  have hi := ceil_ge (a.h*b.h) sp
  rw [Nat.cast_mul] at lo hi
  have xn := (Nat.cast_nonneg _).trans (h p).1
  have yn := (Nat.cast_nonneg _).trans (g q).1
  exact ⟨lo.trans (div_le_div_of_nonneg_right
    (mul_le_mul (h p).1 (g q).1 (by positivity) xn) Spos.le),
    (div_le_div_of_nonneg_right
      (mul_le_mul (h p).2 (g q).2 yn (by positivity)) Spos.le).trans hi⟩

theorem Holds.quotient (h : Holds a x) (g : Holds b y) : Holds (a/b) (x*S/y) := by
  intro ok
  change (a.ok && b.ok && 0 < b.l) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨p,q⟩ := ok.1
  have hl : (0 : ℝ) < b.l := by exact_mod_cast ok.2
  have hy := hl.trans_le (g q).1
  have hh := hy.trans_le (g q).2
  have lo := floor_le (a.l*S) (show 0 < b.h by exact_mod_cast hh)
  have hi := ceil_ge (a.h*S) ok.2
  rw [Nat.cast_mul] at lo hi
  have xn := (Nat.cast_nonneg _).trans (h p).1
  have sp := Spos
  exact ⟨lo.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (h p).1 sp.le)
      hy (g q).2),
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (h p).2 sp.le)
      hl (g q).1).trans hi⟩

theorem root_bounds (n : Nat) (h : (root n).ok = true) :
    ((root n).l : ℝ)^2 ≤ (n : ℝ)*S ∧ (n : ℝ)*S < ((root n).h : ℝ)^2 := by
  have g : (root n).l*(root n).l ≤ n*S ∧ n*S < (root n).h*(root n).h := by
    unfold root at *
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact h
  rw [pow_two,pow_two]
  exact_mod_cast g

private theorem radical_aux (u v : Box) (h : Holds a x) (hy : 0 ≤ y) (he : y^2 = x*S)
    (lo : u.ok = true → (u.l : ℝ)^2 ≤ (a.l : ℝ)*S ∧ (a.l : ℝ)*S < (u.h : ℝ)^2)
    (hi : v.ok = true → (v.l : ℝ)^2 ≤ (a.h : ℝ)*S ∧ (a.h : ℝ)*S < (v.h : ℝ)^2) :
    Holds ⟨u.l, v.h, a.ok && u.ok && v.ok⟩ y := by
  intro ok
  change (a.ok && u.ok && v.ok) = true at ok
  simp only [Bool.and_eq_true] at ok
  have g := (lo ok.1.2).1.trans (mul_le_mul_of_nonneg_right (h ok.1.1).1 Spos.le)
  have j := (mul_le_mul_of_nonneg_right (h ok.1.1).2 Spos.le).trans_lt (hi ok.2).2
  change (u.l : ℝ) ≤ y ∧ y ≤ v.h
  exact ⟨le_of_sq_le_sq (g.trans_eq he.symm) hy,
    le_of_sq_le_sq (he.trans_le j.le) (Nat.cast_nonneg _)⟩

theorem Holds.radical (h : Holds a x) (hy : 0 ≤ y) (he : y^2 = x*S) :
    Holds (Replay.radical a) y := by
  exact radical_aux (root a.l) (root a.h) h hy he (root_bounds _) (root_bounds _)

end FranklWang.Replay
