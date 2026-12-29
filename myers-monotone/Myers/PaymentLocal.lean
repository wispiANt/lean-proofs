module

public import Myers.PaymentDirection

@[expose] public section

/-! Reduction to the bounded local search and a complete
local certificate for the first case. -/
namespace Myers.Payment

def raw (h a b c d : ℕ) :=
  a*c + b*d + Hodd 2 (a+b) 0 h + Hodd 2 0 (c+d) h +
    Hodd 2 a d h + Hodd 2 b c h
def defect (h a b c d : ℕ) : ℤ := (raw h a b c d : ℤ) - w 6 h

theorem H_clip (h x y X Y : ℕ)
    (hx : min x (R 2 h) = min X (R 2 h))
    (hy : min y (R 3 h) = min Y (R 3 h)) :
    Hodd 2 x y h = Hodd 2 X Y h := by
  have he (i) (hi : i ≤ h) :
      P (fun j => R 2 j - x) i - y = P (fun j => R 2 j - X) i - Y := by
    have h₁ : P (fun j => R 2 j - x) i = P (fun j => R 2 j - X) i := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have := R_mono 2 (show j ≤ h by omega)
      dsimp only
      omega
    have h₂ : P (fun j => R 2 j - x) i ≤ R 3 h := by
      apply le_trans _ (R_mono 3 hi)
      change _ ≤ w (3+1) i
      rw [w_succ]
      exact P_mono (g := R 2) (fun _ => Nat.sub_le _ _) i
    omega
  exact le_antisymm (Pit_mono' (fun i hi => (he i hi).le) 2)
    (Pit_mono' (fun i hi => (he i hi).ge) 2)

theorem raw_clip (h a b c d : ℕ) :
    let M := R 2 h
    let Q := R 3 h
    raw h (min a M) (min b M) (min c Q) (min d Q) ≤ raw h a b c d := by
  dsimp only
  unfold raw
  rw [H_clip h (min a _ + min b _) 0 (a+b) 0 (by omega) rfl,
      H_clip h 0 (min c _ + min d _) 0 (c+d) rfl (by omega),
      H_clip h (min a _) (min d _) a d (by omega) (by omega),
      H_clip h (min b _) (min c _) b c (by omega) (by omega)]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _))
      (Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _))) _) _) _) _

def H1 (x y : ℕ) := 2*(1-x-y) + ((1-x)+(3-x)-y)

theorem H1_eq (x y : ℕ) : Hodd 2 x y 1 = H1 x y := by
  change P (P (fun i => P (fun j => R 2 j - x) i - y)) 1 = _
  simp only [P_succ, P_zero, show R 2 0 = 1 by decide, show R 2 1 = 3 by decide, H1]
  omega

theorem raw_one_small : ∀ a ∈ List.range 4, ∀ b ∈ List.range 4,
    ∀ c ∈ List.range 5, ∀ d ∈ List.range 5,
    let t := a*c+b*d+H1 (a+b) 0 + H1 0 (c+d) + H1 a d + H1 b c
    t < 6 → a = 1 ∧ b = 1 ∧ c = 2 ∧ d = 2 ∧ t = 5 := by
  decide +kernel

theorem raw_one {a b c d : ℕ} (hr : raw 1 a b c d < w 6 1) :
    a = 1 ∧ b = 1 ∧ c = 2 ∧ d = 2 ∧ raw 1 a b c d = 5 := by
  have ht := raw_clip 1 a b c d
  have he := raw_one_small (min a 3) (List.mem_range.mpr (by omega))
    (min b 3) (List.mem_range.mpr (by omega)) (min c 4) (List.mem_range.mpr (by omega))
    (min d 4) (List.mem_range.mpr (by omega))
  rw [show w 6 1 = 6 by decide] at hr
  simp only [show R 2 1 = 3 by decide, show R 3 1 = 4 by decide, raw, H1_eq] at ht
  simp only [raw, H1_eq] at hr ⊢
  specialize he (lt_of_le_of_lt ht hr)
  omega

variable {α : Type*} [LinearOrder α]

omit [LinearOrder α] in
theorem few_triangles (r : α → α → Bool)
    (l : List α) (h : edges r l ≤ 1) : triangles r l = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [edges] at h
    rw [triangles, ih (by omega), zero_add]
    have hh : (l.filter (r y)).length ≤ 1 := by omega
    cases he : l.filter (r y) with
    | nil => rfl
    | cons z a =>
      rw [he, List.length_cons] at hh
      have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
      simp [ha, edges]

theorem local_one (x : α) (a : List α) (c d : ℕ) (e : ℤ) :
    let v := profile x a
    let z := charge e (defect 1 v.a v.b c d)
    z = 0 ∨ Covered (table 1) (v,z) := by
  dsimp only
  by_cases hh : raw 1 (profile x a).a (profile x a).b c d < w 6 1
  · right
    obtain ⟨ha,hb,_,_,hr⟩ := raw_one hh
    have he : profile x a = ⟨1,1,0,0⟩ := by
      unfold profile at *
      simp only at ha hb
      rw [few_triangles below _ ha.le, few_triangles above _ hb.le, ha, hb]
    refine ⟨1, ?_, ?_⟩
    · rw [he]; change ((⟨1,1,0,0⟩ : Profile),1) ∈ table 1; decide
    · simp only [charge, defect, hr, show w 6 1 = 6 by decide]
      omega
  · left
    unfold charge defect
    omega

end Myers.Payment
