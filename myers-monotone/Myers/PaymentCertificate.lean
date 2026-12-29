module

public import Myers.PaymentCap

@[expose] public section

/-! No assumption on the four outer counts is needed:
first clip the four arguments of E₁. Its failures are interior, so the
original arguments are recovered exactly. In E₂ through E₄ use clipped
arguments also for the opposite pair counts, with a weaker admissibility
test at the cap. -/
namespace Myers.Payment

def totalDefect (h : ℕ) (v : Profile) (x y c d : ℕ) :=
  defect h v.a v.b c d + defect h v.b x d v.r + defect h x y v.r v.s + defect h y v.a v.s c

def localCharge (h : ℕ) (v : Profile) (x y c d : ℕ) :=
  charge (totalDefect h v x y c d) (defect h v.a v.b c d)

def clipped (h a b c d : ℕ) :=
  defect h (min a (R 2 h)) (min b (R 2 h)) (min c (R 3 h)) (min d (R 3 h))

theorem clipped_le (h a b c d : ℕ) : clipped h a b c d ≤ defect h a b c d :=
  sub_le_sub (Nat.cast_le.mpr (raw_clip h a b c d)) le_rfl

def estimate (h : ℕ) (v : Profile) (x y c d : ℕ) :=
  charge (defect h v.a v.b c d + clipped h v.b x d v.r +
    clipped h x y v.r v.s + clipped h y v.a v.s c) (defect h v.a v.b c d)

theorem estimate_le (h : ℕ) (v : Profile) (x y c d : ℕ) :
    localCharge h v x y c d ≤ estimate h v (min x (R 2 h)) (min y (R 2 h)) c d := by
  have h₂ := clipped_le h v.b x d v.r
  have h₃ := clipped_le h x y v.r v.s
  have h₄ := clipped_le h y v.a v.s c
  unfold localCharge totalDefect estimate charge
  simp only [clipped, min_assoc, min_self] at *
  omega

/-- Finite upper cap for any charge, including uncharged profiles. -/
def bound (v : Profile) : Table → ℕ
  | [] => 0
  | (p,z)::l => if p = v then z else bound v l

theorem bound_spec (v : Profile) (opts : Table) (z : ℕ) (hz : z ≤ bound v opts) :
    z = 0 ∨ Covered opts (v,z) := by
  induction opts with
  | nil => left; exact Nat.eq_zero_of_le_zero hz
  | cons e l ih =>
    obtain ⟨p,c⟩ := e
    rw [bound] at hz
    split at hz
    · subst p
      exact Or.inr ⟨c, by simp, hz⟩
    · rcases ih hz with h | ⟨t,hm,hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨t,List.mem_cons_of_mem _ hm,hc⟩

def Limits (h a b c d : ℕ) : Prop :=
  let M := R 2 h
  let Q := R 3 h
  a < M ∧ b < M ∧ c < Q ∧ d < Q ∧
  (∀ r ∈ List.range (cap a+1), ∀ s ∈ List.range (cap b+1),
   ∀ x ∈ List.range (M+1), x = M ∨ c ≤ cap x →
   ∀ y ∈ List.range (M+1), y = M ∨ d ≤ cap y →
    estimate h ⟨a,b,r,s⟩ x y c d ≤ bound ⟨a,b,r,s⟩ (table h))

def Certificate (h : ℕ) : Prop :=
  ∀ a ∈ List.range (R 2 h+1), ∀ b ∈ List.range (R 2 h+1),
  ∀ c ∈ List.range (R 3 h+1), ∀ d ∈ List.range (R 3 h+1),
    raw h a b c d < w 6 h → Limits h a b c d

def Admissible (v : Profile) : Prop :=
  (v.a ≤ 91 → v.r ≤ cap v.a) ∧ (v.b ≤ 91 → v.s ≤ cap v.b)

theorem profile_admissible {α : Type*} [LinearOrder α] (x : α) (a : List α) :
    Admissible (profile x a) :=
  ⟨cap_bound _ _, cap_bound _ _⟩

theorem cert_sound {h : ℕ} (hM : R 2 h ≤ 91) (hc : Certificate h)
    (v u : Profile) (hv : Admissible v) (hu : Admissible u) :
    let z := localCharge h v u.a u.b u.r u.s
    z = 0 ∨ Covered (table h) (v,z) := by
  dsimp only
  by_cases hf : raw h v.a v.b u.r u.s < w 6 h
  · have ha := hc (min v.a _) (List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))
      (min v.b _) (List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))
      (min u.r _) (List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))
      (min u.s _) (List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))
      ((raw_clip h v.a v.b u.r u.s).trans_lt hf)
    obtain ⟨h₁,h₂,h₃,h₄,ha⟩ := ha
    rw [min_eq_left (show v.a ≤ R 2 h by omega), min_eq_left (show v.b ≤ R 2 h by omega),
        min_eq_left (show u.r ≤ R 3 h by omega), min_eq_left (show u.s ≤ R 3 h by omega)] at ha
    apply bound_spec
    apply le_trans (estimate_le _ _ _ _ _ _)
    apply ha v.r (List.mem_range.mpr (Nat.lt_succ_of_le (hv.1 (by omega))))
      v.s (List.mem_range.mpr (Nat.lt_succ_of_le (hv.2 (by omega))))
      _ (List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))) ?_
      _ (List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))) ?_
    · rcases le_total u.a (R 2 h) with he | he
      · right; rw [min_eq_left he]; exact hu.1 (he.trans hM)
      · left; exact min_eq_right he
    · rcases le_total u.b (R 2 h) with he | he
      · right; rw [min_eq_left he]; exact hu.2 (he.trans hM)
      · left; exact min_eq_right he
  · left
    unfold localCharge charge defect
    omega

end Myers.Payment
