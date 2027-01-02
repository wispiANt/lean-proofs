module

public import Green24.Faces

@[expose] public section

namespace Green24.Cone

/-- A nonnegative sum of squares evaluated in polarized form. -/
def gram : List Ray → Ray → Ray → Int
  | [], _, _ => 0
  | v::vs, p, q => dot v p * dot v q + gram vs p q

theorem linear_dot (v : Ray) : Linear (dot v) := by
  constructor <;> intros <;> simp only [dot,add,scale] <;> grind

theorem gram_upper (vs : List Ray) : Upper (gram vs) := by
  induction vs with
  | nil =>
    constructor <;> intro q <;> constructor <;> intros <;> simp [gram]
  | cons v vs ih =>
    have h : Bi (fun p q => dot v p * dot v q) := by
      constructor
      · intro q
        simp only [Int.mul_comm _ (dot v q)]
        exact (linear_dot v).multiple _
      exact fun p => (linear_dot v).multiple _
    exact h.upper.plus ih

theorem gram_diag (vs : List Ray) (p : Ray) : 0 ≤ gram vs p p := by
  induction vs with
  | nil => exact Int.le_refl _
  | cons v vs ih => exact Int.add_nonneg (Column.sq _) ih

/-- The last strategy always has positive coefficient. -/
inductive Mix where
  | last (k : Nat) (s : Strategy)
  | more (k : Nat) (s : Strategy) (rest : Mix)

def mixValue (both : Bool) : Mix → Ray → Ray → Int
  | .last k s, p, q => (k+1:Int)*value both s p q
  | .more k s rest, p, q => (k:Int)*value both s p q + mixValue both rest p q

theorem mix_upper (both : Bool) (m : Mix) : Upper (mixValue both m) := by
  induction m with
  | last k s => exact (upper_value both s).times (show 0 ≤ (k+1:Int) by omega)
  | more k s _ ih => exact ((upper_value both s).times (Int.natCast_nonneg k)).plus ih

theorem mix_pos {both : Bool} {p : Ray} (h : ¬Covered both p) (m : Mix) :
    0 < mixValue both m p p := by
  have pos (s : Strategy) : 0 < value both s p p :=
    Int.lt_of_not_ge fun e => h ⟨s,e⟩
  induction m with
  | last k s => exact Int.mul_pos (show 0 < (k+1:Int) by omega) (pos s)
  | more k s _ ih =>
    have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt (pos s))
    rw [mixValue]
    omega

def mixtureOK (both : Bool) (m : Mix) (vs rays : List Ray) :=
  rays.all fun p => rays.all fun q => decide (mixValue both m p q + gram vs p q ≤ 0)

theorem mixture_sound {both : Bool} {m : Mix} {vs rays : List Ray}
    (ok : mixtureOK both m vs rays = true) : Certified both rays := by
  intro p hp
  simp only [mixtureOK,List.all_eq_true,decide_eq_true_eq] at ok
  have e := ((mix_upper both m).plus (gram_upper vs)).hull ok hp
  apply Classical.byContradiction
  intro bad
  have := mix_pos bad m
  have := gram_diag vs p
  omega

end Green24.Cone
