module

public import EH26.UniSturm

@[expose] public section

/-! Whole-line sign determination. The Rolle sample in a bounded
cell follows from the signs of p·Dp immediately inside both ends. -/
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

namespace P

def prod (l : List (P F)) := (algebra F).product l
theorem prod_nil : prod ([] : List (P F)) = C 1 := by
  change C ((1:Int):F) = _
  rw [Lean.Grind.Ring.intCast_one]

theorem prod_cons (p : P F) (l : List (P F)) :
    prod (p::l) = if p = 0 then prod l else p * prod l := by
  have h : sign p.info.1 = .zero ↔ p = 0 := by
    rw [← info_zero]
    simp only [sign]; split <;> grind
  change (if sign p.info.1 = .zero then prod l else p * prod l) = _
  simp only [h]

theorem prod_ne (l : List (P F)) : prod l ≠ 0 := by
  induction l with
  | nil =>
    rw [prod_nil]
    intro e
    exact Lean.Grind.Field.zero_ne_one (α:=F) (congrArg (fun p : P F => p 0) e.symm)
  | cons p l ih =>
    rw [prod_cons]; split
    · exact ih
    · rename_i h; exact mul_ne h ih

theorem factor_ne {l : List (P F)} {p : P F} {x : F} (h : prod l x ≠ 0)
    (m : p ∈ l) (hp : p ≠ 0) : p x ≠ 0 := by
  induction l with
  | nil => contradiction
  | cons q l ih =>
    rw [prod_cons] at h
    by_cases t : q = 0
    · rw [ite_eq_left t] at h
      exact ih h ((List.mem_cons.mp m).resolve_left (by grind))
    rw [ite_eq_right t,val_mul] at h
    rcases List.mem_cons.mp m with rfl|k
    · intro e; rw [e,Semiring.zero_mul] at h; contradiction
    · apply ih _ k
      intro e; rw [e,Semiring.mul_zero] at h; contradiction

theorem far_all (b : Bool) (l : List (P F)) :
    ∃ y, ∀ x, before b y x → ∀ p ∈ l, sign (p x) = endSign b p := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨y,h⟩ := ih
    obtain ⟨z,k⟩ := far b p
    obtain ⟨w,t⟩ := bound b [y,z]
    refine ⟨w,fun x u q m => ?_⟩
    rcases List.mem_cons.mp m with rfl|a
    · exact k x (trans (t z (by simp)) u)
    · exact h x (trans (t y (by simp)) u) q a

theorem closest (b : Bool) (x : F) (xs : List F) :
    (∀ y ∈ xs, ¬before b x y) ∨
    ∃ y ∈ xs, before b x y ∧ ∀ z ∈ xs, before b x z → ¬before b z y := by
  induction xs with
  | nil => left; simp
  | cons a xs ih =>
    rcases ih with h|⟨y,m,k,t⟩
    · by_cases e : before b x a
      · right
        refine ⟨a,List.mem_cons_self,e,fun z w u => ?_⟩
        rcases List.mem_cons.mp w with rfl|s
        · exact irr _ _
        · exact (h z s u).elim
      · left; intro z w
        rcases List.mem_cons.mp w with rfl|s
        · exact e
        · exact h _ s
    · right
      by_cases e : before b x a ∧ before b a y
      · refine ⟨a,List.mem_cons_self,e.1,fun z w u => ?_⟩
        rcases List.mem_cons.mp w with rfl|s
        · exact irr _ _
        · exact fun v => t _ s u (trans v e.2)
      · refine ⟨y,List.mem_cons_of_mem _ m,k,fun z w u => ?_⟩
        rcases List.mem_cons.mp w with rfl|s
        · exact fun v => e ⟨u,v⟩
        · exact t _ s u

variable (iv : IVT F)
include iv

theorem cell_sign {l : List (P F)} {b : Bool} {x y : F}
    (u : prod l x ≠ 0) (v : prod l y ≠ 0) (t : before b x y)
    (m : ∀ z, before b x z → before b z y → prod l z ≠ 0) :
    ∀ p ∈ l, sign (p y) = sign (p x) := by
  intro p hp
  by_cases e : p = 0
  · subst p; rfl
  exact sign_eq (const_sign iv t (factor_ne u hp e) (factor_ne v hp e)
    (fun z a c => factor_ne (m z a c) hp e)).symm

theorem ray {l : List (P F)} {b : Bool} {x : F}
    (u : prod l x ≠ 0) (h : ∀ y ∈ (prod l).roots, ¬before b x y) :
    ∀ p ∈ l, endSign b p = sign (p x) := by
  obtain ⟨z,k⟩ := far_all b l
  obtain ⟨y,t⟩ := bound b [x,z]
  have m : ∀ a, before b x a → prod l a ≠ 0 :=
    fun a w e => h _ ((mem _ _).mpr ⟨prod_ne _,e⟩) w
  have w := t x (by simp)
  intro p hp
  exact (k y (t z (by simp)) p hp).symm.trans
    (cell_sign iv u (m y w) w (fun a s _ => m a s) p hp)

theorem rolle {p : P F} {a b : F} (hp : p ≠ 0)
    (ha : p a = 0) (hb : p b = 0) (ab : a < b) :
    ∃ y ∈ (p*D p).roots, a < y ∧ y < b := by
  obtain ⟨x,ax,xb,e⟩ := (side_spec iv false a (p*D p)).inside (y:=b) ab
  obtain ⟨z,zb,xz,f⟩ := (side_spec iv true b (p*D p)).inside (y:=x) xb
  change a < x at ax; change x < z at xz; change z < b at zb
  rw [log_side iv hp ha] at e
  rw [log_side iv hp hb] at f
  change sg ((p*D p) x) = 1 at e
  change sg ((p*D p) z) = -1 at f
  have neg : (p*D p) x * (p*D p) z < 0 := by
    have h : sg ((p*D p) x * (p*D p) z) = -1 := by rw [sg_mul,e,f]; decide
    unfold sg sign at h; split at h <;> grind [Sign.val]
  obtain ⟨y,u,v,h⟩ := iv _ _ _ xz neg
  exact ⟨y,(mem _ _).mpr ⟨mul_ne hp (D_ne hp ha),h⟩,by grind⟩

theorem sample_point (l : List (P F)) (x : F) :
    (∃ y ∈ (prod l * D (prod l)).roots, ∀ p ∈ l, sign (p y) = sign (p x)) ∨
    (∀ p ∈ l, endSign false p = sign (p x)) ∨
    (∀ p ∈ l, endSign true p = sign (p x)) := by
  have hp := prod_ne l
  by_cases h : prod l x = 0
  · left
    refine ⟨x,(mem _ _).mpr ⟨mul_ne hp (D_ne hp h),?_⟩,fun _ _ => rfl⟩
    rw [val_mul,h,Semiring.zero_mul]
  rcases closest false x (prod l).roots with r|⟨b,m,t,k⟩
  · exact .inr (.inl (ray iv h r))
  rcases closest true x (prod l).roots with r|⟨a,n,u,j⟩
  · exact .inr (.inr (ray iv h r))
  left
  change a < x at u; change x < b at t
  obtain ⟨y,w,ay,yb⟩ := rolle iv hp ((mem _ _).mp n).2 ((mem _ _).mp m).2 (by grind)
  have nz : ∀ z, a < z → z < b → prod l z ≠ 0 := by
    intro z az zb e
    have mz := (mem _ _).mpr ⟨hp,e⟩
    by_cases s : x < z
    · exact k z mz s zb
    by_cases r : z < x
    · exact j z mz r az
    · have w : x = z := by grind
      subst z; contradiction
  refine ⟨y,w,?_⟩
  rcases total false x y with d|rfl|d
  · exact cell_sign iv h (nz y ay yb) d (fun z (i : x < z) (s : z < y) => nz z (by grind) (by grind))
  · exact fun _ _ => rfl
  · exact cell_sign iv (b:=true) h (nz y ay yb) d
      (fun z (i : z < x) (s : y < z) => nz z (by grind) (by grind))

theorem sample (n : Nat) (Q : Fin n → P F) (s : Fin n → Sign) :
    (∃ x, ∀ i, sign (Q i x) = s i) ↔
    (∃ x ∈ (prod (List.ofFn Q) * D (prod (List.ofFn Q))).roots, ∀ i, sign (Q i x) = s i) ∨
    (∀ i, endSign false (Q i) = s i) ∨ (∀ i, endSign true (Q i) = s i) := by
  have m (i : Fin n) : Q i ∈ List.ofFn Q := List.mem_ofFn.mpr ⟨i,rfl⟩
  constructor
  · rintro ⟨x,h⟩
    rcases sample_point iv (List.ofFn Q) x with ⟨y,t,k⟩|k|k
    · exact .inl ⟨y,t,fun i => (k _ (m i)).trans (h i)⟩
    · exact .inr (.inl (fun i => (k _ (m i)).trans (h i)))
    · exact .inr (.inr (fun i => (k _ (m i)).trans (h i)))
  · have both (b : Bool) (k : ∀ i, endSign b (Q i) = s i) : ∃ x, ∀ i, sign (Q i x) = s i := by
      obtain ⟨y,h⟩ := far_all b (List.ofFn Q)
      obtain ⟨x,t⟩ := next b y
      exact ⟨x,fun i => (h x t _ (m i)).trans (k i)⟩
    rintro (⟨x,_,h⟩|h|h)
    · exact ⟨x,h⟩
    · exact both false h
    · exact both true h

def library : Library (ops F) (P F) where
  toSturm := sturm iv
  sample := sample iv
  divide a b h := by
    change a ≠ ((0:Int):F) at h
    rw [Lean.Grind.Ring.intCast_zero] at h
    refine ⟨b*a⁻¹,?_⟩
    change b*a⁻¹*a = b
    rw [Semiring.mul_assoc,Lean.Grind.Field.inv_mul_cancel h,Semiring.mul_one]

theorem check_correct (p : Sentence) : check p = true ↔ p.holds (ops F) (empty (ops F)) :=
  (library iv).correct p

def decider : Decider (ops F) := ofLibrary (P F) ⟨library iv⟩

end P
end EH26.Sweep.Scalar.Field.Uni
