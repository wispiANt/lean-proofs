module

public import EH26.UniSide

@[expose] public section

/-! Leading signs at both infinities, including non-Archimedean fields. -/
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
open scoped Classical
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

namespace P

def endSign (b : Bool) (p : P F) := (algebra F).infinity b p

theorem end_C (b : Bool) (c : F) : endSign b (C c) = sign c := by
  change Line.orient b (C c).info.2 (sign (C c).info.1) = _
  rw [info_C]; cases b <;> rfl

theorem end_step (b : Bool) (a : F) (p : P F) (hp : p ≠ 0) :
    (endSign b (C a+X*p)).val = (if b then -1 else 1) * (endSign b p).val := by
  change (Line.orient b (C a+X*p).info.2 (sign (C a+X*p).info.1)).val =
    _ * (Line.orient b p.info.2 (sign p.info.1)).val
  rw [info_step _ _ hp]
  cases b
  · exact (Int.one_mul _).symm
  · have t : p.info.2 % 2 = 1 ∨ p.info.2 % 2 = 0 := by omega
    rcases t with h|h
    · have h' : (p.info.2+1)%2 = 0 := by omega
      cases sign p.info.1 <;> simp [Line.orient,h,h',Sign.flip,Sign.val]
    · have h' : (p.info.2+1)%2 = 1 := by omega
      cases sign p.info.1 <;> simp [Line.orient,h,h',Sign.flip,Sign.val]

theorem far_threshold (b : Bool) (a d : F) (hd : 0 < d) :
    ∃ y, ∀ x, before b y x →
      (if b then -x else x) * d > a+1 ∧ (if b then -x else x)*d > -a+1 ∧
      0 < (if b then -x else x) := by
  let u := (a+1)*d⁻¹
  let v := (-a+1)*d⁻¹
  have k := Lean.Grind.Field.inv_mul_cancel (a:=d) (by grind)
  have hu : u*d = a+1 := by unfold u; grind
  have hv : v*d = -a+1 := by unfold v; grind
  obtain ⟨y,h⟩ := above [u,v,0]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have := h u (.inl rfl)
  have := h v (.inr (.inl rfl))
  have := h 0 (.inr (.inr rfl))
  have f (x : F) (t : y < x) : x*d > a+1 ∧ x*d > -a+1 ∧ 0 < x := by
    have := OrderedRing.mul_lt_mul_of_pos_right (a:=u) (b:=x) (by grind) hd
    have := OrderedRing.mul_lt_mul_of_pos_right (a:=v) (b:=x) (by grind) hd
    grind
  cases b
  · exact ⟨y,f⟩
  · exact ⟨-y,fun x (t : x < -y) => f (-x) (by grind)⟩

theorem dominate {x a v d : F} (hd : 0 < d) (t : x*d > a+1 ∧ x*d > -a+1 ∧ 0 < x)
    (h : v ≤ -d ∨ d ≤ v) :
    (a+x*v ≤ -1 ∨ 1 ≤ a+x*v) ∧ sg (a+x*v) = sg v := by
  have := OrderedRing.zero_lt_one (R:=F)
  cases h with
  | inl u =>
    have := OrderedRing.mul_le_mul_of_nonneg_left u (c:=x) (by grind)
    exact ⟨.inl (by grind),by rw [sg_neg (a:=a+x*v) (by grind),sg_neg (a:=v) (by grind)]⟩
  | inr u =>
    have := OrderedRing.mul_le_mul_of_nonneg_left u (c:=x) (by grind)
    exact ⟨.inr (by grind),by rw [sg_pos (a:=a+x*v) (by grind),sg_pos (a:=v) (by grind)]⟩

theorem dominate_both (b : Bool) {x a v d : F} (hd : 0 < d)
    (t : (if b then -x else x) * d > a+1 ∧ (if b then -x else x)*d > -a+1 ∧
      0 < (if b then -x else x)) (h : v ≤ -d ∨ d ≤ v) :
    (a+x*v ≤ -1 ∨ 1 ≤ a+x*v) ∧ sg (a+x*v) = (if b then -1 else 1) * sg v := by
  cases b
  · simpa using dominate (x:=x) (a:=a) hd t h
  · have r := dominate (x:=-x) (a:=a) (v:=-v) hd t (by grind)
    have eq : sg (-v) = -1 * sg v := by
      rw [show -v = (-1)*v by grind,sg_mul,sg_neg OrderedRing.neg_one_lt_zero]
    rw [show -x * -v = x*v by grind,eq] at r
    exact r

theorem far_aux (b : Bool) (p : P F) (hp : p ≠ 0) :
    ∃ d y, 0 < d ∧ ∀ x, before b y x →
      (p x ≤ -d ∨ d ≤ p x) ∧ sg (p x) = (endSign b p).val := by
  induction p using horner with
  | base => contradiction
  | step a p ih =>
    by_cases h : p = 0
    · subst p
      have e : C a + X*0 = C a := by apply ext; intro; simp only [val_add,val_mul,val_zero]; grind
      rw [e] at hp ⊢
      have hn : a ≠ 0 := by intro w; subst a; exact hp rfl
      rw [end_C]
      by_cases k : 0 < a
      · exact ⟨a,0,k,fun x _ => ⟨.inr (by simp only [val_C]; grind),rfl⟩⟩
      · exact ⟨-a,0,by grind,fun x _ => ⟨.inl (by simp only [val_C]; grind),rfl⟩⟩
    obtain ⟨d,y,hd,e⟩ := ih h
    obtain ⟨w,k⟩ := far_threshold b a d hd
    obtain ⟨z,t⟩ := bound b [y,w]
    refine ⟨1,z,OrderedRing.zero_lt_one,fun x hx => ?_⟩
    have u := e x (trans (t y (by simp)) hx)
    have v := k x (trans (t w (by simp)) hx)
    rw [end_step b _ _ h,← u.2]
    exact dominate_both b hd v u.1

theorem far (b : Bool) (p : P F) :
    ∃ y, ∀ x, before b y x → sign (p x) = endSign b p := by
  by_cases hp : p = 0
  · subst p; exact ⟨0,fun _ _ => (end_C b 0).symm⟩
  obtain ⟨_,y,_,h⟩ := far_aux b p hp
  refine ⟨y,fun x hx => ?_⟩
  have e : (sign (p x)).val = (endSign b p).val := (h x hx).2
  generalize sign (p x) = s at *
  generalize endSign b p = r at *
  cases s <;> cases r <;> grind [Sign.val]

theorem end_delta (p q : P F) :
    (endSign false p).val * (endSign false q).val -
    (endSign true p).val * (endSign true q).val =
    2 * Euclid.jump (sign p.info.1) (sign q.info.1) p.info.2 q.info.2 := by
  change (Line.orient false p.info.2 (sign p.info.1)).val * (Line.orient false q.info.2 (sign q.info.1)).val -
    (Line.orient true p.info.2 (sign p.info.1)).val * (Line.orient true q.info.2 (sign q.info.1)).val = _
  have flip (s : Sign) : s.flip.val = -s.val := by cases s <;> rfl
  simp only [Line.orient,Bool.false_and,Bool.true_and,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte,Euclid.jump]
  split <;> split <;> split <;> first | omega | (simp only [flip]; grind)

end P
end EH26.Sweep.Scalar.Field.Uni
