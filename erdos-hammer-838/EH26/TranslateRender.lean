module

public import EH26.TranslateLocal

/-! Depths zero and one store the common point and private interval.
Subsequent depths store the triangle offers by time and answer. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

open Field.Uni (ops)
abbrev Within (u : Family) := Slot u × Slot u → Bool
abbrev One (u : Family) := Unary (Node u) (Slot u) (Label u)
abbrev Two (u : Family) := Edge (Node u) (Slot u)

def ix (k : Nat) (p : 0 < k) (i : Nat) : Fin k :=
  if h : i < k then ⟨i,h⟩ else ⟨0,p⟩

@[simp] theorem ix_val {k : Nat} (p : 0 < k) (i : Fin k) : ix k p i.val = i :=
  dif_pos i.isLt

def access {F : Type} (d : Slot u) (s : Saved u F) (p : Point2 F) (v : Bands u F) :
    Env F
  | 0,_,j => p (ix 2 (by decide) j)
  | 1,_,j => v d (ix 2 (by decide) j)
  | t+2,x,j => s (d,ix _ (width_pos u) t) (ix _ (Nat.succ_pos _) x) (ix 6 (by decide) j)

def offerVars : Render.Offers := fun t x =>
  ((.var (t+2) x 0,.var (t+2) x 1),(.var (t+2) x 2,.var (t+2) x 3),
    (.var (t+2) x 4,.var (t+2) x 5))

def body (d : Slot u) (s : Schedule) (y : Nat) :=
  (Render.localTest s.stop (kind d) (s.q 0) y offerVars
    (.var 0 0 0,.var 0 0 1) (.var 1 0 0,.var 1 0 1)).compile

def accepts (d : Slot u) (l : Schedule) (y : Nat) (s : Saved u R) (p : Point2 R)
    (v : Bands u R) := (body d l y).holds (ops R) (access d s p v)

def sep (r : Within u) (v w : Bands u R) :=
  ∀ d e, r (d,e) = true → v d 1 < w e 0

def single (a : One u) (c : Record u) (s : Saved u R) (p : Point2 R) (v : Bands u R) :=
  (∀ d, v d 0 < v d 1) ∧
  (∀ d, ∀ y ≤ (kind d).last, c d y = true → accepts d (a.1 d) y s p v) ∧
    sep a.2.2 v v

def pair (a : Two u) (v w : Bands u R) := sep a.1.2 v w ∧ sep a.2.2 w v

noncomputable def spec (u : Family) : Spec (Node u) (Slot u) (Label u) (Move u R)
    (Bit u) (Record u) (Saved u R) (Point2 R) (Bands u R) where
  labels := labels u
  prec := precedence u
  moves := localGame u
  tests := ⟨single,fun a _ _ _ _ _ _ _ => pair a⟩

def cross (r : Within u) (v w : Bands u Term) :=
  Sentence.all (List.finRange u.types.length) fun d =>
    Sentence.all (List.finRange u.types.length) fun e =>
      if r (d,e) then .less (v d 1) (w e 0) else .truth true

def test (a : One u) (c : Record u) (s : Saved u Term) (p : Point2 Term) (v : Bands u Term) :=
  let ds := List.finRange u.types.length
  Sentence.both (.all ds fun d => .less (v d 0) (v d 1))
    (.both (.all ds fun d => .all (List.range ((kind d).last+1)) fun y =>
      if c d y then Trajectory.Subst.apply (access d s p v) (body d (a.1 d) y) else .truth true)
      (cross a.2.2 v v))


noncomputable section

def value {k d} (e : Env R) (s : Matrix Term k d) : Matrix R k d :=
  fun i => Term.values (ops R) e (s i)

theorem cross_ok (e : Env R) (r : Within u) (v w : Bands u Term) :
    (cross r v w).holds (ops R) e ↔ sep r (value e v) (value e w) := by
  simp only [cross,Sentence.all_iff,Sweep.Pivot.fin_mem,true_implies,sep]
  apply forall_congr'; intro i
  apply forall_congr'; intro j
  cases h : r (i,j) <;> simp only [Bool.false_eq_true,if_false,if_true,Sentence.holds,
    false_implies,true_implies]
  · rfl

def evaluate (e : Env R) (s : Saved u Term) : Saved u R := fun a => value e (s a)

theorem test_ok (e : Env R) (a : One u) (c : Record u) (s : Saved u Term)
    (p : Point2 Term) (v : Bands u Term) :
    (test a c s p v).holds (ops R) e ↔
      single a c (evaluate e s) (Term.values (ops R) e p) (value e v) := by
  simp only [test,Sentence.holds,Sentence.all_iff,Sweep.Pivot.fin_mem,true_implies,
    List.mem_range,Nat.lt_succ_iff,cross_ok,single]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  apply forall_congr'; intro d
  apply forall_congr'; intro y
  apply forall_congr'; intro _
  split
  next h =>
    simp only [h,true_implies]
    exact Trajectory.Subst.holds (f:=access d s p v)
      (by intro t i j; cases t with
          | zero => rfl
          | succ t => cases t <;> rfl) _
  next h => exact iff_of_true rfl (fun g => False.elim (h g))

def index {k d : Nat} (i : Fin k) (j : Fin d) : Fin (k*d) :=
  ⟨i.val*d+j.val,by
    have h := Nat.mul_le_mul_right d i.isLt
    rw [Nat.succ_mul] at h
    omega⟩

def unpack {F k d} (v : Vec F (k*d)) : Matrix F k d :=
  fun i j => v (index i j)

def array (k d : Nat) : Names R (Matrix R k d) where
  dim := k*d
  unpack := unpack
  onto M := by
    have inj (i i' : Fin k) (j j' : Fin d) (h : index i j = index i' j') :
        i = i' ∧ j = j' := by
      have e := congrArg Fin.val h
      simp only [index] at e
      have ne (a b : Nat) (p : a < b) : a*d+d ≤ b*d := by
        simpa only [Nat.succ_mul] using Nat.mul_le_mul_right d p
      have f : i.val = i'.val := by
        rcases Nat.lt_trichotomy i.val i'.val with lt|eq|lt
        · have := ne _ _ lt; omega
        · exact eq
        · have := ne _ _ lt; omega
      rw [f] at e
      exact ⟨Fin.ext f,Fin.ext (by omega)⟩
    classical
    refine ⟨fun z => if h : ∃ i : Fin k, ∃ j : Fin d, index i j = z then
      M h.choose h.choose_spec.choose else 0,?_⟩
    funext i j
    have h : ∃ a : Fin k, ∃ b : Fin d, index a b = index i j := ⟨i,j,rfl⟩
    simp only [unpack,dif_pos h]
    obtain ⟨p,q⟩ := inj _ _ _ _ h.choose_spec.choose_spec
    rw [q,p]

def rendering (u : Family) : EH26.Sweep.Scalar.Render (spec u) (ops R) (Saved u Term) where
  move := array _ _
  common := ⟨2,id,fun x => ⟨x,rfl⟩⟩
  privateVal := array _ _
  replies := Sweep.finite _
  legal l a c b := inferInstanceAs (Decidable (legal l a c b))
  eval := evaluate
  start _ _ _ _ := .int 0
  up s a i j := (s a i j).up
  save _ a _ s z _ := store a s (unpack z)
  init_ok _ _ := rfl
  up_ok M e s := by funext a i j; exact Term.up_eval _ M e _
  save_ok e l a c s z b := by
    funext i
    change value e (if i = a then unpack z else s i) =
      (if i = a then unpack (Term.values (ops R) e z) else value e (s i))
    split <;> rfl
  unary a c s p v := test a c s p (unpack v)
  binary a _ _ _ _ _ _ _ v w :=
    .both (cross a.1.2 (unpack v) (unpack w)) (cross a.2.2 (unpack w) (unpack v))
  unary_ok e a c s p v := test_ok e a c s p (unpack v)
  binary_ok e a _ _ _ _ _ _ _ v w :=
    and_congr (cross_ok e _ (unpack v) (unpack w)) (cross_ok e _ (unpack w) (unpack v))

end
end EH26.Geo.Words.Game.Translate
