module

public import EH26.MixedForms66

/-! Integer rows on heterogeneous symbols with positive denominators.
A column is chosen before the word, pivot, side, position and ordering.
Its non-common support follows a single occurrence. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Column67
open Std Lean.Grind Linear Group54 Basis66 Describe60 Trajectory Joint55 MixedForms66
open scoped Classical
variable {G A B J : Type} [IntModule G]

abbrev Col (A B : Type) := A ⊕ B → Row

def place (c : Col A B) (s : Bool) (p i : Nat) (j : Name A B) : Row :=
  if j.1 = s ∧ j.2.2 = Sum.elim (fun _ => p) (fun _ => i) j.2.1 then c j.2.1 else []

def read (Y : A ⊕ B → Index → List G) (f : Nat → Index) (j : Name A B) :=
  Y j.2.1 (f j.2.2)

def eval (js : List J) (V : J → List G) (c : J → Row) :=
  aggregate js (fun j => dot (c j) (V j))

theorem eval_sum (js : List J) (V : J → List G) (c d : J → Row) :
    eval js V (fun j => sum (c j) (d j)) = eval js V c + eval js V d := by
  induction js with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons j js ih =>
    unfold eval aggregate at *
    simp only [List.foldr_cons,ih]; rw [dot_sum]
    grind

theorem eval_scale (js : List J) (V : J → List G) (c : J → Row) (m : Int) :
    eval js V (fun j => times m (c j)) = m • eval js V c := by
  induction js with
  | nil => exact (IntModule.zsmul_zero _).symm
  | cons j js ih =>
    unfold eval aggregate at *
    simp only [List.foldr_cons,ih]; rw [dot_times,IntModule.zsmul_add]

theorem eval_zero (js : List J) (V : J → List G) : eval js V (fun _ => []) = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih => exact (AddCommMonoid.zero_add _).trans ih

theorem eval_spike [DecidableEq J] (js : List J) (V : J → List G) (j : J) (p : Row)
    (nd : js.Nodup) :
    eval js V (fun k => if k = j then p else []) =
      if j ∈ js then dot p (V j) else 0 := by
  induction js with
  | nil => simp [eval,aggregate]
  | cons a js ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    change dot (if a = j then p else []) (V a) + eval js V _ = _
    rw [ih tail]
    by_cases e : a = j
    · subst a; simp [out,AddCommMonoid.add_zero]
    simp [e,Ne.symm e,dot,AddCommMonoid.zero_add]

def Located (js : List (Name A B)) (s : Bool) (p i : Nat) :=
  js.Nodup ∧ (∀ a, (s,Sum.inl a,p) ∈ js) ∧ (∀ b, (s,Sum.inr b,i) ∈ js)

def Enc (Y : A ⊕ B → Index → List G) (inside : Index → Prop)
    (fixed : Bool) (x : Index → G) :=
  ∃ m : Nat, 0 < m ∧ ∃ c : Col A B, (fixed = true → ∀ b, c (.inr b) = []) ∧
    ∀ js s p i, Located js s p i → ∀ f, inside (f i) →
      eval js (read Y f) (place c s p i) = m • x (f i)

variable {Y : A ⊕ B → Index → List G} {inside : Index → Prop}
    {fixed : Bool} {x y z : Index → G}

theorem Enc.zero : Enc Y inside fixed (fun _ => 0) := by
  refine ⟨1,by decide,fun _ => [],by simp,?_⟩
  intro js s p i _ f _
  rw [NatModule.nsmul_zero]
  rw [show place (fun _ => []) s p i = (fun _ => []) by funext; simp [place]]
  exact eval_zero js (read Y f)

theorem Enc.change (h : Enc Y inside fixed x) (e : ∀ i, inside i → x i = y i) :
    Enc Y inside fixed y := by
  obtain ⟨m,hm,c,s,ok⟩ := h
  exact ⟨m,hm,c,s,fun js d p i l f hi => by rw [ok js d p i l f hi,e _ hi]⟩

theorem Enc.localize (h : Enc Y inside true x) : Enc Y inside false x := by
  obtain ⟨m,hm,c,_,ok⟩ := h
  exact ⟨m,hm,c,by simp,ok⟩

theorem Enc.solve (u : Enc Y inside fixed x) (v : Enc Y inside fixed y)
    {k : Nat} (hk : 0 < k) (e : ∀ i, inside i → x i + y i = k • z i) :
    Enc Y inside fixed z := by
  obtain ⟨m,hm,c,sc,hc⟩ := u
  obtain ⟨n,hn,d,sd,hd⟩ := v
  let t : Col A B := fun j => sum (times n (c j)) (times m (d j))
  refine ⟨n*m*k,Nat.mul_pos (Nat.mul_pos hn hm) hk,t,?_,?_⟩
  · intro h b
    unfold t; rw [sc h b,sd h b]
    rfl
  intro js s p i loc f hi
  have eq : place t s p i = fun j =>
      sum (times n (place c s p i j)) (times m (place d s p i j)) := by
    funext j
    unfold place
    split <;> rfl
  rw [eq,eval_sum,eval_scale,eval_scale,hc js s p i loc f hi,hd js s p i loc f hi,
    IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_natCast_eq_nsmul,
    ← NatModule.mul_nsmul,← NatModule.mul_nsmul,Nat.mul_comm m n,
    ← NatModule.nsmul_add,e _ hi,NatModule.mul_nsmul (n*m) k]

theorem Enc.spike (u : A ⊕ B) (r : Row) (supp : fixed = true → ∀ b, Sum.inr b ≠ u)
    (e : ∀ f : Nat → Index, ∀ p i : Nat, inside (f i) →
      dot r (Y u (f (Sum.elim (fun _ => p) (fun _ => i) u))) = x (f i)) :
    Enc Y inside fixed x := by
  let c : Col A B := fun v => if v = u then r else []
  refine ⟨1,by decide,c,fun h b => if_neg (supp h b),?_⟩
  intro js s p i loc f hi
  let j : Name A B := (s,u,Sum.elim (fun _ => p) (fun _ => i) u)
  have mem : j ∈ js := by
    unfold j
    cases u with
    | inl a => exact loc.2.1 a
    | inr b => exact loc.2.2 b
  have eq : place c s p i = fun k => if k = j then r else [] := by
    funext k
    obtain ⟨d,a,l⟩ := k
    simp only [place,c,j,Prod.mk.injEq]
    split <;> split <;> grind
  rw [eq,NatModule.one_nsmul]
  refine (eval_spike js (read Y f) j r loc.1).trans ?_
  rw [if_pos mem]
  exact e f p i hi

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  {C : List G} {w : Index → List G} (hom : Group54.Homogeneous C w)
  {p : B → Row} {q : A → Row}
  (H : Anchors (fun b => inc w (p b))) {P Q : Row → List Row}
  {ps qs : List Row}

local notation "K" => (C ++ (w H.l ++ w H.r))
local notation "V" => generators H (P ∘ p) (Q ∘ q) C

theorem common_row (F : Flag K qs Q) (covers : ∀ u ∈ qs, ∃ a, q a = u)
    (r : Row) : Enc V H.Inside true (fun _ => dot r K) := by
  apply F.induction (fun u => Enc V H.Inside true (fun _ => dot u K)) _ _ r
  · intro u h
    rw [h]
    exact .zero
  intro a ha u n t hn ih
  obtain ⟨i,rfl⟩ := covers a ha
  have b : Enc V H.Inside true (fun _ => dot (combine t (Q (q i))) K) := by
    apply Enc.spike (.inl i) t (by simp)
    intro f y j _
    exact combination _ _ _
  apply ih.solve b hn
  intro j _
  rw [dot_sum,dot_neg,dot_times,IntModule.zsmul_natCast_eq_nsmul]
  grind

include hom in
theorem local_row (F : Flag K qs Q) (covers : ∀ u ∈ qs, ∃ a, q a = u)
    (D : Flag (increments w H.l H.r) ps P) (rep : ∀ u ∈ ps, ∃ b, p b = u)
    (r : Row) : Enc V H.Inside false (fun j => dot r (w j)) := by
  have left (z : Row) : Enc V H.Inside false (fun _ => dot z (w H.l)) := by
    have proj : Project K K (w H.l) (w H.l) :=
      (Project.tail rfl rfl).trans (Project.head rfl)
    obtain ⟨v,ev,_⟩ := proj.2 z
    exact (common_row (P:=P) H F covers v).localize.change (fun _ _ => ev)
  have right (z : Row) : Enc V H.Inside false (fun _ => dot z (w H.r)) := by
    have proj : Project K K (w H.r) (w H.r) :=
      (Project.tail rfl rfl).trans (Project.tail rfl rfl)
    obtain ⟨v,ev,_⟩ := proj.2 z
    exact (common_row (P:=P) H F covers v).localize.change (fun _ _ => ev)
  apply D.induction (fun u => Enc V H.Inside false (fun j => dot u (w j))) _ _ r
  · intro u h
    apply (left u).change
    intro j hj
    rw [increments,diff_dot u (hom.width _ _),diff] at h
    obtain ⟨_,_,e,a,b⟩ := hom.two H.room hj.1
    have m := (row b u).add (row a u).neg
    have := m.lt Group54.zero e
    have := Group54.zero.lt m e
    grind
  intro a ha u n t hn ih
  obtain ⟨i,rfl⟩ := rep a ha
  let z := combine t (P (p i))
  have single : Enc V H.Inside false (fun j => dot z (w j)) := by
    by_cases rise : Distance.Rising (inc w (p i))
    · have d : Enc V H.Inside false (fun j => diff z (w H.l) (w j)) := by
        apply Enc.spike (.inr i) t (by simp)
        intro f y j _
        change dot t (Basis66.values (interval H i (f j)) (P (p i))) = _
        rw [interval,if_pos rise,Basis66.values,combination,increments,diff_dot _ (hom.width _ _)]
      apply d.solve (left z) (show 0 < 1 by decide)
      intro j _
      rw [diff,NatModule.one_nsmul]
      grind
    · have d : Enc V H.Inside false (fun j => -diff z (w j) (w H.r)) := by
        apply Enc.spike (.inr i) (times (-1) t) (by simp)
        intro f y j _
        change dot (times (-1) t) (Basis66.values (interval H i (f j)) (P (p i))) = _
        rw [dot_neg,interval,if_neg rise,Basis66.values,combination,increments,diff_dot _ (hom.width _ _)]
      apply d.solve (right z) (show 0 < 1 by decide)
      intro j _
      rw [diff,NatModule.one_nsmul]
      grind
  apply ih.solve single hn
  intro j _
  rw [dot_sum,dot_neg,dot_times,IntModule.zsmul_natCast_eq_nsmul]
  unfold z
  grind

end EH26.Frame.Column67
