module

public import EH26.Table66Check

/-! Write a frame as a finite answer. The matrices are row-major
lists of scalar addresses and the references are read below a bound.
Reading the answer back gives the same frame, as an equality of
certificates, so no property of the frame is checked twice. -/

@[expose] public section
set_option maxHeartbeats 1000000
namespace EH26.Frame.Encode74
open Trajectory Cert50 Linear Place49 Lead52 Cert64 Syntax60
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Seed48 (Layout)

def flat (n k : Nat) (f : Fin n → Fin k → Nat) : List Nat :=
  (List.finRange n).flatMap fun i => (List.finRange k).map (f i)

theorem flat_succ (n k : Nat) (f : Fin (n+1) → Fin k → Nat) :
    flat (n+1) k f = (List.finRange k).map (f 0) ++ flat n k (fun i => f i.succ) := by
  simp [flat,List.finRange_succ,List.flatMap_map]

theorem flat_length (n k : Nat) (f : Fin n → Fin k → Nat) : (flat n k f).length = n*k := by
  induction n with
  | zero => simp [flat]
  | succ n ih => rw [flat_succ,List.length_append,ih,List.length_map,List.length_finRange,
      Nat.succ_mul,Nat.add_comm]

theorem flat_get (n k : Nat) (f : Fin n → Fin k → Nat) (i : Fin n) (j : Fin k) :
    (flat n k f)[i.val*k+j.val]? = some (f i j) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [flat_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · have h : (List.finRange k)[j.val]? = some j := by
        rw [List.getElem?_eq_getElem (by simp)]; simp
      rw [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by simp),
        List.getElem?_map,h]
      rfl
    · have e : (i.succ).val*k+j.val = k+(i.val*k+j.val) := by
        rw [Fin.val_succ,Nat.succ_mul]; omega
      rw [e,List.getElem?_append_right (by simp),List.length_map,List.length_finRange,
        Nat.add_sub_cancel_left]
      exact ih (fun i => f i.succ) i

theorem flat_mem {n k r : Nat} {f : Fin n → Fin k → Nat} (h : ∀ i j, f i j < r) :
    ∀ x ∈ flat n k f, x < r := by
  intro x hx
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact h i j

variable {A B : Type} (s : Schedule A) (l : Round A B) (T : Tests) {m d k : Nat}
  (ref : B → Bool → Nat → Nat) (N : Nat)
  (matrix : Fin m → Sentence) (basis : Fin k → Sentence) (region : Bool → Sentence)
  (terms : List Term) (p : Step)

/-- The part of a certificate which the answer has to describe. -/
def model (d : Nat) (L : Layout B (width (.play s l) (Table65.bound T)) m) : Cert A B where
  s := s
  l := l
  n := width (.play s l) (Table65.bound T)
  m := m
  d := d
  k := k
  layout := L
  ref := ref
  matrix := matrix
  basis := basis
  region := region
  terms := terms
  polys := []
  target _ := .zero
  program := .literal true
  priorTests := T
  slots := ⟨fun _ _ _ _ => [],fun _ _ _ => []⟩
  rules := .check (fun _ => True) (fun _ _ => True)
  recipe := ⟨p.oldCommon,p.oldLocal,fun _ => []⟩
  names _ := []
  races _ := []

theorem model_eq {m₁ m₂ k₁ k₂ : Nat} (em : m₁ = m₂) (ek : k₁ = k₂)
    {L₁ : Layout B (width (.play s l) (Table65.bound T)) m₁}
    {L₂ : Layout B (width (.play s l) (Table65.bound T)) m₂}
    {M₁ : Fin m₁ → Sentence} {M₂ : Fin m₂ → Sentence}
    {K₁ : Fin k₁ → Sentence} {K₂ : Fin k₂ → Sentence} {r₁ r₂ : B → Bool → Nat → Nat}
    (dim : ∀ b, L₁.dim b = L₂.dim b)
    (hD : ∀ b i j, (L₁.D b i j).val = (L₂.D b (i.cast (dim b)) j).val)
    (hB : ∀ b i j, (L₁.B b i j).val = (L₂.B b i (j.cast (dim b))).val)
    (ht : L₁.terms = L₂.terms) (hr : ∀ b z i, r₁ b z i = r₂ b z i)
    (hM : ∀ i, M₁ i = M₂ (i.cast em)) (hK : ∀ i, K₁ i = K₂ (i.cast ek)) :
    model s l T r₁ M₁ K₁ region terms p d L₁ = model s l T r₂ M₂ K₂ region terms p d L₂ := by
  subst em ek
  obtain ⟨dim₁,D₁,B₁,t₁⟩ := L₁
  obtain ⟨dim₂,D₂,B₂,t₂⟩ := L₂
  obtain rfl : dim₁ = dim₂ := funext dim
  obtain rfl : t₁ = t₂ := ht
  obtain rfl : D₁ = D₂ := funext fun b => funext fun i => funext fun j => Fin.ext (hD b i j)
  obtain rfl : B₁ = B₂ := funext fun b => funext fun i => funext fun j => Fin.ext (hB b i j)
  obtain rfl : r₁ = r₂ := funext fun b => funext fun z => funext (hr b z)
  obtain rfl : M₁ = M₂ := funext hM
  obtain rfl : K₁ = K₂ := funext hK
  rfl

variable (L : Layout B (width (.play s l) (Table65.bound T)) m)

def color (b : B) : Color where
  extra := L.dim b - 1
  inverse := flat _ _ fun i j => (L.D b i j).val
  forward := flat _ _ fun i j => (L.B b i j).val
  sharedRef := (List.range N).map (ref b true)
  localRef := (List.range N).map (ref b false)

/-- Every field used by the generated reader. The matrix sentences are
stored as a head and a tail because the format has at least one scalar. -/
def answer (hm : 0 < m) (d wd : Nat) (signs : List Field.Sign) (props : Table (List Nat)) :
    Answer where
  column := .int 1
  scalar := matrix ⟨0,hm⟩
  matrix := List.ofFn fun i : Fin (m-1) => matrix ⟨i.val+1,by omega⟩
  colors := l.new.map (color s l T ref N L)
  basis := List.ofFn basis
  region := region false
  first := region true
  dimension := d
  width := wd
  terms := terms
  coefficientSigns := signs
  proposals := props

def clip (b : B) (z : Bool) (i : Nat) := if i < N then ref b z i else 0

variable [DecidableEq B] (hm : 0 < m) (d wd : Nat) (signs : List Field.Sign)
  (props : Table (List Nat))
local notation "ans" => answer s l T ref N matrix basis region terms L hm d wd signs props

omit [DecidableEq B] in
theorem count : (ans).matrix.length+1 = m := by simp [answer]; omega

theorem color_eq (b : B) :
    Table66.color (ans) l.new.idxOf b = color s l T ref N L b := by
  simp only [Table66.color,answer,List.getElem?_map]
  rw [Word53.lookup (l.allB b)]
  rfl

theorem source_eq (dims : ∀ b, 0 < L.dim b) (ht : L.terms = Place49.terms s l (Table65.bound T)) :
    Table66.source s l (ans) p T l.new.idxOf =
      model s l T (clip ref N) matrix basis region terms p d L := by
  have dim (b : B) : (Table66.color (ans) l.new.idxOf b).extra+1 = L.dim b := by
    rw [color_eq]
    exact Nat.sub_add_cancel (dims b)
  have em := count s l T ref N matrix basis region terms L hm d wd signs props
  have low (x : Fin m) : x.val % ((ans).matrix.length+1) = x.val := by
    rw [em]; exact Nat.mod_eq_of_lt x.isLt
  have reg : (fun first => if first then (ans).first else (ans).region) = region := by
    funext b; cases b <;> rfl
  have hr (b : B) (z : Bool) (i : Nat) :
      (if z then (Table66.color (ans) l.new.idxOf b).sharedRef
        else (Table66.color (ans) l.new.idxOf b).localRef)[i]?.getD 0 = clip ref N b z i := by
    rw [color_eq]
    by_cases hi : i < N <;> cases z <;> simp [color,clip,hi]
  change model s l T _ _ _ (fun first => if first then (ans).first else (ans).region)
    terms p d (Table66.layout s l (ans) T l.new.idxOf) = _
  rw [reg]
  refine model_eq s l T region terms p em (by simp [answer]) dim ?_ ?_ ht.symm hr ?_ ?_
  · intro b i j
    change ((Table66.color (ans) l.new.idxOf b).inverse[i.val * _ + j.val]?.getD 0) % _ = _
    have h := flat_get _ _ (fun i j => (L.D b i j).val) (i.cast (dim b)) j
    rw [color_eq]
    change ((flat _ _ fun i j => (L.D b i j).val)[(i.cast (dim b)).val * _ + j.val]?.getD 0) % _ = _
    rw [h]
    exact low _
  · intro b i j
    change ((Table66.color (ans) l.new.idxOf b).forward[i.val *
      ((Table66.color (ans) l.new.idxOf b).extra+1) + j.val]?.getD 0) % _ = _
    have h := flat_get _ _ (fun i j => (L.B b i j).val) i (j.cast (dim b))
    rw [dim b,color_eq]
    change ((flat _ _ fun i j => (L.B b i j).val)[i.val * _ + (j.cast (dim b)).val]?.getD 0) % _ = _
    rw [h]
    exact low _
  · rintro ⟨_|i,hi⟩
    · rfl
    · simp [answer]; rfl
  · intro i
    simp only [answer,List.get_eq_getElem,List.getElem_ofFn]
    exact List.getElem_ofFn _

omit [DecidableEq B] in
/-- The static shape test accepts every encoded layout. -/
theorem shape (dims : ∀ b, 0 < L.dim b) :
    ∀ c ∈ (ans).colors, Table66.shape m (width (.play s l) (Table65.bound T)) c = true := by
  intro c hc
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
  have e : L.dim b - 1 + 1 = L.dim b := Nat.sub_add_cancel (dims b)
  simp only [Table66.shape,color,e,flat_length,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq,List.mem_append]
  refine ⟨⟨Nat.mul_comm _ _,trivial⟩,?_⟩
  rintro x (h|h)
  · exact flat_mem (fun i j => (L.D b i j).isLt) x h
  · exact flat_mem (fun i j => (L.B b i j).isLt) x h

end EH26.Frame.Encode74
