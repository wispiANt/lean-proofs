module

public import Init

@[expose] public section
namespace Spanning.Euler
variable {α : Type}

/-- Sum over selections of h positions, retaining multiplicity even
when some labels are equal. -/
def half : Nat → List α → (List α → Nat) → Nat
  | 0, _, f => f []
  | _+1, [], _ => 0
  | h+1, x :: xs, f => half h xs (fun s => f (x :: s)) + half (h+1) xs f

/-- Choose one endpoint of each pair independently. -/
def pairSum : List (α × α) → (List α → Nat) → Nat
  | [], f => f []
  | (x,y) :: es, f => pairSum es (fun s => f (x :: s)) + pairSum es (fun s => f (y :: s))

def ends : List (α × α) → List α
  | [] => []
  | (x,y) :: es => x :: y :: ends es

def central (h : Nat) : Nat :=
  half h (List.replicate (2*h) ()) (fun _ => 1)

def Symmetric (f : List α → Nat) : Prop :=
  ∀ s t, s.Perm t → f s = f t

private def partners : List α → (α → List α → Nat) → Nat
  | [], _ => 0
  | x :: xs, F => F x xs + partners xs (fun y r => F y (x :: r))

private theorem partners_add (L : List α) (F G : α → List α → Nat) :
    partners L (fun y r => F y r + G y r) = partners L F + partners L G := by
  induction L generalizing F G with
  | nil => rfl
  | cons x xs ih =>
    simp only [partners]
    rw [ih (fun y r => F y (x :: r)) (fun y r => G y (x :: r))]
    omega

private theorem partners_cmp (L : List α) (F G : α → List α → Nat) (a b : Nat)
    (test : ∀ y r, (y :: r).Perm L → a*F y r ≤ b*G y r) :
    a*partners L F ≤ b*partners L G := by
  induction L generalizing F G with
  | nil => simp [partners]
  | cons x xs ih =>
    rw [partners,partners,Nat.mul_add,Nat.mul_add]
    refine Nat.add_le_add (test x xs .rfl) (ih _ _ ?_)
    intro y r p
    exact test y (x :: r) ((List.Perm.swap x y r).trans (p.cons x))

/-- Every selection is counted once for each unselected position. -/
private theorem outside (h : Nat) (L : List α) (f : List α → Nat) :
    partners L (fun _ r => half h r f) + h*half h L f = L.length*half h L f := by
  induction L generalizing h f with
  | nil => cases h <;> simp [partners,half]
  | cons x xs ih =>
    cases h with
    | zero =>
      have prev := ih 0 f
      simp only [Nat.zero_mul,half,Nat.add_zero] at prev
      simp only [partners,half,List.length_cons,Nat.succ_mul,Nat.zero_mul,Nat.add_zero,prev]
      omega
    | succ h =>
      let fx := fun s => f (x :: s)
      have prev := ih h fx
      have skip := ih (h+1) f
      rw [partners]
      simp only [half,List.length_cons]
      rw [partners_add xs (fun _ r => half h r fx) (fun _ r => half (h+1) r f)]
      simp only [Nat.succ_mul,Nat.mul_add,fx] at *
      omega

private theorem half_congr (L : List α) (h : Nat) {f g : List α → Nat}
    (eq : ∀ s, f s = g s) : half h L f = half h L g := by rw [funext eq]

theorem Symmetric.cons {f : List α → Nat} (sym : Symmetric f) (x : α) :
    Symmetric (fun s => f (x :: s)) := fun _ _ p => sym _ _ (p.cons x)

/-- Every selection is counted once for each selected position. -/
private theorem inside (h : Nat) (L : List α) (f : List α → Nat) (sym : Symmetric f) :
    partners L (fun y r => half h r (fun s => f (y :: s))) = (h+1)*half (h+1) L f := by
  induction L generalizing h f with
  | nil => simp [partners,half]
  | cons x xs ih =>
    cases h with
    | zero =>
      have prev := ih 0 f sym
      simp only [half,Nat.zero_add,Nat.one_mul] at prev
      simp only [partners,half,Nat.zero_add,Nat.one_mul,prev]
    | succ h =>
      let fx := fun s => f (x :: s)
      have prev := ih h fx (sym.cons x)
      have skip := ih (h+1) f sym
      have flip (y : α) (r : List α) :
          half h r (fun s => f (y :: x :: s)) = half h r (fun s => fx (y :: s)) :=
        half_congr r h (fun s => sym _ _ (List.Perm.swap x y s))
      rw [partners]
      simp only [half,flip]
      rw [partners_add xs (fun y r => half h r (fun s => fx (y :: s)))
        (fun y r => half (h+1) r (fun s => f (y :: s))),prev,skip,Nat.mul_add]
      simp only [Nat.succ_mul,fx]
      omega

theorem half_add (h : Nat) (L : List α) (f g : List α → Nat) :
    half h L (fun s => f s + g s) = half h L f + half h L g := by
  induction L generalizing h f g with
  | nil => cases h <;> simp [half]
  | cons x xs ih =>
    cases h with
    | zero => rfl
    | succ h =>
      simp only [half]
      rw [ih h (fun s => f (x :: s)) (fun s => g (x :: s)),ih (h+1) f g]
      omega

theorem pairSum_add (E : List (α × α)) (f g : List α → Nat) :
    pairSum E (fun s => f s + g s) = pairSum E f + pairSum E g := by
  induction E generalizing f g with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    simp only [pairSum]
    rw [ih (fun s => f (x :: s)) (fun s => g (x :: s)),
      ih (fun s => f (y :: s)) (fun s => g (y :: s))]
    omega

/-- Fix the first position, sum over its possible partners, and pick
one of those two positions. Every half-selection has h+1 partners on
the opposite side of that selection. -/
private theorem count_partners (h : Nat) (x : α) (L : List α) (len : L.length = 2*h+1)
    (f : List α → Nat) (sym : Symmetric f) :
    partners L (fun y r => half h r (fun s => f (x :: s) + f (y :: s))) =
      (h+1) * half (h+1) (x :: L) f := by
  have out := outside h L (fun s => f (x :: s))
  rw [len,Nat.succ_mul,Nat.mul_assoc] at out
  simp only [half_add]
  rw [partners_add L (fun _ r => half h r (fun s => f (x :: s)))
    (fun y r => half h r (fun s => f (y :: s))),inside h L f sym,half,Nat.mul_add]
  rw [Nat.succ_mul h (half h L _)]
  omega

/-- A comparison on every pairing holds for unrestricted half-selections.
The two test functions need only be invariant under reordering. -/
theorem half_compare {h a b : Nat} {L : List α} {f g : List α → Nat}
    (len : L.length = 2*h) (sf : Symmetric f) (sg : Symmetric g)
    (test : ∀ E : List (α × α), (ends E).Perm L → a*pairSum E f ≤ b*pairSum E g) :
    a*half h L f ≤ b*half h L g := by
  induction h generalizing L f g with
  | zero =>
    have empty : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    exact test [] .rfl
  | succ h ih =>
    cases L with
    | nil => simp at len
    | cons x xs =>
      rw [List.length_cons] at len
      have sz : xs.length = 2*h+1 := by omega
      have bound := partners_cmp xs
        (fun y r => half h r (fun s => f (x :: s) + f (y :: s)))
        (fun y r => half h r (fun s => g (x :: s) + g (y :: s))) a b (by
          intro y r p
          have lr := p.length_eq
          rw [List.length_cons] at lr
          apply ih (by omega)
          · exact fun _ _ q => congr (congrArg Nat.add (sf.cons x _ _ q)) (sf.cons y _ _ q)
          · exact fun _ _ q => congr (congrArg Nat.add (sg.cons x _ _ q)) (sg.cons y _ _ q)
          intro E pe
          rw [pairSum_add E (fun s => f (x :: s)) (fun s => f (y :: s)),
            pairSum_add E (fun s => g (x :: s)) (fun s => g (y :: s))]
          exact test ((x,y) :: E) (((pe.cons y).trans p).cons x))
      rw [count_partners h x xs sz f sf,count_partners h x xs sz g sg,
        Nat.mul_left_comm a (h+1),Nat.mul_left_comm b (h+1)] at bound
      exact Nat.le_of_mul_le_mul_left bound (by omega)

private theorem one_same {β : Type} (h : Nat) (L : List α) (M : List β)
    (len : L.length = M.length) :
    half h L (fun _ => 1) = half h M (fun _ => 1) := by
  induction L generalizing M h with
  | nil =>
    cases M with
    | nil => cases h <;> rfl
    | cons => simp at len
  | cons x xs ih =>
    cases M with
    | nil => simp at len
    | cons y ys =>
      have eq := Nat.succ.inj len
      cases h with
      | zero => rfl
      | succ h => rw [half,half,ih h ys eq,ih (h+1) ys eq]

theorem half_one {h : Nat} {L : List α} (len : L.length = 2*h) :
    half h L (fun _ => 1) = central h :=
  one_same h L _ (by rw [List.length_replicate,len])

theorem pairSum_one (E : List (α × α)) :
    pairSum E (fun _ => 1) = 2^E.length := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [pairSum,ih,List.length_cons,Nat.pow_succ]
    omega

theorem ends_length (E : List (α × α)) : (ends E).length = 2*E.length := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [ends,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

private theorem partners_constant (L : List α) (F : α → List α → Nat) (m : Nat)
    (eq : ∀ y r, (y :: r).Perm L → F y r = m) :
    partners L F = L.length*m := by
  induction L generalizing F with
  | nil => simp [partners]
  | cons x xs ih =>
    rw [partners,eq x xs .rfl,ih (fun y r => F y (x :: r))
      (fun y r p => eq y (x :: r) ((List.Perm.swap x y r).trans (p.cons x))),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem central_zero : central 0 = 1 := rfl

/-- Division-free recurrence for the central binomial coefficient. -/
theorem central_succ (h : Nat) :
    (h+1)*central (h+1) = 2*(2*h+1)*central h := by
  let L := List.replicate (2*h+1) ()
  have len : L.length = 2*h+1 := List.length_replicate
  have count := count_partners h () L len (fun _ => 1) (fun _ _ _ => rfl)
  rw [half_one (L := () :: L) (h := h+1) (by rw [List.length_cons]; omega)] at count
  rw [← count,partners_constant L _ (central h + central h) ?_,len,Nat.mul_add,Nat.mul_assoc]
  · omega
  intro y r p
  have lr := p.length_eq
  rw [List.length_cons] at lr
  rw [half_add h r (fun _ => 1) (fun _ => 1),half_one (h := h) (by omega)]

theorem central_pos (h : Nat) : 0 < central h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have pos := Nat.mul_pos (by omega : 0 < 2*(2*h+1)) ih
    rw [← central_succ] at pos
    exact Nat.pos_of_mul_pos_left pos

end Spanning.Euler
