module

public import EH26.SweepAlign

/-! The rational flag test. Read each ordered list from its largest
symbol, discarding inactive rows. At each genuine drop test positive
proportionality and continue in the rational kernel. -/

@[expose] public section
namespace EH26.Sweep.Flags.Directions
variable {L I : Type} (d : Directions I)

def leading (x : Col L I) : List L → Option Bool
  | [] => none
  | l::ls => (d.sign (x l)).or (leading x ls)

theorem lead_nonzero (x : Col L I) (l : L) (ls : List L) (h : d.sign (x l) ≠ none) :
    d.leading x (l::ls) = d.sign (x l) := by
  rw [leading]
  cases e : d.sign (x l) <;> simp_all

theorem lead_skip (x : Col L I) (l : L) (ls : List L) (h : d.sign (x l) = none) :
    d.leading x (l::ls) = d.leading x ls := by
  simp [leading,h]

theorem all_zero (x : Col L I) (ls : List L) :
    d.leading x ls = none ↔ ∀ l ∈ ls, d.sign (x l) = none := by
  induction ls with
  | nil => simp [leading]
  | cons l ls ih =>
    by_cases h : d.sign (x l) = none
    · simp [d.lead_skip x l ls h,ih,h]
    · simp [d.lead_nonzero x l ls h,h]

def Inactive (ls : List L) (gs : List (Col L I)) := ls.all fun l => !d.active l gs

theorem inactive_iff (ls : List L) (gs : List (Col L I)) :
    d.Inactive ls gs = true ↔ ∀ x, Span gs x → d.leading x ls = none := by
  simp only [Inactive,List.all_eq_true,Bool.not_eq_true',d.all_zero]
  refine ⟨fun h x hx l hl => d.inactive l gs (h l hl) hx,fun h l hl => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro active
  obtain ⟨x,hx,nz⟩ := (d.active_iff l gs).mp active
  exact nz (h x (.gen hx) l hl)

def compareRows : Nat → List L → List L → List (Col L I) → Bool
  | 0, _, _, _ => true
  | _+1, [], rs, gs => d.Inactive rs gs
  | _+1, l::ls, [], gs => d.Inactive (l::ls) gs
  | k+1, l::ls, r::rs, gs =>
    if d.active l gs then
      if d.active r gs then
        d.align l r gs && compareRows k ls rs (kernel l d.basis.list gs)
      else compareRows k (l::ls) rs gs
    else compareRows k ls (r::rs) gs

def Agree (ls rs : List L) (gs : List (Col L I)) :=
  ∀ x, Span gs x → d.leading x ls = d.leading x rs

theorem drop_iff (l r : L) (ls rs : List L) (gs : List (Col L I))
    (hl : d.active l gs = true) (hr : d.active r gs = true) :
    d.Agree (l::ls) (r::rs) gs ↔
      d.align l r gs = true ∧ d.Agree ls rs (kernel l d.basis.list gs) := by
  constructor
  · intro h
    have ok : d.align l r gs = true := by
      apply d.align_complete _ _ _ hl hr
      intro x hx nz nz'
      rw [← d.lead_nonzero x l ls nz,← d.lead_nonzero x r rs nz']
      exact h x hx
    refine ⟨ok,fun x hx => ?_⟩
    obtain ⟨span,z⟩ := (d.kernel_exact l gs x).mp hx
    have z' := (d.align_sound l r gs ok x span).symm.trans z
    rw [← d.lead_skip x l ls z,← d.lead_skip x r rs z']
    exact h x span
  · rintro ⟨ok,h⟩ x hx
    have eq := d.align_sound l r gs ok x hx
    by_cases z : d.sign (x l) = none
    · rw [d.lead_skip x l ls z,d.lead_skip x r rs (eq.symm.trans z)]
      exact h x ((d.kernel_exact _ _ _).mpr ⟨hx,z⟩)
    · rw [d.lead_nonzero x l ls z,d.lead_nonzero x r rs (by rwa [← eq])]
      exact eq

theorem compare_iff (k : Nat) (ls rs : List L) (gs : List (Col L I))
    (enough : ls.length + rs.length ≤ k) :
    d.compareRows k ls rs gs = true ↔ d.Agree ls rs gs := by
  induction k generalizing ls rs gs with
  | zero =>
    have e : ls = [] := List.length_eq_zero_iff.mp (by omega)
    have f : rs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [compareRows,Agree,e,f]
  | succ k ih =>
    cases ls with
    | nil =>
      rw [compareRows,d.inactive_iff]
      exact forall_congr' fun _ => forall_congr' fun _ => eq_comm
    | cons l ls =>
      cases rs with
      | nil => exact d.inactive_iff _ _
      | cons r rs =>
        simp only [List.length_cons] at enough
        rw [compareRows]
        cases hl : d.active l gs with
        | false =>
          rw [if_neg (by decide),ih _ _ _ (by simp; omega)]
          exact forall_congr' fun x => forall_congr' fun hx => by
            rw [d.lead_skip x l ls (d.inactive _ _ hl hx)]
        | true =>
          rw [if_pos rfl]
          cases hr : d.active r gs with
          | false =>
            rw [if_neg (by decide),ih _ _ _ (by simp; omega)]
            exact forall_congr' fun x => forall_congr' fun hx => by
              rw [d.lead_skip x r rs (d.inactive _ _ hr hx)]
          | true =>
            rw [if_pos rfl,Bool.and_eq_true,ih _ _ _ (by omega)]
            exact (d.drop_iff l r ls rs gs hl hr).symm

def check (ls rs : List L) (gs : List (Col L I)) :=
  d.compareRows (ls.length + rs.length) ls rs gs

theorem check_iff (ls rs : List L) (gs : List (Col L I)) :
    d.check ls rs gs = true ↔ ∀ x, Span gs x → d.leading x ls = d.leading x rs :=
  d.compare_iff _ _ _ _ (Nat.le_refl _)

end EH26.Sweep.Flags.Directions
