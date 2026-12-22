module

public import EH26.Det48Read

/-! Maximal nonzero projected minors provide a basis and give
a spanning certificate for any later column by cofactor expansion. -/

@[expose] public section
namespace EH26.Frame.Det48
open Lean.Grind Std
variable {F : Type} [Field F] {n : Nat}

theorem Span.scale {L : List (Col F n)} {v : Col F n} (h : Span L v) (t : F) :
    Span L (fun i => t * v i) := by
  simpa only [show ∀ a b : F, 0 - -a * b = a * b by intros; grind] using Span.mix .zero h (-t)

theorem span_wedge (L : List (Col F n)) (xs : List (Col F n)) (incl : ∀ x ∈ xs, x ∈ L)
    (g : List (Col F n) → F) :
    Span L (fun i => wedge (fun x => x i) g xs) := by
  induction xs generalizing g with
  | nil => exact .zero
  | cons x xs ih =>
    have h := Span.mix ((Span.sample (incl x (by simp))).scale (g xs))
      (ih (fun y hy => incl y (List.mem_cons_of_mem _ hy)) (fun ys => g (x::ys))) 1
    simpa only [wedge,CommSemiring.mul_comm (g xs),Semiring.one_mul] using h

theorem span_minor (rows : List (Fin n)) (L : List (Col F n)) (v : Col F n)
    (nz : det rows L ≠ 0) (h : ∀ i, det (i::rows) (v::L) = 0) : Span L v := by
  have hv := (span_wedge L L (fun _ e => e) (fun xs => det rows (v::xs))).scale
    (det rows L)⁻¹
  have e : (fun i => (det rows L)⁻¹ * wedge (fun x => x i) (fun xs => det rows (v::xs)) L)
      = v := by
    funext i
    have hi := h i
    rw [det,wedge] at hi
    have := Field.inv_mul_cancel nz
    grind
  rw [e] at hv
  exact hv

theorem tail_nonzero (f : Col F n → F) (g : List (Col F n) → F) (xs : List (Col F n))
    (h : wedge f g xs ≠ 0) : ∃ ys, g ys ≠ 0 := by
  apply Classical.byContradiction
  intro no
  exact h (wedge_right_zero _ _ (fun ys => Classical.byContradiction fun ne => no ⟨ys,ne⟩) _)

theorem distinct (rows : List (Fin n)) (xs : List (Col F n)) (nz : det rows xs ≠ 0) :
    rows.Nodup := by
  induction rows generalizing xs with
  | nil => simp
  | cons i rows ih =>
    rw [det] at nz
    obtain ⟨ys,h⟩ := tail_nonzero _ _ _ nz
    exact List.nodup_cons.mpr ⟨fun mem => nz (row_repeat rows i mem xs),ih ys h⟩

theorem size (rows : List (Fin n)) (xs : List (Col F n)) (nz : det rows xs ≠ 0) :
    rows.length ≤ n := by
  have h := distinct rows xs nz
  suffices ∀ ys : List (Fin n), (∀ i ∈ rows, i ∈ ys) → rows.length ≤ ys.length by
    simpa using this (List.finRange n) (by simp [List.finRange])
  clear nz
  induction rows with
  | nil => simp
  | cons i rows ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp h
    intro ys inc
    have mem := inc i (by simp)
    have b := ih tail (ys.erase i) (by
      intro j hj
      rw [List.mem_erase_of_ne (show j ≠ i from fun e => out (e ▸ hj))]
      exact inc _ (List.mem_cons_of_mem _ hj))
    rw [List.length_erase_of_mem mem] at b
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega


theorem move_zero (rows : List (Fin n)) (v : Col F n) (P L : List (Col F n))
    (z : det rows (P ++ L ++ [v]) = 0) : det rows (P ++ v::L) = 0 := by
  induction L generalizing P with
  | nil => simpa using z
  | cons x xs ih =>
    rw [col_swap]
    have e := ih (P ++ [x]) (by simpa using z)
    simpa only [List.append_assoc,List.singleton_append,AddCommGroup.neg_zero] using
      congrArg Neg.neg e

variable {P : Type} [LT P]

/-- A nonzero projected minor on an increasing sample of one color. -/
def Witness (V : P → Col F n) (rows : List (Fin n)) : Prop :=
  ∃ xs : List P, xs.length = rows.length ∧ xs.Pairwise (· < ·) ∧ det rows (xs.map V) ≠ 0

theorem select (V : P → Col F n) (point : ∃ x i, V x i ≠ 0) :
    ∃ rows, 0 < rows.length ∧ Witness V rows ∧
      ∀ rs, Witness V rs → rs.length ≤ rows.length := by
  have bound {rs} (h : Witness V rs) : rs.length ≤ n := by
    obtain ⟨xs,_,_,nz⟩ := h
    exact size _ _ nz
  have seed : ∃ rs, 0 < rs.length ∧ Witness V rs := by
    obtain ⟨x,i,h⟩ := point
    exact ⟨[i],by simp,[x],rfl,by simp,by
      simp only [List.map_cons,List.map_nil,det,wedge,List.isEmpty_nil,if_true]
      grind⟩
  suffices ∀ k, ∀ rows, 0 < List.length rows → Witness V rows → n ≤ rows.length + k →
      ∃ rs, 0 < rs.length ∧ Witness V rs ∧ ∀ ts, Witness V ts → ts.length ≤ rs.length by
    obtain ⟨rs,h,w⟩ := seed
    exact this n rs h w (by omega)
  intro k
  induction k with
  | zero =>
    intro rows low h le
    exact ⟨rows,low,h,fun rs hh => Nat.le_trans (bound hh) le⟩
  | succ k ih =>
    intro rows low h le
    by_cases max : ∀ rs, Witness V rs → rs.length ≤ rows.length
    · exact ⟨rows,low,h,max⟩
    apply Classical.byContradiction
    intro no
    apply max
    intro rs w
    apply Classical.byContradiction
    intro gt
    exact no (ih rs (by omega) w (by omega))

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

def SameSigns (V : P → Col F n) : Prop :=
  ∀ rows xs ys, List.length xs = List.length rows → List.length ys = rows.length →
    xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → ∀ t : F, t = 1 ∨ t = -1 →
      0 < t * det rows (xs.map V) → 0 < t * det rows (ys.map V)

structure Rank (V : P → Col F n) (rows : List (Fin n)) (sgn : F) : Prop where
  low : 0 < rows.length
  high : rows.length ≤ n
  sign : sgn = 1 ∨ sgn = -1
  positive : ∀ xs, List.length xs = rows.length → xs.Pairwise (· < ·) →
    0 < sgn * det rows (xs.map V)
  maximal : ∀ i xs, List.length xs = rows.length + 1 → xs.Pairwise (· < ·) →
    det (i::rows) (xs.map V) = 0

theorem rank (V : P → Col F n) (point : ∃ x i, V x i ≠ 0) (same : SameSigns V) :
    ∃ rows sgn, Rank V rows sgn := by
  obtain ⟨rows,low,⟨xs,len,inc,nz⟩,max⟩ := select V point
  have choice : ∃ t : F, (t = 1 ∨ t = -1) ∧ 0 < t * det rows (xs.map V) := by
    rcases LinearOrder.trichotomy (det rows (xs.map V)) 0 with lt | eq | gt
    · exact ⟨-1,.inr rfl,by grind⟩
    · contradiction
    · exact ⟨1,.inl rfl,by grind⟩
  obtain ⟨t,unit,pos⟩ := choice
  refine ⟨rows,t,low,size _ _ nz,unit,fun ys len' inc' =>
    same rows xs ys len len' inc inc' t unit pos,?_⟩
  intro i ys len' inc'
  apply Classical.byContradiction
  intro ne
  have := max (i::rows) ⟨ys,len',inc',ne⟩
  simp at this
  omega

omit [IsLinearOrder F] [OrderedRing F] in
theorem Rank.span {V : P → Col F n} {rows : List (Fin n)} {sgn : F}
    (h : Rank V rows sgn) (xs : List P) (len : xs.length = rows.length)
    (inc : xs.Pairwise (· < ·)) (x : P) (later : ∀ y ∈ xs, y < x) :
    Span (xs.map V) (V x) := by
  apply span_minor rows
  · have := h.positive xs len inc
    intro zero
    rw [zero,Semiring.mul_zero] at this
    exact Preorder.lt_irrefl _ this
  intro i
  have e := h.maximal i (xs ++ [x]) (by simp [len]) (by
    rw [List.pairwise_append]
    exact ⟨inc,by simp,by simpa using later⟩)
  rw [List.map_append,List.map_cons,List.map_nil] at e
  exact move_zero _ _ [] _ e

end EH26.Frame.Det48
