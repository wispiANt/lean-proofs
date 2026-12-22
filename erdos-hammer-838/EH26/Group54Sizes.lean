module

public import EH26.FrameDominance
public import EH26.FrameRows

/-! A finite column realizes at most its length in nonzero sizes.
Eliminating one coordinate can lose at most one size. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Group54
open Lean.Grind Std Linear
variable {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] {x y : G}

theorem mag_neg (x : G) : magnitude (-x) = magnitude x := by
  unfold magnitude
  split <;> split <;> grind

theorem mag_nat (n : Nat) (x : G) : magnitude (n • x) = n • magnitude x := by
  have nn (a : G) (h : 0 ≤ a) : magnitude (n • a) = n • a := by
    have e : 0 ≤ n • a := OrderedAdd.nsmul_nonneg h
    exact if_neg (by grind)
  by_cases h : x < 0
  · rw [show magnitude x = -x from if_pos h,← nn (-x) (by grind),
      ← IntModule.zsmul_natCast_eq_nsmul,← IntModule.zsmul_natCast_eq_nsmul,
      IntModule.zsmul_neg,mag_neg]
  · rw [nn x (by grind),show magnitude x = x from if_neg h]

theorem mag_scale (m : Int) (x : G) :
    magnitude (m • x) = m.natAbs • magnitude x := by
  cases m with
  | ofNat n =>
    change magnitude ((n : Int) • x) = n • magnitude x
    rw [IntModule.zsmul_natCast_eq_nsmul,mag_nat]
  | negSucc n =>
    change magnitude (-((n+1 : Nat) : Int) • x) = (n+1) • magnitude x
    rw [IntModule.neg_zsmul,mag_neg,IntModule.zsmul_natCast_eq_nsmul,mag_nat]

theorem scale_bound (m : Int) (x : G) : Bounded (magnitude (m • x)) (magnitude x) :=
  ⟨m.natAbs,by rw [mag_scale]; exact le_refl _⟩

theorem scale_size {m : Int} (ne : m ≠ 0) (x : G) :
    Comparable (magnitude (m • x)) (magnitude x) := by
  refine ⟨scale_bound m x,bounded_of_le ?_⟩
  rw [mag_scale]
  have h : 0 ≤ magnitude x := by unfold magnitude; split <;> grind
  have e := OrderedAdd.nsmul_le_nsmul_of_le_of_le_of_nonneg
    (show 1 ≤ m.natAbs by omega) (le_refl _) h
  rwa [NatModule.one_nsmul] at e

theorem add_small (h : Tiny (magnitude x) (magnitude y)) :
    Comparable (magnitude (y + x)) (magnitude y) := by
  apply Classical.byContradiction
  intro ne
  rcases dichotomy ne with sm | lg
  · have t : Tiny (magnitude (-x)) (magnitude y) := by rwa [mag_neg]
    have u := tiny_sum sm t
    rw [show y + x + -x = y by grind] at u
    exact u.asymm u
  · have u := tiny_sum lg (h.trans lg)
    exact u.asymm u

def RealizesSize (w : List G) (x : G) := ∃ p, Comparable (magnitude (dot p w)) x

variable {w : List G} {a : G}

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem split_size (h : RealizesSize (a :: w) x) :
    ∃ (m : Int) (p : Row), Comparable (magnitude (m • a + dot p w)) x := by
  obtain ⟨p,h⟩ := h
  cases p with
  | nil => exact ⟨0,[],by rw [IntModule.zero_zsmul,AddCommMonoid.zero_add]; exact h⟩
  | cons m p => exact ⟨m,p,h⟩

/-- A strictly smaller size either survives in the tail itself or can
serve as a pivot to preserve the larger size. -/
theorem eliminate (hx : RealizesSize (a :: w) x) (hy : RealizesSize (a :: w) y)
    (lt : Tiny x y) : RealizesSize w x ∨ RealizesSize w y := by
  obtain ⟨m,p,h⟩ := split_size hx
  obtain ⟨n,q,k⟩ := split_size hy
  by_cases z : m = 0
  · rw [z,IntModule.zero_zsmul,AddCommMonoid.zero_add] at h
    exact Or.inl ⟨p,h⟩
  right
  let u := m • a + dot p w
  let v := n • a + dot q w
  have t : Tiny (magnitude ((-n) • u)) (magnitude (m • v)) :=
    (lt.left ((scale_bound (-n) u).trans h.1)).right (k.2.trans (scale_size z v).2)
  have same := (add_small t).trans ((scale_size z v).trans k)
  refine ⟨sum (times m q) (times (-n) p),?_⟩
  rw [dot_sum,dot_times,dot_times]
  have eq : m • v + (-n) • u = m • dot q w + (-n) • dot p w := by
    unfold u v
    rw [IntModule.zsmul_add,IntModule.zsmul_add,IntModule.neg_zsmul,
        ← IntModule.mul_zsmul,← IntModule.mul_zsmul,Int.mul_comm m n]
    grind
  rwa [eq] at same

theorem one_lost (hx : RealizesSize (a :: w) x) (hy : RealizesSize (a :: w) y)
    (ne : ¬Comparable x y) : RealizesSize w x ∨ RealizesSize w y := by
  rcases dichotomy ne with lt | gt
  · exact eliminate hx hy lt
  exact (eliminate hy hx gt).symm

theorem size_bound (w xs : List G) (positive : ∀ x ∈ xs, 0 < x)
    (distinct : xs.Pairwise (fun x y => ¬Comparable x y))
    (realized : ∀ x ∈ xs, RealizesSize w x) : xs.length ≤ w.length := by
  induction w generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons x xs =>
      obtain ⟨p,h⟩ := realized x (by simp)
      rw [empty] at h
      exact False.elim ((zero_tiny (positive x (by simp))).not_tied h)
  | cons a w ih =>
    by_cases all : ∀ x ∈ xs, RealizesSize w x
    · exact Nat.le_succ_of_le (ih xs positive distinct all)
    simp only [Classical.not_forall] at all
    obtain ⟨x,mem,lost⟩ := all
    obtain ⟨s,t,rfl⟩ := List.append_of_mem mem
    have sub : (s ++ t).Sublist (s ++ x :: t) :=
      ((List.Sublist.refl t).cons x).append_left s
    have hx := realized x mem
    have remain : ∀ y ∈ s ++ t, RealizesSize w y := by
      intro y hy
      have ry := realized y (sub.subset hy)
      rcases List.mem_append.mp hy with hs | ht
      · have ne := (List.pairwise_append.mp distinct).2.2 y hs x (by simp)
        exact (one_lost ry hx ne).resolve_right lost
      · have ne := (List.pairwise_cons.mp (List.pairwise_append.mp distinct).2.1).1 y ht
        exact (one_lost hx ry ne).resolve_left lost
    have len := ih (s ++ t) (fun y hy => positive y (sub.subset hy))
      (distinct.sublist sub) remain
    simp only [List.length_append,List.length_cons] at *
    omega

structure Sizes (f : Row → G) (rows : List Row) : Prop where
  pos : ∀ p ∈ rows, 0 < f p
  different : rows.Pairwise (fun p q => ¬Comparable (f p) (f q))
  covers : ∀ p, 0 < f p → ∃ q ∈ rows, Comparable (f p) (f q)

theorem representatives (w : List G) (f : Row → G)
    (realized : ∀ p, RealizesSize w (f p)) :
    ∃ rows, rows.length ≤ w.length ∧ Sizes f rows := by
  suffices ∀ n (ps : List Row), w.length ≤ n + ps.length →
      (∀ p ∈ ps, 0 < f p) → ps.Pairwise (fun p q => ¬Comparable (f p) (f q)) →
      ∃ rows, rows.length ≤ w.length ∧ Sizes f rows from
    this w.length [] (by simp) (by simp) (by simp)
  intro n
  induction n with
  | _ =>
    intro ps len pos diff
    have bound (rs : List Row) (ok : ∀ p ∈ rs, 0 < f p)
        (sep : rs.Pairwise (fun p q => ¬Comparable (f p) (f q))) :
        rs.length ≤ w.length := by
      have e := size_bound w (rs.map f)
        (by intro x hx; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx; exact ok p hp)
        (List.pairwise_map.mpr sep)
        (by intro x hx; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx; exact realized p)
      simpa using e
    by_cases all : ∀ p, 0 < f p → ∃ q ∈ ps, Comparable (f p) (f q)
    · exact ⟨ps,bound ps pos diff,pos,diff,all⟩
    simp only [Classical.not_forall] at all
    obtain ⟨p,hp,m⟩ := all
    have ok : ∀ q ∈ p :: ps, 0 < f q := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact pos q hq
    have sep : (p :: ps).Pairwise (fun p q => ¬Comparable (f p) (f q)) :=
      List.pairwise_cons.mpr ⟨fun q hq t => m ⟨q,hq,t⟩,diff⟩
    have e := bound (p :: ps) ok sep
    rw [List.length_cons] at e
    first | omega | (rename_i n ih; exact ih (p :: ps) (by rw [List.length_cons]; omega) ok sep)

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Sizes.gap {f : Row → G} {ps : List Row} (s : Sizes f ps)
    (i j : Fin ps.length) (ne : i ≠ j) :
    ¬Comparable (f (ps.get i)) (f (ps.get j)) := by
  have d := List.pairwise_iff_getElem.mp s.different
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact d _ _ i.isLt j.isLt lt
  · exact False.elim (ne (Fin.ext eq))
  · exact fun e => d _ _ j.isLt i.isLt gt e.symm

end EH26.Frame.Group54
