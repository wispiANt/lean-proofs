module

public import Spanning.EulerTripleCode

@[expose] public section
namespace Spanning.Euler
open Classical
variable {α β : Type}

namespace Triple

/-- Record the group of the single real endpoint of each mixed pair. -/
noncomputable def mixed (real : α → Prop) (label : α → β) : List (α × α) → List β
  | [] => []
  | (x,y) :: E =>
    if real x then
      if real y then mixed real label E else label x :: mixed real label E
    else if real y then label y :: mixed real label E else mixed real label E

theorem size (real : α → Prop) (label : α → β) (E : List (α × α)) :
    (mixed real label E).length + 2*blank real E +
      ((ends E).filter fun a => decide (real a)).length = 2*E.length := by
  induction E with
  | nil => simp [mixed,blank,ends]
  | cons a E ih =>
    obtain ⟨x,y⟩ := a
    by_cases hx : real x <;> by_cases hy : real y <;>
      simp [mixed,blank,ends,hx,hy] at ih ⊢ <;> omega

noncomputable def groupSize (real : α → Prop) (label : α → β) (E : List (α × α)) (b : β) :=
  ((ends E).filter fun a => decide (real a ∧ label a = b)).length

private theorem all_mixed (real : α → Prop) (label : α → β) (E : List (α × α)) (b : β)
    (none : ∀ x y, (x,y) ∈ E → real x → real y → label x ≠ b ∧ label y ≠ b) :
    copies b (mixed real label E) = groupSize real label E b := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    obtain ⟨x,y⟩ := a
    have := ih (fun i j ij => none i j (List.mem_cons_of_mem _ ij))
    have pair := none x y (List.mem_cons_self ..)
    by_cases hx : real x <;> by_cases hy : real y
    · obtain ⟨a,b'⟩ := pair hx hy
      simp [mixed,groupSize,ends,hx,hy,a,b'] at this ⊢
      exact this
    · by_cases a : label x = b <;>
        simp [copies,mixed,groupSize,ends,hx,hy,a] at this ⊢ <;> omega
    · by_cases a : label y = b <;>
        simp [copies,mixed,groupSize,ends,hx,hy,a] at this ⊢ <;> omega
    simp [mixed,groupSize,ends,hx,hy] at this ⊢
    exact this

/-- A failing selection is constant on each real group. Permanent
groups are always selected. Every other selected group has at least
two tokens and belongs to a list of at most w groups. -/
structure Failure (real : α → Prop) (label : α → β) (permanent : β → Prop)
    (E : List (α × α)) (w : Nat) (s : List α) : Prop where
  uniform : ∀ x ∈ ends E, real x → ∀ y ∈ ends E, real y → label x = label y → x ∈ s → y ∈ s
  required : ∀ x ∈ ends E, real x → permanent (label x) → x ∈ s
  large : ∀ x ∈ ends E, real x → x ∈ s → ¬ permanent (label x) →
    2 ≤ groupSize real label E (label x)
  few : ∃ W : List β, W.length ≤ w ∧
    ∀ x ∈ ends E, real x → x ∈ s → ¬ permanent (label x) → label x ∈ W

private theorem twice (b : β) (W : List β) (hb : b ∈ W) (M : List β) :
    2 ≤ copies b (W ++ W ++ M) := by
  have pos : 0 < copies b W :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hb,decide_eq_true rfl⟩)
  unfold copies at *
  simp only [List.filter_append,List.length_append]
  omega

private theorem complement {E : List (α × α)} {s t : List α}
    (ps : Selects E s) (pt : Selects E t) (x y : α) (e : (x,y) ∈ E) :
    (x ∈ s ↔ x ∈ t) ↔ (y ∈ s ↔ y ∈ t) := by
  rw [ps.2 x y e,pt.2 x y e]
  exact ⟨fun h => ⟨fun ys => Classical.byContradiction (fun nt => h.mpr nt ys),
    fun yt => Classical.byContradiction (fun ns => h.mp ns yt)⟩,not_congr⟩

end Triple

open Triple

/-- Count failing choices without any independence assumption between
groups. On real-real pairs one endpoint was selected by the reference
failure, so knowing its group determines both choices. A group still
undetermined must account for at least two mixed pairs. -/
theorem triple_bound (real : α → Prop) (label : α → β) (permanent : β → Prop)
    (E : List (α × α)) (nd : (ends E).Nodup) (w : Nat) (f : List α → Nat)
    (unit : ∀ s, Selects E s → f s ≤ 1)
    (fail : ∀ s, Selects E s → 0 < f s → Failure real label permanent E w s) :
    (pairSum E f)^2 * 2^((ends E).filter fun a => decide (real a)).length ≤
      4^(w + E.length) := by
  by_cases pos : 0 < pairSum E f
  case neg =>
    rw [show pairSum E f = 0 by omega]
    simp
  obtain ⟨r,pr,fr⟩ := positive nd f pos
  obtain ⟨W,hw,record⟩ := (fail r pr fr).few
  let M := mixed real label E
  let L := W ++ W ++ M
  let status (b : β) (s : List α) := ∃ x ∈ ends E, real x ∧ label x = b ∧ x ∈ s
  have len : L.length ≤ 2*(L.length / 2)+1 := by omega
  have bound := discriminate real nd status L _ len f unit (by
    intro s t ps pt fs ft same
    have hs := fail s ps fs
    have ht := fail t pt ft
    have query (x) (xe : x ∈ ends E) (rx : real x) (count : 2 ≤ copies (label x) L) :
        x ∈ s ↔ x ∈ t := by
      have eq := same (label x) count
      constructor
      · intro xs
        obtain ⟨y,ye,ry,e,yt⟩ := eq.mp ⟨x,xe,rx,rfl,xs⟩
        exact ht.uniform y ye ry x xe rx e yt
      intro xt
      obtain ⟨y,ye,ry,e,ys⟩ := eq.mpr ⟨x,xe,rx,rfl,xt⟩
      exact hs.uniform y ye ry x xe rx e ys
    have reference (x) (xe : x ∈ ends E) (rx : real x) (xr : x ∈ r) : x ∈ s ↔ x ∈ t := by
      by_cases perm : permanent (label x)
      · exact iff_of_true (hs.required x xe rx perm) (ht.required x xe rx perm)
      exact query x xe rx (twice _ _ (record x xe rx xr perm) M)
    have paired (i j) (e : (i,j) ∈ E) (ri : real i) (rj : real j) :
        (i ∈ s ↔ i ∈ t) ∧ (j ∈ s ↔ j ∈ t) := by
      obtain ⟨ie,je⟩ := mem_ends i j e
      have iff' := complement ps pt i j e
      by_cases jr : j ∈ r
      · have eq := reference j je rj jr
        exact ⟨iff'.mpr eq,eq⟩
      have eq := reference i ie ri ((pr.2 i j e).mpr jr)
      exact ⟨eq,iff'.mp eq⟩
    intro x xe rx
    by_cases perm : permanent (label x)
    · exact iff_of_true (hs.required x xe rx perm) (ht.required x xe rx perm)
    by_cases agree : x ∈ s ↔ x ∈ t
    · exact agree
    have diff (y) (ye : y ∈ ends E) (ry : real y) (known : y ∈ s ↔ y ∈ t) : label y ≠ label x := by
      intro eq
      exact agree ⟨fun xs => ht.uniform y ye ry x xe rx eq
          (known.mp (hs.uniform x xe rx y ye ry eq.symm xs)),
        fun xt => hs.uniform y ye ry x xe rx eq
          (known.mpr (ht.uniform x xe rx y ye ry eq.symm xt))⟩
    have count : copies (label x) M = groupSize real label E (label x) := by
      apply all_mixed
      intro i j e ri rj
      obtain ⟨ie,je⟩ := mem_ends i j e
      obtain ⟨a,b⟩ := paired i j e ri rj
      exact ⟨diff i ie ri a,diff j je rj b⟩
    have enough : 2 ≤ copies (label x) M := by
      rw [count]
      by_cases xs : x ∈ s
      · exact hs.large x xe rx xs perm
      have xt : x ∈ t := Classical.byContradiction fun nt => agree (iff_of_false xs nt)
      exact ht.large x xe rx xt perm
    apply query x xe rx
    unfold L copies at *
    rw [List.filter_append,List.length_append]
    omega)
  have card : M.length + 2*blank real E +
      ((ends E).filter fun a => decide (real a)).length = 2*E.length := size real label E
  have code : L.length = 2*W.length + M.length := by simp [L,Nat.two_mul,Nat.add_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 2))
  rw [← Nat.pow_mul,← Nat.pow_add,show 4 = 2^2 by decide,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Spanning.Euler
