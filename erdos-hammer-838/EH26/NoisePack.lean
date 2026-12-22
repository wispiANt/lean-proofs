module

public import EH26.NoiseUnion

/-! The conditional rank equals the centered interval midpoint even with
repeated labels. Calibration and disjointness force tight packing. -/

@[expose] public section
namespace EH26.Noise
open Erdos838.Core EH25.Geo Registers Param
variable {X : Type} (xs : List X) (b : X → Nat)

theorem post_add (x : X) (f g : X → Rat) :
    posterior xs b x (fun y => f y + g y) = posterior xs b x f + posterior xs b x g := by
  simp only [posterior,Rat.div_def,← total_right,← total_add]
  exact total_eq _ _ _ (fun _ _ => by split <;> grind)

theorem cell_prob (c : X → Nat) (x : X) :
    posterior xs b x (fun y => if c y = c x then 1 else 0) = prob xs b c x (c x) := by
  unfold posterior prob
  congr 1
  apply total_eq
  intro y _
  simp only [pair,Prod.mk.injEq]
  split <;> split <;> grind

theorem below (c : X → Nat) (l w : X → Rat) {x} (hx : x ∈ xs)
    (lo : ∀ y ∈ xs, b y = b x → 0 ≤ l y)
    (pack : ∀ y ∈ xs, b y = b x → ∀ z ∈ xs, b z = b x → c y < c z → l y + w y ≤ l z)
    (width : ∀ y ∈ xs, b y = b x →
      posterior xs b x (fun z => if c z = c y then 1 else 0) = w y) :
    posterior xs b x (fun y => if c y < c x then 1 else 0) ≤ l x := by
  suffices h : ∀ n z, 0 ≤ z → (∀ y ∈ xs, b y = b x → c y < n → l y + w y ≤ z) →
      posterior xs b x (fun y => if c y < n then 1 else 0) ≤ z from
    h _ _ (lo x hx rfl) (fun y hy e => pack y hy e x hx rfl)
  intro n
  induction n with
  | zero =>
    intro z hz _
    simpa only [Nat.not_lt_zero,if_false,post_const xs b hx] using hz
  | succ n ih =>
    intro z hz u
    by_cases a : ∃ y ∈ xs, b y = b x ∧ c y = n
    · obtain ⟨y,hy,e,rfl⟩ := a
      have p := ih _ (lo y hy e) (fun t ht f => pack t ht f y hy e)
      have q := u y hy e (Nat.lt_succ_self _)
      have m (t : X) : (if c t < c y + 1 then (1:Rat) else 0) =
          (if c t < c y then 1 else 0) + (if c t = c y then 1 else 0) := by
        repeat' split <;> grind
      simp only [m,post_add,width y hy e]
      grind
    have r : posterior xs b x (fun y => if c y < n+1 then 1 else 0) =
        posterior xs b x (fun y => if c y < n then 1 else 0) := by
      apply post_eq
      intro y hy e
      have ne : c y ≠ n := fun t => a ⟨_,hy,e,t⟩
      split <;> split <;> grind
    rw [r]
    exact ih _ hz fun y hy e a => u y hy e (Nat.lt_succ_of_lt a)

theorem packed (e : Event X) (l w : X → Rat) {m : Nat} (small : ∀ y ∈ xs, e.cell y < m)
    {x} (hx : x ∈ xs)
    (bounds : ∀ y ∈ xs, e.base y = e.base x → 0 ≤ l y ∧ l y + w y ≤ 1)
    (pack : ∀ y ∈ xs, e.base y = e.base x → ∀ z ∈ xs, e.base z = e.base x →
      e.cell y < e.cell z → l y + w y ≤ l z)
    (width : ∀ y ∈ xs, e.base y = e.base x → before xs e y = w y) :
    rank xs e x = 2*l x + w x - 1 := by
  let p := posterior xs e.base x
  let a := fun y => if e.cell y < e.cell x then (1:Rat) else 0
  let d := fun y => if e.cell x < e.cell y then (1:Rat) else 0
  have cal (y) (hy : y ∈ xs) (u : e.base y = e.base x) :
      p (fun z => if e.cell z = e.cell y then 1 else 0) = w y := by
    rw [← width y hy u,before,← cell_prob]
    simp only [p,posterior,u]
  have A : p a ≤ l x := below xs e.base e.cell l w hx
    (fun y hy u => (bounds y hy u).1) pack cal
  let c := fun y => m - e.cell y
  have B : p d ≤ 1-l x-w x := by
    have r : p d = p (fun y => if c y < c x then 1 else 0) := by
      apply post_eq
      intro y hy _
      have := small x hx
      have := small y hy
      unfold d c
      split <;> split <;> grind
    rw [r]
    apply below xs e.base c (fun y => 1-l y-w y) w hx
    · intro y hy u; have := (bounds y hy u).2; grind
    · intro y hy u z hz v f
      have := pack z hz v y hy u (by unfold c at f; omega)
      grind
    · intro y hy u
      rw [← cal y hy u]
      apply post_eq
      intro z hz _
      have := small y hy
      have := small z hz
      unfold c
      split <;> split <;> grind
  have C : p a + p d + w x = 1 := by
    rw [← cal x hx rfl]
    unfold p
    rw [← post_add,← post_add]
    conv => rhs; rw [← post_const xs e.base hx 1]
    apply post_eq
    intro y _ _
    unfold a d
    repeat' split <;> grind
  have R : rank xs e x = p a - p d := by
    unfold rank p
    rw [← post_sub]
    apply post_eq
    intro y _ _
    unfold cmp a d
    repeat' split <;> grind
  grind

end EH26.Noise
