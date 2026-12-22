module

public import EH26.NoisePack
public import EH26.NoisePublic

/-! Data for one stage, realized below for both kinds of observation. -/

@[expose] public section
noncomputable section
namespace EH26.Noise
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical
variable {X : Type} {k d i t T : Nat} {F : Frame k d} {P : Posterior F}

structure Shape (S : Stage P) (T : Nat) where
  small : ∀ r x, x ∈ P.xs → S.cell r x < (T+1)^2
  inactive : ∀ r, r ≠ S.active → ∀ x, S.cell r x = 0
  bin : Nat → Point → Nat
  bound : ∀ j < 2, ∀ x ∈ P.xs, bin j x ≤ T
  ordered : ∀ j < 2, ∀ x ∈ P.xs, ∀ y ∈ P.xs,
    F.Precedes (S.active + j) x y → bin j x ≤ bin j y
  read : ∀ x y, bin 0 x = bin 0 y → bin 1 x = bin 1 y → S.cell S.active x = S.cell S.active y
  left : Nat → Point → Rat
  range : ∀ r, r < F.q → ∀ x, x ∈ P.xs → 0 ≤ left r x ∧ left r x + S.price r x ≤ 1
  packed : ∀ r x, x ∈ P.xs → ∀ y ∈ P.xs, ∀ j, Occurs (S.aux r x) j →
    Occurs (S.aux r y) j → S.cell r x < S.cell r y → left r x + S.price r x ≤ left r y
  stat : Nat → Nat → Rat
  bounded : ∀ r a, -3 ≤ stat r a ∧ stat r a ≤ 3
  moment : ∀ r, r < F.q → ∀ (f : Point → Rat), S.law.mean (fun j => (S.after j).avg (fun x => f x * stat r j)) =
    P.avg (fun x => f x * (2*left r x + S.price r x - 1))

def plain (P : Posterior F) (f : Point → X) (T : Nat) : Shape (Stage.plain P f) T where
  small _ _ _ := Nat.pow_pos (Nat.succ_pos _)
  inactive _ _ _ := rfl
  bin _ _ := 0
  bound := by intros; omega
  ordered := by intros; exact Nat.le_refl _
  read := by intros; rfl
  left _ _ := 0
  range := by intros; simp [Stage.price,Stage.plain,ask,Rat.le_refl,Rat.zero_add]
  packed := by intros; contradiction
  stat _ _ := 0
  bounded _ _ := by grind
  moment := by
    intro r _ g
    simp only [Stage.price,Stage.plain,ask]
    erw [ite_self]
    simp only [Rat.mul_zero,Rat.zero_add,
      show (1:Rat)-1 = 0 by decide +kernel,Posterior.const,Law.constant]

def dense (A : Dense P t i) (ht : t ≤ T) : Shape (Stage.observe A) T where
  small := by
    intro r x hx
    have h := (P.range hx A.grid i).1
    have g := (P.range hx A.grid (i+1)).1
    have v := Nat.mul_le_mul_left (t+1) h
    rw [Nat.mul_succ] at v
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_left (Nat.succ_le_succ ht) 2)
    simp only [Stage.observe,Chains.cellNum,Posterior.square,Nat.pow_two]
    rw [Nat.mul_add (t+1) t 1,Nat.mul_one]
    split <;> omega
  inactive _ h _ := if_neg h
  bin j := P.bin t (i+j)
  bound _ _ _ hx := Nat.le_trans (Nat.le_of_lt (P.range hx A.grid _).1) ht
  ordered _ _ _ hx _ hy := P.monotone hx hy A.grid
  read := by
    intro x y h e
    rw [Nat.add_zero] at h
    simp only [Stage.observe,Posterior.square,if_true,h,e]
  left r x := if r = i then A.intervals.start x else 0
  range := by
    intro r _ x hx
    by_cases e : r = i
    · subst e
      simpa [Stage.price,Stage.observe,Dense.channel] using!
        And.intro (A.intervals.lower x hx) (A.intervals.upper x hx)
    simp [Stage.price,Stage.observe,e,Rat.le_refl,Rat.zero_add]
  packed := by
    intro r x hx y hy j a b h
    by_cases e : r = i
    · subst r
      simp only [Stage.observe,Stage.price,Dense.channel,if_true] at a b h ⊢
      obtain ⟨m,c⟩ := in_given (A.possible hx) a
      obtain ⟨_,z⟩ := in_given (A.possible hy) b
      rcases Chains.either (A.order _ m) c z with f|f|f
      · rw [f] at h; omega
      · exact A.intervals.apart _ hx _ hy f
      have := Chains.increasing A.grid hy f
      omega
    simp [Stage.observe,e] at h
  stat r := if r = i then (dense_public A).choose else fun _ => 0
  bounded := by
    intro r a
    split
    · exact (dense_public A).choose_spec.1 _
    grind
  moment := by
    intro r _ f
    by_cases e : r = i
    · simp only [Stage.price,if_pos e,if_pos (show r = (Stage.observe A).active from e)]
      exact (dense_public A).choose_spec.2 f
    have p (x) : (Stage.observe A).price r x = 1 := if_neg e
    simp only [if_neg e,p,Rat.mul_zero,Rat.zero_add,
      show (1:Rat)-1 = 0 by decide +kernel,Posterior.const,Law.constant]

end EH26.Noise
