module

public import DebSokal.Monic.Base

/-!
# Preserving the normalized three-row invariant

Assemble the signs for the scaled unit vectors, then use the corrected expansion to
advance the invariant with each positive factor. The main determinant retains strict
positivity throughout the growing support.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen

variable {f g h : Vec} {a b c d : ℝ} {n : ℕ}
lemma altI (d a : ℝ) (f g h : Vec) : Alt (I d a f g h) := by
  intro i j; simp only [I,E,Pi.smul_apply,Pi.add_apply,smul_eq_mul,show ∀ f g h, det f g h i i j = 0 from fun f g h => (alt f g h i j).1,
    show ∀ f g h, det f g h i j j = 0 from fun f g h => (alt f g h i j).2,mul_zero,add_zero,and_self]
lemma altJ (d a b : ℝ) (f g : Vec) : Alt (J d a b f g) := by
  intro i j; simp only [J,E,Pi.smul_apply,Pi.add_apply,smul_eq_mul,show ∀ f g h, det f g h i i j = 0 from fun f g h => (alt f g h i j).1,
    show ∀ f g h, det f g h i j j = 0 from fun f g h => (alt f g h i j).2,mul_zero,add_zero,and_self]
structure Bundle (d : ℝ) (n : ℕ) (f g h : Vec) : Prop where
  root : Good (E f f f)
  main : Strong n (E f g h)
  aux : Good (extra f g)
  one : ∀ a, 0 < a → Good (I d a f g h)
  two : ∀ a b, 0 < a → 0 < b → Good (J d a b f g)
  three : ∀ a b c, 0 < a → 0 < b → 0 < c → Good (K a b c f)

lemma start {p q : ℝ} (hd : 0 ≤ d) (hp : 0 < p) (hq : 0 < q) :
    Bundle d 0 o (p • o) ((p*q) • o) := by
  refine ⟨first.1,?_,?_,fun _ ha => ordered (altI _ _ _ _ _) (baseI hd hp hq ha),
    fun _ _ ha hb => ordered (altJ _ _ _ _ _) (baseJ hd hp ha hb),
    fun _ _ _ ha hb hc => ordered (altK _ _ _ _) (baseK ha hb hc)⟩
  · rw [scale2,scale3]
    constructor
    · intro i j k hij hjk
      exact mul_nonneg hp.le (mul_nonneg (mul_pos hp hq).le (first.1 _ _ _ hij hjk))
    intro i j k hi hij hjk hk
    exact mul_pos hp (mul_pos (mul_pos hp hq) (first.2 _ _ _ hi hij hjk hk))
  intro i j k _ _
  simp only [extra,det,shift_mul,Pi.smul_apply,smul_eq_mul]
  exact le_of_eq (by ring)

lemma Bundle.next (t : Bundle d n f g h) (hc : 0 < c) :
    Bundle d (n+1) (A c f) (G c f g) (H d c f g h) := by
  constructor
  · apply ordered (altE _ _ _)
    intro i j k u v
    rw [← E_step]
    exact t.root.next hc.le u v
  · rw [stepE]
    exact t.main.extend hc (t.one c hc) (by rw [← stepE];exact altE _ _ _)
  · apply ordered (altExtra _ _)
    intro i j k u v
    rw [extra_step]
    exact add_nonneg (t.aux.next hc.le u v)
      (mul_nonneg (by positivity : 0 ≤ c*(1+c)) (t.root _ _ _ u.le v.le))
  · intro a ha
    apply ordered (altI _ _ _ _ _)
    intro i j k u v
    rw [stepI]
    exact add_nonneg ((t.one a ha).next hc.le u v) (t.two a c ha hc _ _ _ u.le v.le)
  · intro a b ha hb
    apply ordered (altJ _ _ _ _ _)
    intro i j k u v
    rw [stepJ]
    exact add_nonneg ((t.two a b ha hb).next hc.le u v) (t.three a b c ha hb hc _ _ _ u.le v.le)
  · intro a b t₁ ha hb hd
    apply ordered (altK _ _ _ _)
    intro i j k u v
    rw [stepK]
    exact (t.three a b t₁ ha hb hd).next hc.le u v

end DebSokal.Three.Gen
