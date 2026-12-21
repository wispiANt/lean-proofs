module

public import DebSokal.OrderThree.Strictness
public import DebSokal.OrderThree.BaseI
public import DebSokal.OrderThree.BaseJ
public import DebSokal.OrderThree.BaseK

/-!
# The three-row induction invariant

Combine strict positivity of the main determinant with weak signs for the auxiliary
determinants and all three corrections. The unit vector starts the induction, and the
expansion identities preserve the full collection of signs.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three

variable {f g h : Vec} {a b c : ℝ} {n : ℕ}
lemma altI (a : ℝ) (f g h : Vec) : Alt (I a f g h) := by
  intro i j; simp only [I,E,Pi.smul_apply,Pi.add_apply,smul_eq_mul,show ∀ f g h, det f g h i i j = 0 from fun f g h => (alt f g h i j).1,
    show ∀ f g h, det f g h i j j = 0 from fun f g h => (alt f g h i j).2,mul_zero,add_zero,and_self]
lemma altJ (a b : ℝ) (f g : Vec) : Alt (J a b f g) := by
  intro i j; simp only [J,E,Pi.smul_apply,Pi.add_apply,smul_eq_mul,show ∀ f g h, det f g h i i j = 0 from fun f g h => (alt f g h i j).1,
    show ∀ f g h, det f g h i j j = 0 from fun f g h => (alt f g h i j).2,mul_zero,add_zero,and_self]
lemma altK (a b c : ℝ) (f : Vec) : Alt (K a b c f) := by
  intro i j; simp only [K,E,Pi.smul_apply,Pi.add_apply,smul_eq_mul,show ∀ f g h, det f g h i i j = 0 from fun f g h => (alt f g h i j).1,
    show ∀ f g h, det f g h i j j = 0 from fun f g h => (alt f g h i j).2,mul_zero,add_zero,and_self]

structure Bundle (n : ℕ) (f g h : Vec) : Prop where
  root : Good (E f f f)
  main : Strong n (E f g h)
  aux : Good (extra f g)
  one : ∀ a, 0 < a → Good (I a f g h)
  two : ∀ a b, 0 < a → 0 < b → Good (J a b f g)
  three : ∀ a b c, 0 < a → 0 < b → 0 < c → Good (K a b c f)

lemma start : Bundle 0 o o o := by
  refine ⟨first.1,first,?_,fun _ ha => ordered (altI _ _ _ _) (baseI ha),
    fun _ _ ha hb => ordered (altJ _ _ _ _) (baseJ ha hb),
    fun _ _ _ ha hb hc => ordered (altK _ _ _ _) (baseK ha hb hc)⟩
  intro i j k _ _
  unfold extra det
  exact le_of_eq (by ring)

lemma Bundle.next (t : Bundle n f g h) (hc : 0 < c) :
    Bundle (n+1) (A c f) (G c f g) (H c f g h) := by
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
    apply ordered (altI _ _ _ _)
    intro i j k u v
    rw [stepI]
    exact add_nonneg ((t.one a ha).next hc.le u v) (t.two a c ha hc _ _ _ u.le v.le)
  · intro a b ha hb
    apply ordered (altJ _ _ _ _)
    intro i j k u v
    rw [stepJ]
    exact add_nonneg ((t.two a b ha hb).next hc.le u v) (t.three a b c ha hb hc _ _ _ u.le v.le)
  · intro a b d ha hb hd
    apply ordered (altK _ _ _ _)
    intro i j k u v
    rw [stepK]
    exact (t.three a b d ha hb hd).next hc.le u v

end DebSokal.Three
