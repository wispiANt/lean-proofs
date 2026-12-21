module

public import DebSokal.Forward.Local
public import DebSokal.OrderFour.Matrix
public import DebSokal.Monic.Eulerian
public import Mathlib.Tactic.FinCases

/-!
# From the forward sign problem to normalized minors

Each forward update differs from the next normalized row by a positive factor. Remove
these scalings, apply the local assertion to consecutive rows and extend to arbitrary row
selections with the three-row pivot identities.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three.Gen (Data row family)
open Join

lemma nextF_smul (n : ℕ) (x a : ℝ) (f : Three.Vec) :
    nextF n x (a • f) = a • nextF n x f := by
  funext i
  simp only [nextF,Three.T,Three.S,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma nextF_row (s : Data) (n : ℕ) (x : ℝ) (ha : s.a n = 1) (hp : s.p n = 1+x) :
    nextF n x (row s n) = s.p n • row s (n+1) := by
  rw [Three.Gen.evolve,ha,one_smul,Three.Gen.U,hp,add_sub_cancel_left,← add_assoc]
  rfl

lemma unscale4 {n : ℕ} {f g h w : Three.Vec} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (p : Strong n (det f (a • g) (a • b • h) (a • b • c • w))) :
    Strong n (det f g h w) := by
  rw [dmul1,dmul2,dmul2,dmul3,dmul3,dmul3] at p
  intro i j k l x y z r u
  have e := p i j k l x y z r u
  simp only [Pi.smul_apply,smul_eq_mul] at e
  exact pos_of_mul_pos_right
    (pos_of_mul_pos_right
      (pos_of_mul_pos_right
        (pos_of_mul_pos_right
          (pos_of_mul_pos_right (pos_of_mul_pos_right e ha.le) ha.le) hb.le)
        ha.le) hb.le) hc.le

lemma monic_four_row (h : LocalForward) (s : Data) (n : ℕ) {y t : ℝ}
    (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ha : ∀ i, s.a i = 1)
    (h0 : s.p n = 1+y) (h1 : s.p (n+1) = 1+(y+t)) (h2 : s.p (n+2) = 1+(y+2*t)) :
    Strong n (det (row s n) (row s (n+1)) (row s (n+2)) (row s (n+3))) := by
  obtain ⟨l,hl⟩ := Three.Gen.roots s n
  have p := h l hl.2.1.all y t hy ht
  dsimp only at p
  rw [hl.1,Three.Gen.coeff hl,nextF_row s _ _ (ha _) h0,
    nextF_smul,nextF_row s _ _ (ha _) h1,nextF_smul,nextF_smul,
    nextF_row s _ _ (ha _) h2] at p
  exact unscale4 (s.hp n) (s.hp (n+1)) (s.hp (n+2)) p

lemma monic_four_adjacent (h : LocalForward) (s : Data) {y t : ℝ}
    (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ha : ∀ i, s.a i = 1) (hp : ∀ i, s.p i = 1+y+(i:ℝ)*t) :
    Adjacent (family s) := by
  intro n c hc he
  have u := monic_four_row h s n (y:=y+(n:ℝ)*t) (by positivity) ht ha
    (by rw [hp]; ring)
    (by rw [hp,Nat.cast_succ]; ring)
    (by rw [hp,Nat.cast_add,Nat.cast_ofNat]; ring)
  have eq : (fun i j : Fin 4 => family s (n+i.val) (c j)) =
      (fun i j : Fin 4 => (![row s n,row s (n+1),row s (n+2),row s (n+3)] i) (c j)) := by
    funext i j
    rw [← Three.Gen.entry]
    fin_cases i <;> rfl
  rw [Triangles.det,eq,matrix_four]
  apply u
  · omega
  · exact_mod_cast hc (by decide : (0 : Fin 4) < 1)
  · exact_mod_cast hc (by decide : (1 : Fin 4) < 2)
  · exact_mod_cast hc (by decide : (2 : Fin 4) < 3)
  · exact_mod_cast (show c 3 ≤ n+3 from he 3)

theorem monic_four (h : LocalForward) (s : Data) {y t : ℝ}
    (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ha : ∀ i, s.a i = 1) (hp : ∀ i, s.p i = 1+y+(i:ℝ)*t)
    {m : ℕ} (hm : m ≤ 4) : Exact (family s) m := by
  rcases (show m ≤ 3 ∨ m = 4 by omega) with h3|rfl
  · exact Three.Gen.varying (Three.Gen.consecutive s) h3
  exact arbitrary (fun _ _ hi => Three.Gen.vanishing s hi)
    (Three.Gen.varying (Three.Gen.consecutive s) le_rfl)
    (monic_four_adjacent h s hy ht ha hp)

end DebSokal.Four
