module

public import DebSokal.Reversed.Corrections

/-!
# From accepted tables to interpolation

Separate the residual and the square contribution to prove weak or strict positivity after
iteration. Affine dependence on the increment transfers the endpoint signs at zero and
eight to the full interval.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four

lemma run_good {F P : States} (hF : Short F) (hP : Tiny P) (h : Propagates F)
    (ha : simplex (accepted F P) = true) (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Good (run F l 0 0 0 0) := by
  have hr : ∀ a ∈ l.reverse, 0 < a := by simpa only [List.mem_reverse] using hl
  obtain ⟨p,q⟩ := certify hF hP ha
  rw [h l,decompose F P,iter_add]
  exact ((p.iterating l.reverse hr 0 0 0 0).add (square_sum q _ hr)).good

lemma run_strict {F P : States} (hF : Short F) (hP : Tiny P) (h : Propagates F)
    (ha : simplex (accepted F P) = true)
    (h0 : rest F P 0 0 0 0 = [((0,4,8,12),1)]) (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Strong l.length (run F l 0 0 0 0) := by
  have hr : ∀ a ∈ l.reverse, 0 < a := by simpa only [List.mem_reverse] using hl
  obtain ⟨p,q⟩ := certify hF hP ha
  have hs : Strong 0 (run (rest F P) [] 0 0 0 0) := by
    rw [run,h0]
    intro i j k m a b c d e
    rw [show i = 0 by omega,show j = 1 by omega,show k = 2 by omega,show m = 3 by omega]
    norm_num [eval,wedge,det,Three.det,frame,G,Three.o]
  have t := p.strict l.reverse hr 0 hs
  rw [List.length_reverse,zero_add] at t
  rw [h l,decompose F P,iter_add]
  intro i j k m u x y z w
  exact add_pos_of_pos_of_nonneg (t _ _ _ _ u x y z w)
    ((square_sum q _ hr).good _ _ _ _ x.le y.le z.le)

lemma interpolate {a b t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 8)
    (h : 0 ≤ a) (g : 0 ≤ a+8*b) : 0 ≤ a+t*b := by
  rcases le_total 0 b with e|e
  · positivity
  nlinarith

lemma interpolate_pos {a b t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 8)
    (h : 0 < a) (g : 0 < a+8*b) : 0 < a+t*b := by
  rcases le_total 0 b with e|e
  · positivity
  nlinarith

lemma affine_pos {n : ℕ} {B C D E F : Quad} (h : Strong n B)
    (h8 : Strong n (B+(8:ℝ) • C)) (g : Good D) (g8 : Good (D+(8:ℝ) • E)) (w : Good F)
    {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) (hu : t ≤ 8) :
    Strong n (B + t • C + (a-1) • (D + t • E) + (a-1)^2 • F) := by
  intro i j k m u x y z v
  have p := interpolate_pos ht hu (h i j k m u x y z v)
    (b:=C i j k m) (h8 i j k m u x y z v)
  have q := interpolate ht hu (g i j k m x.le y.le z.le)
    (b:=E i j k m) (g8 i j k m x.le y.le z.le)
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg p (mul_nonneg (sub_nonneg.mpr ha) q))
    (mul_nonneg (sq_nonneg _) (w _ _ _ _ x.le y.le z.le))

end DebSokal.Four
