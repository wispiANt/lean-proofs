module

public import EvenHulls.Interior

@[expose] public section
noncomputable section
namespace EvenHulls
open Real Set

theorem vertex_period {m : ℕ} (hm : 4 ≤ m) (r : ℝ) (p : Point) (t : ℝ) (i : ℕ) :
    vertex m r p t (i + 2*m) = vertex m r p t i := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold vertex
  rw [Nat.cast_add,add_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_div_cancel₀ _ h,
    ← add_assoc]
  simp [unit]

def normal (m : ℕ) (t : ℝ) (i : ℕ) := unit (t + i * (π / m) + alpha m)
def turn (v : Point) : Point := (-v.2,v.1)

theorem side_formula {m : ℕ} (hm : 4 ≤ m) (r : ℝ) (p : Point) (t : ℝ)
    {i : ℕ} (hi : i < 2*m) :
    let a := vertex m r p t i
    let b := vertex m r p t ((i+1) % (2*m))
    a + b = p + p + (2*r*cos (alpha m)) • normal m t i ∧
    b - a = (2*r*sin (alpha m)) • turn (normal m t i) := by
  dsimp only
  have hn : vertex m r p t ((i+1) % (2*m)) = vertex m r p t (i+1) := by
    rcases lt_or_eq_of_le (show i+1 ≤ 2*m by omega) with h|h
    · rw [Nat.mod_eq_of_lt h]
    · rw [h,Nat.mod_self]
      simpa using (vertex_period hm r p t 0).symm
  rw [hn]
  let x := t + i * (π / m) + alpha m
  have ha : t + i * (π / m) = x - alpha m := by unfold x; ring
  have hb : t + ((i+1 : ℕ) : ℝ) * (π / m) = x + alpha m := by
    unfold x alpha
    push_cast
    ring
  change _ = p + p + _ • unit x ∧ _ = _ • turn (unit x)
  unfold vertex
  rw [ha,hb]
  constructor <;> ext <;> simp [turn,unit,cos_add,sin_add,cos_sub,sin_sub] <;> ring

theorem adjacent_centers {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 0 < r)
    {p q : Point} {t s : ℝ} {i j : ℕ} (hi : i < 2*m) (hj : j < 2*m)
    (hd : Disjoint (interior (cell m r p t)) (interior (cell m r q s)))
    (he : side m r p t i = side m r q s j) :
    normal m s j = -normal m t i ∧ q = p + (2*r*cos (alpha m)) • normal m t i := by
  have hpq : p ≠ q := by
    rintro rfl
    exact Set.disjoint_left.mp hd (center_interior hm hr p t) (center_interior hm hr p s)
  obtain ⟨ha,hb⟩ := side_formula hm r p t hi
  obtain ⟨hc,hd'⟩ := side_formula hm r q s hj
  obtain ⟨h₀,h₁⟩ := alpha_bounds hm
  have hs : 2*r*sin (alpha m) ≠ 0 :=
    ne_of_gt (mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])))
  have inj : Function.Injective (fun v : Point => (2*r*sin (alpha m)) • turn v) := by
    intro v w h
    have ht := mul_left_cancel₀ hs (show 2*r*sin (alpha m) * v.1 =
      2*r*sin (alpha m) * w.1 from congrArg Prod.snd h)
    have hu := mul_left_cancel₀ hs (show 2*r*sin (alpha m) * -v.2 =
      2*r*sin (alpha m) * -w.2 from congrArg Prod.fst h)
    exact Prod.ext ht (neg_injective hu)
  rcases pair_eq_pair_iff.mp he with ⟨h,k⟩|⟨h,k⟩
  · rw [h,k,hc] at ha
    rw [h,k,hd'] at hb
    rw [inj hb] at ha
    have he' := add_right_cancel ha
    exfalso
    apply hpq
    have h1 := congrArg Prod.fst he'
    have h2 := congrArg Prod.snd he'
    simp only [Prod.fst_add,Prod.snd_add] at h1 h2
    ext <;> linarith
  · rw [h,k,add_comm _ (vertex ..),hc] at ha
    rw [h,k,← neg_sub,hd'] at hb
    have hn : normal m s j = -normal m t i := by
      apply inj
      have ht : ∀ v, turn (-v) = -turn v := by intro v; ext <;> simp [turn]
      dsimp only
      rw [ht,smul_neg,← hb,neg_neg]
    rw [hn,smul_neg] at ha
    refine ⟨hn,?_⟩
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at h1 h2
    ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> linarith

end EvenHulls
