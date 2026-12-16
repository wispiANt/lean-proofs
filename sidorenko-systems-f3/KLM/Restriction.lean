module

public import KLM.Round

@[expose] public section

noncomputable section
namespace KLM
open Finset
open scoped Classical

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

theorem triple_zero [Module F G] (x : G) : x+x+x = 0 := by
  simpa only [add_smul,one_smul,zero_smul] using
    congrArg (fun r : F => r • x) (triple 1)

variable [Fintype G] [Fintype H]

lemma shift (f : G → ℚ) (x : G) : avg (fun y => f (x+y)) = avg f :=
  avg_equiv (Equiv.addLeft x) f

lemma reflect (f : G → ℚ) (x : G) : avg (fun y => f (x-y)) = avg f :=
  avg_equiv (Equiv.subLeft x) f

lemma uniform (L : G → H) (add : ∀ x y, L (x+y) = L x + L y)
    (surj : Function.Surjective L) (f : H → ℚ) : avg (fun x => f (L x)) = avg f := by
  have h (y : H) : avg (fun x => f (y+L x)) = avg (fun x => f (L x)) := by
    obtain ⟨z,rfl⟩ := surj y
    simp_rw [← add]
    exact shift (fun x => f (L x)) z
  have ht := avg_comm (fun y x => f (y+L x))
  simp_rw [h,show ∀ x, avg (fun y => f (y+L x)) = avg f from
    fun x => avg_equiv (Equiv.addRight (L x)) f, avg_const] at ht
  exact ht

def triples (h : G → ℚ) := avg (fun x => avg (fun y => h x * h y * h (-x-y)))

lemma triples_nn {h : G → ℚ} (hh : ∀ x, 0 ≤ h x) : 0 ≤ triples h :=
  avg_nn fun _ => avg_nn fun _ => mul_nonneg (mul_nonneg (hh _) (hh _)) (hh _)

lemma triples_scale (c : ℚ) (h : G → ℚ) :
    triples (fun x => c * h x) = c^3 * triples h := by
  unfold triples
  rw [← avg_left]
  apply avg_congr; intro x
  rw [← avg_left]
  apply avg_congr; intro y
  ring

namespace Cap

variable {a : ℕ} [Module F G]
abbrev Maps (a : ℕ) (G : Type) := (Coord a → G) × G

def ev (x : Source a) (m : Maps a G) : G := (∑ i, x i • m.1 i) + m.2

omit [Fintype G] in
lemma ev_add (x : Source a) (m n : Maps a G) :
    ev x (m+n) = ev x m + ev x n := by
  simp [ev,smul_add,sum_add_distrib]; abel

omit [Fintype G] in
lemma ev_neg (x y : Source a) (m : Maps a G) :
    ev (-x-y) m = -ev x m - ev y m := by
  simp only [ev,Pi.sub_apply,Pi.neg_apply,sub_smul,neg_smul,sum_sub_distrib,sum_neg_distrib]
  have ht : m.2 = -m.2-m.2 := by
    apply sub_eq_zero.mp
    convert triple_zero m.2 using 1
    abel
  calc
    _ = _ + (-m.2-m.2) := congrArg (_ + ·) ht
    _ = _ := by abel

omit [Fintype G] in
lemma pair_surj (x y : Source a) (hne : x ≠ y) :
    Function.Surjective (fun m : Maps a G => (ev (G := G) x m,ev (G := G) y m)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  rintro ⟨u,v⟩
  let t := (x i-y i)⁻¹ • (u-v)
  let b : Coord a → G := fun j => if j = i then t else 0
  refine ⟨(b,u-x i • t),?_⟩
  have ht : x i • t - y i • t = u-v := by
    rw [← sub_smul]
    exact smul_inv_smul₀ (sub_ne_zero.mpr hi) _
  have hb (z : Source a) : ev z (b,u-x i • t) = z i • t + (u-x i • t) := by
    simp [ev,b,smul_ite]
  dsimp only
  rw [hb,hb]
  congr 1
  · abel
  · calc
      _ = u - (x i • t - y i • t) := by abel
      _ = v := by rw [ht]; abel

lemma avg_sum {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℚ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  simp only [avg,← sum_div]
  rw [sum_comm]

lemma restrict (p : G → ℚ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (a : ℕ) :
    (3:ℚ)^(39*a) * (avg p - 3^(39*a) * triples p) ≤ 3 * 3^(36*a) := by
  let w (m : Maps a G) (x : Source a) := p (ev x m)
  have one (x) : avg (fun m => w m x) = avg p := by
    refine uniform (ev (G := G) x) (ev_add (G := G) x) ?_ p
    intro y; exact ⟨(0,y),by simp [ev]⟩
  have two (x y) : avg (fun m => cost (w m) x y) ≤ triples p := by
    by_cases h : x = y
    · simpa [cost,h] using triples_nn (h := p) (fun i => (hp i).1)
    simp only [cost,if_neg h,w,ev_neg]
    have hu := uniform (fun m : Maps a G => (ev (G := G) x m,ev (G := G) y m))
      (fun r s => Prod.ext (ev_add x r s) (ev_add y r s)) (pair_surj (G := G) x y h)
      (fun z => p z.1 * p z.2 * p (-z.1-z.2))
    rw [avg_prod (fun z : G × G => p z.1 * p z.2 * p (-z.1-z.2))] at hu
    exact hu.le
  have score_le := avg_mono (fun m => rounding univ (w m) (fun x => hp _) (by simp))
  rw [avg_const] at score_le
  apply le_trans _ score_le
  unfold score
  rw [avg_sum]
  calc
    _ = ∑ _x : Source a, (avg p - ∑ _y : Source a, triples p) := by
      simp [mul_sub]
    _ ≤ _ := by
      apply sum_le_sum; intro x _
      rw [avg_sub,one,avg_sum]
      exact sub_le_sub_left (sum_le_sum fun y _ => two x y) _

lemma supersaturation (p : G → ℚ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (pos : 0 < avg p) :
    avg p ^ 14 ≤ 2 * 162^13 * triples p := by
  have ex : ∃ a : ℕ, 6 ≤ (27:ℚ)^a * avg p := by
    obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (6 / avg p) (by norm_num : (1:ℚ) < 27)
    exact ⟨a,((div_lt_iff₀ pos).mp ha).le⟩
  let a := Nat.find ex
  have ha : 6 ≤ (27:ℚ)^a * avg p := Nat.find_spec ex
  have ha' : (27:ℚ)^a * avg p ≤ 162 := by
    by_cases h : a = 0
    · rw [h,pow_zero,one_mul]
      have hb := avg_mono (fun x => (hp x).2)
      rw [avg_const] at hb; linarith
    have hl : (27:ℚ)^(a-1) * avg p < 6 :=
      lt_of_not_ge (Nat.find_min ex (show a-1 < a by omega))
    rw [show a = a-1+1 by omega,pow_succ]; linarith
  have factor : (3:ℚ)^(39*a) = 3^(36*a)*27^a := by
    rw [show 39*a = 36*a + 3*a by omega,pow_add,pow_mul 3 3]; norm_num
  have h := restrict p hp a
  have half : avg p ≤ 2 * 3^(39*a) * triples p := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 3^(39*a))
    have t := mul_le_mul_of_nonneg_left ha (by positivity : (0:ℚ) ≤ 3^(36*a))
    rw [factor] at *
    linarith
  have h₁ := mul_le_mul_of_nonneg_right half (pow_nonneg pos.le 13)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha' 13)
    (triples_nn (h := p) (fun i => (hp i).1))
  have id : (3:ℚ)^(39*a) = (27^a)^13 := by
    rw [show 39*a = 3*(a*13) by omega,pow_mul,pow_mul]; norm_num
  rw [id] at h₁
  rw [mul_pow] at h₂
  linarith

end Cap
end KLM
