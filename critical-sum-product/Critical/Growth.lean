module
public import Critical.Stein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory ProbabilityTheory
namespace Critical.Edge
variable {q h u z x y j B : ℝ} {n : ℕ}

structure Box (B : ℝ) where
  q : ℝ
  h : ℝ
  z : ℝ
  y : ℝ
  m : ℝ
  j : ℝ
  hq : q ∈ Set.Ioo (0:ℝ) 1
  hh : |h| ≤ 1
  hz : |z| ≤ B
  hm : |m| ≤ ratio 0 B
  hj : |j| ≤ 1

def W (y : ℝ) := max 1 |y|
theorem W_one (y) : 1 ≤ W y := le_max_left _ _
theorem W_pos (y) : 0 < W y := zero_lt_one.trans_le (W_one _)
def Growth (n : ℕ) (f : Box B → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * W x.y ^ n

namespace Growth
variable {f g : Box B → ℝ} {l : ℕ}

theorem bounded {a : ℝ} (u : ∀ x, |f x| ≤ a) : Growth 0 f :=
  ⟨|a|,abs_nonneg _,fun x => by simpa using (u x).trans (le_abs_self _)⟩
theorem const (a : ℝ) : Growth (B := B) 0 (fun _ => a) := bounded (fun _ => le_refl _)
theorem up (u : Growth n f) (e : n ≤ l) : Growth l f := by
  obtain ⟨C,c,h⟩ := u
  exact ⟨C,c,fun x => (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (W_one _) e) c)⟩

theorem add (u : Growth n f) (v : Growth l g) : Growth (max n l) (fun x => f x + g x) := by
  obtain ⟨C,c,h⟩ := u.up (le_max_left n l)
  obtain ⟨D,d,w⟩ := v.up (le_max_right n l)
  exact ⟨C+D,add_nonneg c d,fun x => by rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (h x) (w x))⟩

theorem neg (u : Growth n f) : Growth n (fun x => -f x) := by simpa [Growth] using u
theorem sub (u : Growth n f) (v : Growth l g) : Growth (max n l) (fun x => f x - g x) :=
  u.add v.neg

theorem mul (u : Growth n f) (v : Growth l g) : Growth (n+l) (fun x => f x * g x) := by
  obtain ⟨C,c,h⟩ := u
  obtain ⟨D,d,w⟩ := v
  refine ⟨C*D,mul_nonneg c d,fun x => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm C D]
  exact mul_le_mul (h x) (w x) (abs_nonneg _) ((abs_nonneg _).trans (h x))

theorem div (u : Growth n f) (a : ℝ) : Growth n (fun x => f x / a) := by
  simp only [div_eq_mul_inv]
  exact u.mul (const _)

theorem pow (u : Growth n f) (l : ℕ) : Growth (n*l) (fun x => f x ^ l) := by
  obtain ⟨C,c,h⟩ := u
  exact ⟨C^l,pow_nonneg c _,fun x => by
    rw [abs_pow,pow_mul,← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h x) _⟩

theorem bounds (B : ℝ) :
    Growth 0 (fun x : Box B => constant x.q x.z) ∧
    Growth 6 (fun x : Box B => (target x.q x.h x.z - x.j)*rem x.q x.h x.z x.y x.m) := by
  have q : Growth 0 (fun x : Box B => x.q) := bounded (a := 1) fun x => by
    rw [abs_of_pos x.hq.1]; exact x.hq.2.le
  have h := bounded (f := Box.h (B := B)) Box.hh
  have z := bounded (f := Box.z (B := B)) Box.hz
  have j := bounded (f := Box.j (B := B)) Box.hj
  have m := bounded (f := Box.m (B := B)) Box.hm
  have y : Growth 1 (fun x : Box B => x.y) :=
    ⟨1,zero_le_one,fun x => by rw [pow_one,one_mul]; exact le_max_right _ _⟩
  have p := bounded (f := fun x : Box B => φ x.z) (a := φ 0) fun x => by
    rw [abs_of_pos (phi_pos _)]; exact phi_max _
  have F := bounded (f := fun x : Box B => Φ x.z) (a := 1) fun x => by
    rw [abs_of_pos (Phi_mem _).1]; exact (Phi_mem _).2.le
  have o := const (B := B) 1
  have d := o.sub ((const 2).mul q)
  have a := o.sub q
  have v := q.mul a
  have w := y.add z
  have T := F.add ((h.mul p).mul ((const (1/2)).add ((d.div 6).mul (o.sub (z.pow 2)))))
  have f := (d.neg.mul ((((y.pow 3).div 3).add ((z.mul (y.pow 2)).div 2)).sub
    ((z.pow 3).div 6))).sub (a.mul w)
  have g := ((((d.neg.mul (y.pow 2)).div 3).sub (((d.mul z).mul y).div 2)).add (d.div 3)).sub a
  have f' := (d.neg.mul ((y.pow 2).add (z.mul y))).sub a
  have g' := ((((const (-2)).mul d).mul y).div 3).sub ((d.mul z).div 2)
  have m' := o.add (y.mul m)
  have J := (f.mul m).add g
  have J' := ((f'.mul m).add (f.mul m')).add g'
  have R := ((((v.neg.mul (w.pow 2)).mul m').sub ((v.mul w).mul m)).add
    (((d.mul w).sub ((h.mul v).mul (w.pow 2))).mul J')).add
    ((a.sub ((h.mul v).mul w)).mul J)
  exact ⟨(z.neg.div 2).add ((d.mul (z.pow 3)).div 6),(T.sub j).mul R⟩
end Growth
end Critical.Edge
