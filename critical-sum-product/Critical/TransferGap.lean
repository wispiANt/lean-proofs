module
public import Critical.SparePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert
namespace Critical.TwoRow
variable {r n k l : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n}
    {α ε η δ a b z K B : ℝ}

def factor (r : ℕ) (α : ℝ) := (r:ℝ)/(α/2)^r

theorem force_uniform {U : Family (k+l)} {q : ℝ} (hk : k ≤ r)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (d : Downward U) (ha : 0 < α) (v : α/2 ≤ q)
    (w : α/2 ≤ 1-q) (y : 0 ≤ B) (h : ∀ a, μ q (unlock a U)-μ q U ≤ B) :
    μ q U-μ q (fiber U (univ : PointSet k)) ≤ factor r α*B := by
  refine (force_cost hq d (half_pos ha) v w (fun _ => h _)).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hk)
    (by positivity) (pow_le_pow_of_le_one (by positivity) (by linarith [hq.2]) hk)) y

def cost (ε a : ℝ) := β ε*H (scale ε) (minor a)

theorem cost_transfer (s : Small α ε) (x : a ∈ Set.Icc (0:ℝ) 1) (y : b ∈ Set.Icc (0:ℝ) 1)
    (v : b ≤ a) : cost ε a ≤ 2*cost ε b + 2*(a-b) := by
  have u := minor_shift a b
  rw [abs_of_nonneg (sub_nonneg.mpr v)] at u
  have h := H_transfer (minor_mem x) (minor_mem y) u (sub_nonneg.mpr v) (scale ε)
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left h s.bp.le,
    mul_le_mul_of_nonneg_right s.clip (sub_nonneg.mpr v)]

theorem forced_gap (hp : Parameters p) (hr : 3 ≤ r) (ne : i ≠ j) (h : Avoid D)
    (u : ∀ m, Right (D m)) (d : ∀ m, Downward (D m))
    (s : Small α ε) (e : p j = 1-p i+ε) (hx : 1-p i ∈ Set.Icc α (1/2:ℝ))
    (z : failures p (One.rest i j) D ≤ √ε) (y : 0 ≤ B)
    (g : 1-μ (1-p i) (D i)-μ (1-p j) (D j) ≤ B)
    (f : ∀ a, μ (1-p i) (unlock a (D i))-μ (1-p i) (D i) ≤ B ∧
      μ (1-p j) (unlock a (D j))-μ (1-p j) (D j) ≤ B) :
    cost ε (μ (1-p i) (D i)) ≤ 20000*(1+factor r α)*B+11520*failures p (One.rest i j) D^2 := by
  obtain ⟨k,l,w,k',rfl⟩ : ∃ k l : ℕ, (k = r-1 ∨ l = 0) ∧ k ≤ r ∧ n = k+l :=
    ⟨min n (r-1),n-(r-1),by omega,by omega,by omega⟩
  have b := forced_pair hp hr ne h u d w s e hx z
  have a := s.ha
  have l₁ : α/2 ≤ 1-p j := by nlinarith [hx.2,hx.1,s.root,sq_sqrt s.pos.le,sqrt_nonneg ε]
  have m := force_uniform (l := l) (k := k) k' (hp.omit i) (d i) a (by linarith [hx.1])
    (by linarith [hx.1,hx.2]) y (fun a => (f a).1)
  have v := force_uniform (l := l) (k := k) k' (hp.omit j) (d j) a l₁ (by linarith [hx.1,s.pos])
    y (fun a => (f a).2)
  have c := cost_transfer s (mass_mem (hp.omit i) _) (mass_mem (hp.omit i) _)
    (fiber_bounds (k := k) (l := l) (hp.omit i) (d i)).1
  dsimp only at b
  unfold cost at c ⊢
  have j' : 0 ≤ factor r α := by unfold factor; positivity
  linarith only [b,c,m,v,g,y,mul_nonneg j' y]
end Critical.TwoRow
