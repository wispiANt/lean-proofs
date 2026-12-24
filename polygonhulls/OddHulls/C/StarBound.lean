module

public import OddHulls.C.Waves

/-! The star bound for any norm with hub prices. `star_bound` prices the two groups next to `f` by
a function `V`. `star_exact` keeps the two groups and at most one more hub line exactly. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset
open Chains (ang)
open EvenHulls (det dot)
variable {k : ℕ} [NeZero k] {κ : ℝ} {N : Point → ℝ} {ν b₀ : ℝ} {G : AddSubgroup ℝ} {q extra : ℝ} {f : Point}
  {one : Prop} {X : ℝ}

/-- `y = q + kτ b₀`, the factor of the mean of a price. -/
def lift (k : ℕ) (b₀ q : ℝ) : ℝ := q + k * tan (ang k / 2) * b₀
/-- The star without its two groups. -/
def base (k : ℕ) (ν b₀ q : ℝ) : ℝ := ν * q + alpha k * q ^ 2 + q * b₀ + k * tan (ang k / 2) * b₀ ^ 2 / 2

/-- `v` bounds what a group of mass `a` adds, by some tent. -/
def Pays (k : ℕ) (κ : ℝ) (N : Point → ℝ) (f : Point) (y a v : ℝ) : Prop :=
  ∃ (l : ℕ) (x : ℝ), 1 ≤ l ∧ 0 ≤ x ∧ x ≤ a * l * sin (ang k) ∧
    ∀ i : ℤ, corr N a (ray k κ i) f + (cost k y x l - x * a) ≤ v

/-- The data of `Star`, unpacked. -/
structure Data (k : ℕ) (κ : ℝ) (N : Point → ℝ) (G : AddSubgroup ℝ) (q extra : ℝ) (f : Point) (one : Prop) (X : ℝ)
    (W z : Fin k → ℝ) (i j : Fin k) (a b : ℝ) : Prop where
  mem : (∀ l, W l ∈ G) ∧ a ∈ G ∧ b ∈ G
  abs : ∀ l, |z l| ≤ W l
  sum : ∑ l, W l = q
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  one : one → b = 0
  ha : a ≤ W i
  hb : b ≤ W j
  hij : i = j → a + b ≤ W i
  le : X ≤ extra + (∑ l, ∑ l', W l * W l' * |sin (((l.val : ℝ) - l'.val) * ang k)|) / 2 +
      N (∑ l, z l • ray k κ l.val) + ∑ l, W l * N (ray k κ l.val) +
      corr N a (ray k κ i.val) f + corr N b (ray k κ j.val) f

theorem data_of_star (h : Star k κ N G q extra f one X) : ∃ W z i j a b, Data k κ N G q extra f one X W z i j a b := by
  obtain ⟨W, z, i, j, a, b, h1, h2, h3, hz, hq, ha0, hb0, h4, ha, hb, hij, hX⟩ := h
  exact ⟨W, z, i, j, a, b, ⟨h1, h2, h3⟩, hz, hq, ha0, hb0, h4, ha, hb, hij, hX⟩

variable {W z : Fin k → ℝ} {i j : Fin k} {a b : ℝ}

theorem Data.nonneg (hS : Data k κ N G q extra f one X W z i j a b) (l : Fin k) : 0 ≤ W l :=
  (abs_nonneg _).trans (hS.abs l)

theorem Data.le_sum (hS : Data k κ N G q extra f one X W z i j a b) : a + b ≤ q := by
  by_cases h : i = j
  · exact (hS.hij h).trans (hS.sum ▸ single_le_sum (fun l _ => hS.nonneg l) (mem_univ i))
  · calc a + b ≤ W i + W j := add_le_add hS.ha hS.hb
      _ = ∑ l ∈ {i, j}, W l := (sum_pair h).symm
      _ ≤ _ := hS.sum ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => hS.nonneg l

theorem Data.rays (H : Hub k κ N ν b₀) (hS : Data k κ N G q extra f one X W z i j a b) :
    ∑ l, W l * N (ray k κ l.val) = ν * q := by
  have : ∀ l : Fin k, W l * N (ray k κ l.val) = ν * W l := fun l => by rw [mul_comm]; congr 1; exact_mod_cast H.ray l.val
  simp only [this, ← mul_sum, hS.sum]

theorem Data.bound (hk : 5 ≤ k) (H : Hub k κ N ν b₀) (hS : Data k κ N G q extra f one X W z i j a b) {v v' : ℝ}
    (hv : Pays k κ N f (lift k b₀ q) a v) (hv' : Pays k κ N f (lift k b₀ q) b v') : X ≤ extra + base k ν b₀ q + v + v' := by
  refine hS.le.trans ?_
  obtain ⟨A, hA, hM, hb₀, hN⟩ := H.hub W z hS.abs
  obtain ⟨l₁, x₁, p1, p2, -, p4⟩ := hv
  obtain ⟨l₂, x₂, r1, r2, r3, r4⟩ := hv'
  have key := two_groups hk (W := fun d => W ((res k).symm d)) (A := A) (i := res k i) (j := res k j) (a := a) (b := b)
    (fun d => hS.nonneg _) hA hM hb₀ (by simpa using hS.ha) (by simpa using hS.hb)
    (fun h => by simpa using hS.hij ((res k).injective h)) p1 r1 p2 r2 r3
  have e1 : ∑ d, W ((res k).symm d) = q := by rw [Equiv.sum_comp (res k).symm W, hS.sum]
  have e2 : ∑ d, ∑ d', W ((res k).symm d) * W ((res k).symm d') * ker k (d - d') =
      ∑ l, ∑ l', W l * W l' * |sin (((l.val : ℝ) - l'.val) * ang k)| := by
    rw [← Equiv.sum_comp (res k)]
    refine sum_congr rfl fun l _ => ?_
    rw [← Equiv.sum_comp (res k)]
    exact sum_congr rfl fun l' _ => by rw [ker_res hk]; simp
  have e3 : ∑ d, A d * W ((res k).symm d) = ∑ l, A (res k l) * W l := by
    rw [← Equiv.sum_comp (res k)]; simp
  dsimp only at key
  rw [e1, e2, e3] at key
  rw [hS.rays H]
  have p4' := p4 i.val; have r4' := r4 j.val
  unfold lift at p4' r4'
  unfold base
  linarith

end OddHulls.C
