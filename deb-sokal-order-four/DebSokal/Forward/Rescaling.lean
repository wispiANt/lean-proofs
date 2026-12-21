module

public import DebSokal.Forward.Monic

/-!
# Rescaling the forward rows

Transfer the conditional sign theorem to tables with normalized intercept one and second
parameter `1 + y + i*t`. Taking both `y` and `t` equal to the Eulerian order minus one and
restoring row zero yields the forward array.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Triangles Join Finset
open Three.Gen (Data table mass)

theorem forward_scaled (h : LocalForward) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t)
    {a p b : ℕ → ℝ} (ha : ∀ i, a i / b i = 1)
    (hp : ∀ i, p i / b i = 1+y+(i:ℝ)*t)
    (hb : ∀ i, 0 < b i) {m : ℕ} (hm : m ≤ 4) :
    Exact (table a p b) m := by
  let s : Data := ⟨fun _ => 1,fun i => 1+y+(i:ℝ)*t,fun _ => zero_lt_one,
    fun _ => by positivity,fun i => by simp only [Nat.cast_succ];linarith⟩
  have ht' : ∀ i, 0 < p i := by
    intro i
    have w : 0 < p i / b i := by rw [hp];positivity
    simpa using (lt_div_iff₀ (hb i)).mp w
  have e (i j : ℕ) : table a p b i j = mass p i * 1 * Three.Gen.family s i j := by
    rw [mul_one]
    exact Three.Gen.scale_table _ _ _ s (fun k => (ha k).symm) (fun k => (hp k).symm) ht' hb i j
  intro r c hr hc
  have u := monic_four h s hy ht (fun _ => rfl) (fun _ => rfl) hm r c hr hc
  rw [det_scaled (p:=mass p) (q:=fun _ => 1) e]
  have v : 0 < ∏ i, mass p (r i) := prod_pos (fun _ _ => prod_pos (fun _ _ => ht' _))
  simpa only [prod_const_one,one_mul,mul_one,mul_pos_iff_of_pos_left v] using
    And.intro (mul_nonneg v.le u.1) u.2

theorem forward_table (h : LocalForward) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t)
    {m : ℕ} (hm : m ≤ 4) :
    Exact (table (fun _ => 1) (fun i => 1+y+(i:ℝ)*t) (fun _ => 1)) m :=
  forward_scaled h hy ht (fun _ => div_one _) (fun _ => div_one _) (fun _ => zero_lt_one) hm

theorem forward_four (h : LocalForward) {u : ℝ} (hu : 1 ≤ u)
    {m : ℕ} (hm : m ≤ 4) : Supported (Deb.E u) m := by
  apply restore (fun _ => rfl) (Three.Gen.forward u)
  intro i hi
  have e : Peel.weight (u-1) = fun j : ℕ => 1+(u-1)+(j:ℝ)*(u-1) := by
    funext j
    unfold Peel.weight
    ring
  rw [e]
  exact forward_table h (sub_nonneg.mpr hu) (sub_nonneg.mpr hu) (hi.trans hm)

end DebSokal.Four
