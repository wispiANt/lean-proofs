module
public import Critical.HeadCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert
namespace Critical.TwoRow
variable {r n k l : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n}
    {α ε η : ℝ} {S : Finset (Fin r)}

def headSet (p : Fin r → ℝ) (S : Finset (Fin r)) (ε : ℝ) (D : Fin r → Family n) :=
  univ.filter fun a => allowance p S D a ≤ 2*threshold ε*ε

theorem head_initial (hp : Parameters p) (u : ∀ m, Right (D m)) (S : Finset (Fin r)) (ε : ℝ)
    (a : Fin n) : a ∈ headSet p S ε D ↔ a.val < (headSet p S ε D).card := by
  let H := headSet p S ε D
  have d {x y : Fin n} (h : x ≤ y) (m : y ∈ H) : x ∈ H :=
    mem_filter.mpr ⟨mem_univ _,(allowance_mono hp u S h).trans (mem_filter.mp m).2⟩
  constructor
  · intro h
    have g : Iic a ⊆ H := fun _ hx => d (mem_Iic.mp hx) h
    have v := card_le_card g
    rw [Fin.card_Iic] at v
    exact v
  intro h
  by_contra e
  have g : H ⊆ Iio a := fun _ hx => mem_Iio.mpr (lt_of_not_ge fun f => e (d f hx))
  have v := card_le_card g
  rw [Fin.card_Iio] at v
  exact h.not_ge v

theorem head_size (ha : 0 < α) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {n r : ℕ} {p : Fin r → ℝ} {S : Finset (Fin r)} {D : Fin r → Family n},
      Parameters p → share p S = ε → failures p S D ≤ 4*(ε*scale ε) →
      ((headSet p S ε D).card:ℝ) ≤ 10*scale ε ∧
        (headSet p S ε D).card*ε ≤ failures p S D+η*(ε*scale ε) := by
  have y : Tendsto (fun ε => 10*(ε*scale ε)+2*threshold ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (small_scale.const_mul 10).add (threshold_lim.const_mul 2)
  filter_upwards [small_eventually ha,y.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    y.eventually (gt_mem_nhds (show (0:ℝ)<η/10 by positivity))] with ε s f g
  intro n r p S D hp e d
  have z := s.pos
  have l : 1 ≤ scale ε := by linarith [s.low]
  let A := headSet p S ε D
  have h (B : PointSet n) (u : B ⊆ A) :
      B.card*ε*(1-B.card*ε-2*threshold ε) ≤ failures p S D :=
    failure_count hp e B (fun _ hb => (mem_filter.mp (u hb)).2)
  have a : (A.card:ℝ) ≤ 10*scale ε := by
    by_contra! b
    let m := ⌈9*scale ε⌉₊
    have w : (m:ℝ) ≤ 10*scale ε := by
      have q : (m:ℝ) < 9*scale ε+1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    obtain ⟨B,u,v⟩ := exists_subset_card_eq (show m ≤ A.card by exact_mod_cast (w.trans b.le))
    have q := h B u
    rw [v] at q
    have t : 1-m*ε-2*threshold ε ≥ 1/2 := by
      linarith only [f,mul_le_mul_of_nonneg_right w z.le]
    have x : 9*scale ε ≤ (m:ℝ) := Nat.le_ceil _
    linarith only [mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ m*ε by positivity),
      q,d,mul_le_mul_of_nonneg_right x z.le,mul_le_mul_of_nonneg_right l z.le,z]
  refine ⟨a,?_⟩
  have k := mul_le_mul_of_nonneg_right a z.le
  have b : A.card*ε+2*threshold ε ≤ η/10 := by linarith only [k,g]
  change A.card*ε ≤ _
  linarith only [h A Subset.rfl,mul_le_mul_of_nonneg_left b
    (show (0:ℝ) ≤ A.card*ε by positivity),mul_le_mul_of_nonneg_left k v.le]
end Critical.TwoRow
