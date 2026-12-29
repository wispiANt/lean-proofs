module
public import Critical.FaceClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

open Critical.Cert

theorem face (hr : 3 ≤ r) (ha : 0 < α) (a : α ≤ 1/2) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {p : Fin r → ℝ} {i j : Fin r},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      let d := depth (1-p i) ε
      Mn p 1 d = M p 1 ∧
      IsGreatest {x : ℝ | ∃ s ≤ d, 1 ≤ s ∧ ∃ D : Family s, Downward D ∧ x = dualValue p i j D}
        (M p 1) ∧
      (∀ n (D : Fin r → Family n), Optimal p D ↔
        ∃ k ≤ d, 1 ≤ k ∧ ∃ e : Fin k ↪ Fin n, ∃ U : Family k,
          Winner p i j U ∧ D = fun m => expand e (One.paired i j U m)) ∧
      ∀ k (D : Family k), Winner p i j D → (k:ℝ) ≤ (1+η)*length (1-p i) ε := by
  filter_upwards [resolve hr ha a,winner_length ha a v,winner_length ha a zero_lt_one]
    with ε h l g
  intro p i j hp ne e hx
  have R := h hp ne e hx
  refine ⟨phase_value hp (R.phase hp),R.formula hp ne,?_,l _ _ hp i j ne hx e⟩
  intro n D
  constructor
  · intro b
    obtain ⟨k,f,U,w,y⟩ := b.classify hp ne R
    have t := g _ _ hp i j ne hx e k U w
    rw [one_add_one_eq_two] at t
    exact ⟨k,by exact_mod_cast t.trans (Nat.le_ceil _),w.positive hp ne,f,U,w,y⟩
  rintro ⟨k,_,_,f,U,w,rfl⟩
  exact expanded_optimal ne w f

theorem face_odd {b : ℕ} (hr : 3 ≤ r) (hb : 3 ≤ b) (ho : Odd b) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {p : Fin r → ℝ} {i j : Fin r},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i = 1/(b:ℝ) →
      |(1/4-M p 1)/(ε*scale ε)-1/(8*log b)| ≤ η ∧
      ∀ k (D : Family k), Winner p i j D →
        (1-η)*length (1-p i) ε ≤ (k:ℝ) ∧ (k:ℝ) ≤ (1+η)*length (1-p i) ε := by
  have g : (3:ℝ) ≤ b := by exact_mod_cast hb
  have ha : 0 < 1/(b:ℝ) := by positivity
  have u : 1/(b:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  filter_upwards [resolve hr ha u,odd_length hb ho v,odd_asymptotic hb ho v,winner_length ha u v]
    with ε h l a t
  intro p i j hp ne e hx
  have x : 1-p i ∈ Set.Icc (1/(b:ℝ)) (1/2) := hx.symm ▸ Set.left_mem_Icc.mpr u
  obtain ⟨P,d,m,_⟩ := compact_max hp 1
  obtain ⟨k,_,_,D,w,_⟩ := h hp ne e x P d m
  exact ⟨a r p hp i j ne hx e k D w,fun n U z =>
    ⟨l r p hp i j ne hx e n U z,t r p hp i j ne x e n U z⟩⟩
end Critical.TwoRow
