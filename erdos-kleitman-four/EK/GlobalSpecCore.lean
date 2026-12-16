module

public import EMC.SpectralProj

@[expose] public section


/- Adapted from EMC.SpectralResidual for the layer on 4k+1 points. -/
open Finset EMC EMC.Spec
noncomputable section
namespace EK.GlobalSpec
variable {k j : ℕ}

def ρ (k : ℝ) := k/(3*k+1)
def d (k : ℝ) := (k-1)/(3*k)
def u (k : ℝ) := d k*(k-2)/(3*k-1)


def mult (k j : ℕ) : ℝ := (-1 / ρ k) * signed k (3*k+1) j

theorem mult_two (hk : 3 ≤ k) : mult k 2 = -d k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  rw [mult, signed, ratio_step, ratio_one, Nat.cast_sub (by omega), Nat.add_sub_cancel]
  unfold d ρ
  push_cast
  field_simp

theorem mult_bound (hk : 3 ≤ k) (hj : 2 ≤ j) :
    -d k ≤ mult k j ∧ mult k j ≤ u k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hd : 0 ≤ d k := by
    unfold d
    have : 0 ≤ (k:ℝ) - 1 := by linarith
    positivity
  have ht : 0 ≤ u k := by
    unfold u
    exact div_nonneg (mul_nonneg hd (by linarith)) (by linarith)
  have htd : u k ≤ d k := by
    rw [u, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hd
  rcases hj.eq_or_lt with he | he
  · rw [← he, mult_two hk]
    constructor <;> linarith
  have e3 : mult k 3 = u k := by
    rw [mult, signed, ratio_step, show 3*k+1-2 = 3*k-1 by omega, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    have h2 := mult_two hk
    rw [mult, signed] at h2
    unfold u
    have ht' : d k = -((-1 / ρ k) * ((-1:ℝ)^2 * ratio k (3*k+1) 2)) := by linarith
    rw [ht']
    ring
  have hh : |mult k j| ≤ u k := by
    rw [← e3, ← abs_of_nonneg (show 0 ≤ mult k 3 by rw [e3]; exact ht)]
    simp only [mult, abs_mul, abs_signed]
    exact mul_le_mul_of_nonneg_left (ratio_antitone (by omega) he) (abs_nonneg _)
  rw [abs_le] at hh
  constructor <;> linarith

variable {α : Type*} [DecidableEq α] {s B : Finset α} {f : Finset α → ℝ}

def Tr (k : ℕ) (s : Finset α) (g : Finset α → ℝ) (X : Finset α) :=
  (-1 / ρ k) * K k s g X

theorem symmTr (s : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    dot (layer k s) (Tr k s f) g = dot (layer k s) (Tr k s g) f := by
  unfold Tr
  rw [scale, scale, dotK]

theorem applyTr (hf : Van s k j f) (hs : s.card = 4*k+1) :
    Van s k j (Tr k s f) := by
  intro B hB hc
  unfold Tr
  rw [scale, hf.applyK (by omega : k ≤ s.card-k) B hB hc, mul_zero]

theorem dotIncG (hf : Van s k j f) (hs : s.card = 4*k+1) (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer k s) (Tr k s f) (inc B) = mult k B.card * dot (layer k s) f (inc B) := by
  unfold Tr
  rw [scale, hf.dotK_inc (by omega) hB hc, show s.card-k = 3*k+1 by omega, ← mul_assoc]
  rfl

theorem resPSD (hs : s.card = 4*k+1) (hf : Van s k 2 f) (x y z : ℝ)
    (h : ∀ j, 2 ≤ j → 0 ≤ x + y * mult k j + z * (mult k j)^2) :
    0 ≤ x * dot (layer k s) f f + y * dot (layer k s) (Tr k s f) f +
      z * dot (layer k s) (Tr k s f) (Tr k s f) := by
  let P := fun (g : Finset α → ℝ) X => x * g X + y * Tr k s g X + z * Tr k s (Tr k s g) X
  have he (g u : Finset α → ℝ) :
      dot (layer k s) (P g) u = x * dot (layer k s) g u +
        y * dot (layer k s) (Tr k s g) u + z * dot (layer k s) (Tr k s u) (Tr k s g) := by
    unfold P
    rw [add, add, scale, scale, scale, symmTr _ _ (Tr k s g)]
  rw [← he]
  refine psd P ?_ ?_ f hf
  · intro g u
    rw [he, he, comm _ g u, symmTr _ _ g, comm _ (Tr k s u) (Tr k s g)]
  intro i hi _ g hg
  refine ⟨_, h i hi, hg.lead (fun j => x + y * mult k j + z * (mult k j)^2) ?_⟩
  intro B hB hc
  unfold P
  rw [add, add, scale, scale, scale, dotIncG (applyTr hg hs) hs hB hc, dotIncG hg hs hB hc]
  ring

theorem resBounds (hk : 3 ≤ k) (hs : s.card = 4*k+1) (hf : Van s k 2 f) :
    -d k * dot (layer k s) f f ≤ dot (layer k s) (Tr k s f) f ∧
    dot (layer k s) (Tr k s f) f ≤ u k * dot (layer k s) f f ∧
    dot (layer k s) (Tr k s f) (Tr k s f) ≤
      (u k - d k) * dot (layer k s) (Tr k s f) f + d k * u k * dot (layer k s) f f := by
  have h₁ := resPSD hs hf (d k) 1 0 (fun j hj => by linarith [(mult_bound hk hj).1])
  have h₂ := resPSD hs hf (u k) (-1) 0 (fun j hj => by linarith [(mult_bound hk hj).2])
  have h₃ := resPSD hs hf (d k * u k) (u k - d k) (-1) (fun j hj => by
    obtain ⟨l,r⟩ := mult_bound hk hj
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)])
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩

theorem resQuad (hk : 3 ≤ k) (hs : s.card = 4*k+1) (hf : Van s k 2 f) :
    Van s k 3 (fun X => Tr k s f X - (-d k) * f X) := by
  rw [← mult_two hk]
  exact hf.lead (mult k) (fun _ => dotIncG hf hs)

end EK.GlobalSpec
