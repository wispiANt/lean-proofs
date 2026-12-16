module

public import EK.GlobalSpecProj
public import EK.RefinedReduction
public import EK.Linear

@[expose] public section


/- Adapted from EMC.Spectral for the nonuniform four-member problem. -/
open Finset EMC EMC.Spec
noncomputable section
namespace EK.GlobalSpec
open EK.Refined EK.Counting EK.Finite

def B₂ (k : ℕ) (a m w : ℝ) :=
  let c := center k a
  c^2 + (u k - d k)*(m - a*c) + u k*d k*a*(1-a) + (1-u k)*(1+d k)*w

private theorem spectral_scalar {k : ℕ} (hk : 3 ≤ k) (a m w z : ℝ)
    (h : -d k * (a*(1-a) - w) ≤ m - center k a * a - w ∧
      m - center k a * a - w ≤ u k * (a*(1-a) - w) ∧
      z - center k a * center k a - w ≤
        (u k - d k) * (m - center k a * a - w) + d k * u k * (a*(1-a) - w)) :
    endpoint a (center k a) m (u k) ≤ w ∧ w ≤ endpoint a (center k a) m (-d k) ∧
      z ≤ B₂ k a m w := by
  have hr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hd : 0 < d k := div_pos (by linarith) (by positivity)
  have hd' : d k < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ht : u k < 1 := by
    rw [u, div_lt_one (by linarith)]
    linarith [mul_lt_mul_of_pos_right hd' (by linarith : 0 < (k:ℝ)-2)]
  rw [endpoint, endpoint, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith), B₂]
  exact ⟨by linarith only [h.2.1], by linarith only [h.1], by linarith only [h.2.2]⟩

theorem spectral_bounds {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    (hk : 3 ≤ k) (hn : Fintype.card α = 4*k+1) (G : Finset α → ℝ) {a : ℝ}
    (ha : avg (layer k univ) G = a) (hb : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1)
    (m w : ℝ) (hm : avg (layer k univ) (fun X => G X * op k G X) = m)
    (hw : avg (layer k univ) (fun X => lin (coeff k G) X ^ 2) = w) :
    endpoint a (center k a) m (u k) ≤ w ∧ w ≤ endpoint a (center k a) m (-d k) ∧ avg (layer k univ) (op k G) = (center k a) ∧
    avg (layer k univ) (fun X => G X * lin (coeff k G) X) = w ∧
    avg (layer k univ) (fun X => op k G X * lin (coeff k G) X) = w ∧
    avg (layer k univ) (fun X => op k G X ^ 2) ≤ B₂ k a m w ∧
    avg (layer k univ) (fun X => (op k G X + d k * G X) * lin (coeff k G) X ^ 2) =
      ((center k a) + d k * a) * w + (1 + d k) * avg (layer k univ) (fun X => lin (coeff k G) X ^ 3) := by
  have hcard : (univ : Finset α).card = 4*k+1 := by rw [card_univ, hn]
  have hne : (layer k (univ : Finset α)).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hL := avg_lin (by omega : k ≤ Fintype.card α) (sum_coeff k G)
  have hf := van_rem hk hn ha
  have hz := (applyTr hf hcard).congr (g := fun X => op k G X - (center k a) - lin (coeff k G) X)
    (T_rem a hk hn G)
  have hGL := (hf.recover hne hL hw).2
  obtain ⟨hU,hUL⟩ := hz.recover hne hL hw
  have hG2 : dot (layer k univ) G G = a := by
    refine Eq.trans ?_ ha
    exact avg_congr fun X hX => by rcases hb X hX with h | h <;> simp [h]
  have hUG : dot (layer k univ) (op k G) G = m := (Spec.comm _ _ _).trans hm
  have he (g : Finset α → ℝ) : dot (layer k univ) (Tr k univ (res a k G)) g =
      dot (layer k univ) (fun X => op k G X - (center k a) - lin (coeff k G) X) g :=
    dot_congr (T_rem a hk hn G) g
  have h := resBounds hk hcard hf
  rw [he (res a k G), he (Tr k univ (res a k G)), Spec.comm _ _ (Tr k univ (res a k G)), he] at h
  unfold res at h
  rw [residual_dot hne hL hw ha ha hGL hGL, residual_dot hne hL hw hU ha hUL hGL,
    residual_dot hne hL hw hU hU hUL hUL, hG2, hUG,
    show a - a * a = a*(1-a) by ring] at h
  obtain ⟨hl,hu,hb2⟩ := spectral_scalar hk a m w _ h
  refine ⟨hl, hu, hU, hGL, hUL, ?_, projection hk hn hf hw⟩
  simpa only [sq, dot] using hb2

theorem spectral {k : ℕ} (hk : 4 ≤ k) (F : Family k) :
    let a := density F k
    let c₀ := 1 - (E k : ℝ)*a
    let L := lin (coeff k (ind F))
    let w := avg (layer k univ) (fun X => L X ^ 2)
    let m := a - (E k : ℝ)*two k k (pair F)
    endpoint a c₀ m (u k) ≤ w ∧ w ≤ endpoint a c₀ m (-d k) ∧
    avg (layer k univ) (Linear.U F) = c₀ ∧
    avg (layer k univ) (fun X => ind F X * L X) = w ∧
    avg (layer k univ) (fun X => Linear.U F X * L X) = w ∧
    avg (layer k univ) (fun X => Linear.U F X ^ 2) ≤ B₂ k a m w ∧
    avg (layer k univ) (fun X => (Linear.U F X + d k * ind F X) * L X ^ 2) =
      (c₀ + d k*a)*w + (1+d k)*avg (layer k univ) (fun X => L X ^ 3) := by
  exact spectral_bounds (by omega : 3 ≤ k) (by simp [Point]) (ind F)
    (density_avg F k).symm (fun _ _ => by unfold ind; split <;> simp) _ _
    (Slope.avg_mass F) rfl

end EK.GlobalSpec
