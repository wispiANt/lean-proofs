module

public import ThreeWise.Transfer
public import ThreeWise.Constructions

@[expose] public section

open Finset EMC
noncomputable section
namespace ThreeWise

variable {n k s j b : ℕ}

def count (F : Family n) (k : ℕ) := ((layer k univ) ∩ F).card

def missing (F : Family n) (k : ℕ) : ℝ := 1 - (count F k : ℝ) / n.choose k

theorem layer_density (F : Family n) (k : ℕ) :
    avg (layer k univ) (ind F) = (count F k : ℝ) / n.choose k := by
  have eq : (layer k univ).filter (fun X => X ∈ F) = layer k univ ∩ F := by ext; simp
  unfold avg ind
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_fin]
  rfl

theorem missing_nonneg (F : Family n) (hk : k ≤ n) : 0 ≤ missing F k := by
  unfold missing
  rw [← layer_density]
  exact sub_nonneg.mpr (density_bounds _ _ _ (by rw [card_fin]; exact hk)).2

private theorem parameters (hs : s < k) (hk : 5*k ≤ n) (ha : 5*j ≤ n) :
    (j:ℝ) / (n-(k+s)-j : ℕ) * (3-(s:ℝ)/k) ≤ 1 := by
  have h1 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h2 : 0 < ((n-(k+s)-j : ℕ):ℝ) := by
    exact_mod_cast (show 0 < n-(k+s)-j by omega)
  have hh : (4-(s:ℝ)/k)*j ≤ n-(k:ℝ)-s := by
    have hm : (0:ℝ) ≤ 4-(s:ℝ)/k := by
      have : (s:ℝ)/k ≤ 1 := (div_le_one h1).mpr (by exact_mod_cast hs.le)
      linarith
    rcases le_total j k with he|he
    · refine (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ k by exact_mod_cast he) hm).trans ?_
      rw [sub_mul,div_mul_cancel₀ _ h1.ne']
      linarith [show 5*(k:ℝ) ≤ n by exact_mod_cast hk]
    · have ht : (s:ℝ) ≤ (s:ℝ)/k*j := by
        simpa only [div_mul_cancel₀ _ h1.ne'] using
          (mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ j by exact_mod_cast he)
            (show 0 ≤ (s:ℝ)/k by positivity))
      linarith [show 5*(j:ℝ) ≤ n by exact_mod_cast ha,
        show (k:ℝ) ≤ j by exact_mod_cast he]
  rw [div_mul_eq_mul_div, div_le_one h2, Nat.cast_sub (by omega),Nat.cast_sub (by omega),
      Nat.cast_add]
  linarith

/-- The extra layer is tested against the two other top layers, including
zero ranks. The only structural assumptions are the union and rank budgets. -/
theorem extra_layer (E F G : Family n) (hc : Cross (k+j+b) E F G)
    (hk : 5*k ≤ n) (hj : 5*j ≤ n) (hb : 5*b ≤ n) (hp : 0 < s) (hs : s < k) :
    (count E (k+s) : ℝ) / n.choose (k+s) * ((1-(s:ℝ)/k)*(5/11)) ≤
      missing F j ^ 3 + missing G b ^ 3 := by
  unfold missing
  rw [← layer_density,← layer_density,← layer_density]
  have hk0 : 0 < k := by omega
  have hn : 5 * max j b ≤ n := by omega
  refine transfer (le_max_left j b) (le_max_right j b) (by rw [card_fin]; omega)
    (by positivity) ((div_le_one (by positivity : (0:ℝ) < k)).mpr (by exact_mod_cast hs.le))
    (by rw [card_fin]; exact parameters hs hk hn) E F G ?_
  intro H hh he X hx hf Y hy hg hd
  obtain ⟨_,h1⟩ := mem_powersetCard.mp hh
  obtain ⟨h2,h3⟩ := mem_powersetCard.mp hx
  obtain ⟨h4,h5⟩ := mem_powersetCard.mp hy
  have hu := hc H he X hf Y hg
  have d1 := (subset_sdiff.mp h2).2.symm
  have d2 := (subset_sdiff.mp h4).2.symm
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d2,hd⟩),
    card_union_of_disjoint d1,h1,h3,h5] at hu
  omega

end ThreeWise
