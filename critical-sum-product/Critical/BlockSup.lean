module
public import Critical.ThirdGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def candidates (p : Fin r → ℝ) :=
  {x : ℝ | ∃ (n : ℕ) (c : Fin r → ℕ), (∑ m, c m)+1 = n ∧ x = score p (block n c)}

def bestBlock (p : Fin r → ℝ) := sSup (candidates p)

theorem block_le (hp : Parameters p) {c : Fin r → ℕ} (h : (∑ m, c m)+1 = n) :
    score p (block n c) ≤ bestBlock p := by
  apply le_csSup _ (show score p (block n c) ∈ candidates p from ⟨n,c,h,rfl⟩)
  refine ⟨1,?_⟩
  rintro _ ⟨l,b,_,rfl⟩
  exact prod_le_one₀ (fun m _ => (mass_mem (hp.valid m) _).1)
    (fun m _ => (mass_mem (hp.valid m) _).2)

theorem gaussian_block (hp : Parameters p) : G p ≤ bestBlock p := by
  obtain ⟨x,g,h,_⟩ := (large p hp (le_refl r)).2.2.2.2
  obtain ⟨b,w⟩ := rounded_exists hp g 1
  rw [← h]
  apply le_of_tendsto (rounded_limit hp w).2
  filter_upwards [w.choose_spec] with n v
  exact block_le hp (by rw [v.2.1,Nat.sub_add_cancel v.1])

theorem pair_score (ne : i ≠ j) (p : Fin r → ℝ) (c : Fin r → ℕ)
    (h : (∑ m, c m)+1 = n) (v : ∑ m ∈ One.rest i j, c m = 0) :
    score p (block n c) = cdf n (1-p i) (c i)*(1-cdf n (p j) (c i))*
      (∏ m ∈ One.rest i j, p m)^n := by
  have z : c i+(c j+∑ m ∈ One.rest i j, c m) = ∑ m, c m := by
    rw [One.rest,add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),add_sum_erase _ _ (mem_univ _)]
  have e : balls n c = One.paired i j (ball univ (c i)) := by
    funext m
    by_cases l : m = i
    · simp [balls,One.paired,l]
    by_cases g : m = j
    · ext A
      simp [balls,One.paired,g,ne.symm,One.partner,card_compl]
      omega
    have y : c m = 0 := Nat.eq_zero_of_le_zero ((single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
      (show m ∈ One.rest i j by simp [One.rest,l,g])).trans v.le)
    ext; simp [balls,One.paired,l,g,y]
  rw [block_value,e]
  have y := One.paired_value (k := n) ne p (ball univ (c i))
  simpa only [score,Face.weight,← mass_dual (p _),dual_dual,cdf] using y

theorem test_block (hp : Parameters p) (ne : i ≠ j) (e : p j = 1-p i+ε)
    (x : 1-p i = 1/3) (k : ℕ) :
    1/4-(cdf (3*k+2) (1/3) k-1/2)^2-(3*(k:ℝ)+2)*ε/4 ≤ bestBlock p := by
  let c := fun m => if m = i then k else if m = j then 2*k+1 else 0
  have t : ∑ m ∈ One.rest i j, c m = 0 := sum_eq_zero fun m hm => by
    simp [c,(mem_erase.mp hm).1,(mem_erase.mp (mem_erase.mp hm).2).1]
  have l : (∑ m, c m)+1 = 3*k+2 := by
    have z : c i+(c j+∑ m ∈ One.rest i j, c m) = ∑ m, c m := by
      rw [One.rest,add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),add_sum_erase _ _ (mem_univ _)]
    rw [← z,t,show c i = k by simp [c],show c j = 2*k+1 by simp [c,ne.symm]]
    omega
  have b := block_le hp l
  rw [pair_score ne _ _ l t,show c i = k by simp [c],x] at b
  let U : Family (3*k+2) := ball univ k
  have d : Downward U := by
    intro A ha B g
    simp [U] at ha ⊢
    exact (card_le_card g).trans ha
  have y := One.decreasing_mass third (hp.valid j) (by linarith [One.pair hp ne]) d
  have f := (mass_mem third U).1
  have q := extra_loss hp ne e (3*k+2)
  push_cast at q
  let P := (∏ m ∈ One.rest i j, p m)^(3*k+2)
  have u : P ≤ 1 := pow_le_one₀ (prod_nonneg fun a _ => (hp.valid a).1.le)
    (prod_le_one₀ (fun a _ => (hp.valid a).1.le) (fun a _ => (hp.valid a).2.le))
  have g : 0 ≤ P := pow_nonneg (prod_nonneg fun a _ => (hp.valid a).1.le) _
  change _ ≤ bestBlock p
  apply le_trans _ b
  change 1/4-(μ (1/3) U-1/2)^2-_ ≤ μ (1/3) U*(1-μ (p j) U)*P
  change 1-P ≤ _ at q
  linarith only [q,mul_le_mul_of_nonneg_right y (mul_nonneg f g),
    mul_le_of_le_one_right (sq_nonneg (μ (1/3) U-1/2)) u]
end Critical.Obstruction
