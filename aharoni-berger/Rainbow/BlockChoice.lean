module
public import Rainbow.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Rainbow
open Classical Finset Real
variable {I X Y : Type} {E : Board I X Y} {R : Finset I} {P : Finset X}
  {F : I → Finset Y} {d L : ℕ}

def Budget (R : Finset I) (F : I → Finset Y) (L : ℕ) (D : Finset Y) :=
  ∀ i ∈ R, (D ∩ F i).card ≤ L

theorem cost_pos (ne : R.Nonempty) (F : I → Finset Y) (D : Finset Y) :
    0 < cost R F 1 D := sum_pos (fun _ _ => exp_pos _) ne

theorem block_choice [Fintype Y] (hc : R.card = P.card+1) (cl : Closed E R P)
    (hd : 1 ≤ d) (dt : d ≤ P.card) (F : I → Finset Y)
    (hl : 17*log (2*P.card) < L) :
    ∃ D f, Stage E R P D f ∧ Budget R F L D ∧
      (∀ i ∈ R, (D ∩ F i).card < L) ∧
      (∀ g, Stage E R P D g → g ≤ f) ∧
      ∀ y g, Stage E R P (insert y D) (f+g) →
        ((d:ℝ)+f+g)^16 / cost R F 1 (insert y D) ≤ ((d:ℝ)+f)^16 / cost R F 1 D := by
  let pool := ((univ : Finset (Finset Y)) ×ˢ range (P.card+1)).filter
    (fun p => Stage E R P p.1 p.2 ∧ Budget R F L p.1)
  let score := fun p : Finset Y × ℕ => ((d:ℝ)+p.2)^16 / cost R F 1 p.1
  have mem (D : Finset Y) (f : ℕ) (st : Stage E R P D f) (b : Budget R F L D) :
      (D,f) ∈ pool := mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (stage_le st))⟩,st,b⟩
  have init := mem ∅ 0 (initial_stage hc cl) (by simp [Budget])
  obtain ⟨⟨D,f⟩,h,opt⟩ := exists_max_image pool score ⟨_,init⟩
  obtain ⟨st,b⟩ := (mem_filter.mp h).2
  change Stage E R P D f at st
  change Budget R F L D at b
  have ne : R.Nonempty := card_pos.mp (by omega)
  have pos : (0:ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have c0 : cost R F 1 ∅ = R.card := by simp [cost]
  have bound := opt _ init
  change ((d:ℝ)+(↑(0:ℕ):ℝ))^16 / cost R F 1 ∅ ≤ ((d:ℝ)+f)^16 / cost R F 1 D at bound
  rw [div_le_div_iff₀ (cost_pos ne _ _) (cost_pos ne _ _),Nat.cast_zero,add_zero,c0] at bound
  have cp := cost_pos ne F D
  have hh : cost R F 1 D ≤ (2*(P.card:ℝ))^17 := by
    have a : (d:ℝ)+f ≤ 2*P.card := by
      exact_mod_cast (show d+f ≤ 2*P.card by have := stage_le st;omega)
    have c : (R.card:ℝ) ≤ 2*P.card := by exact_mod_cast (show R.card ≤ 2*P.card by omega)
    rw [pow_succ]
    apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) a 16) c (by positivity) (by positivity))
    exact le_trans (le_mul_of_one_le_left cp.le (one_le_pow₀ dp)) bound
  have strict : ∀ i ∈ R, (D ∩ F i).card < L := by
    intro i hi
    have one : exp (1*((D ∩ F i).card:ℝ)) ≤ cost R F 1 D :=
      single_le_sum (f:=fun j => exp (1*((D ∩ F j).card:ℝ))) (fun _ _ => (exp_pos _).le) hi
    have h := exp_lt_exp.mpr hl
    rw [show (17:ℝ) = ↑(17:ℕ) by norm_num,exp_nat_mul,exp_log (by positivity)] at h
    rw [one_mul] at one
    exact_mod_cast exp_lt_exp.mp ((one.trans hh).trans_lt h)
  refine ⟨D,f,st,b,strict,?_,?_⟩
  · intro g sg
    have cmp := opt _ (mem D g sg b)
    change ((d:ℝ)+g)^16 / cost R F 1 D ≤ ((d:ℝ)+f)^16 / cost R F 1 D at cmp
    rw [div_le_div_iff_of_pos_right cp] at cmp
    by_contra! bad
    exact (pow_lt_pow_left₀ (show (d:ℝ)+f < d+g by exact_mod_cast Nat.add_lt_add_left bad d)
      (by positivity) (by decide : (16:ℕ) ≠ 0)).not_ge cmp
  · intro y g sg
    have b' : Budget R F L (insert y D) := by
      intro i hi
      have sub : insert y D ∩ F i ⊆ insert y (D ∩ F i) := by
        intro z hz
        simp at hz ⊢
        grind
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (strict i hi))
    rw [add_assoc,← Nat.cast_add]
    exact opt (insert y D,f+g) (mem (insert y D) (f+g) sg b')

theorem ratio_step {u g c v : ℝ} (hu : 0 < u) (hg : 0 ≤ g) (hc : 0 < c) (hv : 0 < v)
    (h : (u+g)^16/v ≤ u^16/c) :
    16*g*c ≤ u*(v-c) := by
  rw [div_le_div_iff₀ hv hc] at h
  have a := one_add_mul_le_pow (show -2 ≤ g/u from le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) 16
  rw [show 1+g/u = (u+g)/u by field_simp,div_pow] at a
  norm_num at a
  have b : (1+16*(g/u))*c ≤ v := by
    apply le_trans (mul_le_mul_of_nonneg_right a hc.le)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm v]
    exact h
  have eq : u*((1+16*(g/u))*c) = u*c+16*g*c := by field_simp
  linarith [mul_le_mul_of_nonneg_left b hu.le]

end Rainbow
