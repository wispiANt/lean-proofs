module
public import Critical.LatticeGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology EF Finset CrossMany
namespace Critical.Lattice
variable {r k t : ℕ} {p : Fin r → ℝ} {C : Table r k}

def total (p : Fin r → ℝ) (C : Table r k) (i : Fin r) := ∑ A, weight p C i A
def second (p : Fin r → ℝ) (C : Table r k) (a : ℝ) :=
  ∑ i, (1-2*(1-p i)) * ∑ A, weight p C i A/a * (coord (C i A)/σ (p i))^2

theorem charge (hp : Parameters p) (h : Feasible t C) (e : value p C = M p t)
    (d : Fin r → ℤ) (hd : ∀ A, Tight t C A → (t:ℤ)-holes A ≤ ∑ i, d i) :
    ∑ i, gain p C 0 i ≤ ∑ i, total p C i*d i := by
  let b : Caps r k := fun i _ => d i
  have m : (∑ i, gain p C b i) ≤ 0 := by
    by_contra! z
    obtain ⟨n,U,u,v⟩ := improve hp h ((G_pos p).trans_le ((G_le_M hp t).trans e.ge))
      (show Allowed t C b from hd) z
    exact v.not_ge ((score_le_Mn hp u).trans ((Mn_le_M hp t n).trans e.ge))
  rw [← sub_nonpos,← sum_sub_distrib]
  apply le_trans _ m
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  simp [gain,total,b,sum_mul,mul_sub,sum_sub_distrib]

theorem row_le (hp : Parameters p) (h : Feasible t C) (e : value p C = M p t)
    (i j : Fin r) : total p C i ≤ total p C j := by
  by_contra! f
  obtain ⟨n,hn⟩ := exists_nat_gt (((t:ℝ)*total p C i-∑ k, gain p C 0 k)/
    (total p C i-total p C j))
  let d := fun k => (if k = i then (t:ℤ)-n else 0)+(if k = j then (n:ℤ) else 0)
  have s : ∑ k, d k = t := by simp [d,sum_add_distrib]
  have m := charge hp h e d (fun _ _ => by rw [s]; omega)
  simp [d,mul_add,sum_add_distrib] at m
  linarith only [m,(div_lt_iff₀ (sub_pos.mpr f)).mp hn]

theorem total_pos (hp : Parameters p) (v : 0 < value p C)
    {i A c} (hc : C i A = .real c) : 0 < total p C i := by
  have y := row_pos hp v i
  have u (B : PointSet k) : 0 < atomMass (1-p i) B := atom_pos hp i B
  have z := sigma_pos (hp.valid i)
  apply sum_pos'
  · intro B _
    apply div_nonneg (mul_nonneg (u B).le _) y.le
    cases C i B with
    | real _ => exact (div_pos (phi_pos _) z).le
    | _ => exact le_rfl
  refine ⟨A,mem_univ _,?_⟩
  rw [weight,hc,density]
  exact div_pos (mul_pos (u A) (div_pos (phi_pos _) z)) y

theorem tight_exists (hp : Parameters p) (h : Feasible t C) (e : value p C = M p t)
    (j : Fin r) (y : 0 < total p C j) : ∃ A, Tight t C A := by
  by_contra! f
  obtain ⟨n,hn⟩ := exists_nat_gt ((-(∑ i, gain p C 0 i))/total p C j)
  have m := charge hp h e (fun i => if i = j then -(n:ℤ) else 0)
    (fun A u => (f A u).elim)
  simp at m
  linarith only [m,(div_lt_iff₀ y).mp hn]

theorem gain_formula (hp : Parameters p) {a : ℝ} (ha : 0 < a)
    (w : ∀ i, total p C i = a) :
    (∑ i, gain p C 0 i) = a*((4*(r:ℝ)-2)-second p C a)/6 := by
  have m (i) : gain p C 0 i = a/2+(1-2*(1-p i))*a/6 -
      a/6*((1-2*(1-p i))*∑ A, weight p C i A/a*(coord (C i A)/σ (p i))^2) := by
    have u : ∑ A, weight p C i A = a := w i
    calc
      _ = (∑ A, weight p C i A)/2+(1-2*(1-p i))*(∑ A, weight p C i A)/6 -
          a/6*((1-2*(1-p i))*∑ A, weight p C i A/a*(coord (C i A)/σ (p i))^2) := by
        simp only [gain,Pi.zero_apply,Int.cast_zero,sub_zero,Edge.K,Edge.D,sum_div,mul_sum,
          ← sum_add_distrib,← sum_sub_distrib]
        refine sum_congr rfl fun A _ => ?_
        field_simp
        ring
      _ = _ := by rw [u]
  simp only [m,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_div,← sum_mul,hp.critical,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,second]
  ring

/-- Theorem 19, necessary conditions at an attaining table. -/
theorem lattice_contact (hp : Parameters p) (h : Feasible t C) (e : value p C = M p t)
    (finite : ∃ i A c, C i A = .real c) :
    ∃ a : ℝ, 0 < a ∧ (∀ i, total p C i = a) ∧
    ∃ A, Tight t C A ∧ (∀ B, Tight t C B → holes A ≤ holes B) ∧
      4*(r:ℝ)-2-6*((t:ℝ)-holes A) ≤ second p C a ∧
      ((∀ B, Tight t C B → holes B+1 = t) → 4*((r:ℝ)-2) ≤ second p C a) := by
  obtain ⟨j,X,c,hc⟩ := finite
  have y := total_pos hp ((G_pos p).trans_le ((G_le_M hp t).trans e.ge)) hc
  have w (i) := le_antisymm (row_le hp h e i j) (row_le hp h e j i)
  obtain ⟨B,u⟩ := tight_exists hp h e j y
  classical
  obtain ⟨A,f,g⟩ := exists_min_image (univ.filter (Tight t C)) holes
    ⟨B,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  have z := (mem_filter.mp f).2
  have l (D) (v : Tight t C D) := g D (mem_filter.mpr ⟨mem_univ _,v⟩)
  refine ⟨_,y,w,A,z,l,?_⟩
  have m := charge hp h e (fun i => if i = j then (t:ℤ)-holes A else 0)
    (fun D v => by simp; have := l D v; omega)
  rw [gain_formula hp y w] at m
  simp at m
  have s : 4*(r:ℝ)-2-6*((t:ℝ)-holes A) ≤ second p C (total p C j) := by
    apply le_of_mul_le_mul_left _ y
    linarith
  refine ⟨s,fun d => ?_⟩
  have a : (holes A:ℝ)+1 = t := by exact_mod_cast d A z
  linarith
end Critical.Lattice
