module

public import GeneralPosition.Two

@[expose] public section

open Finset
namespace Cascade.Failure
open Two
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

def countAt (i : ℕ) := (univ.filter fun j => f.rank j = i).card

theorem rank_sum :
    ∑ j, f.rank j = (∑ i ∈ Icc 1 6, i*f.countAt i) +
      7*(f.countAt 7+(f.above 8).card) + f.tail 7 := by
  have he (s : ℕ) : s = (∑ i ∈ Icc 1 6, if s = i then i else 0) +
      7*((if s = 7 then 1 else 0)+(if 8 ≤ s then 1 else 0)) + (s-7) := by
    rw [sum_ite_eq]
    simp only [mem_Icc]
    split_ifs <;> omega
  calc
    _ = _ := sum_congr (s₁ := univ) rfl (fun j _ => he (f.rank j))
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_comm,← mul_sum,sum_add_distrib]
      simp only [← sum_filter,sum_const,smul_eq_mul,one_mul,tail,above,countAt,mul_comm]

def kept (K i : ℕ) : ℝ := max 0 ((f.countAt i:ℝ)-8*K)

def slack (D K : ℕ) : ℝ := 7*(K:ℝ)+13+D/3000

def seven (K : ℕ) : ℝ := max 0 ((f.countAt 7:ℝ)-slack (transverse f.X f.x) K)
def higher (K : ℕ) : ℝ := max 0 (((f.above 8).card:ℝ)-slack (transverse f.X f.x) K)

theorem kept_sum (K : ℕ) :
    (↑(∑ i ∈ Icc 1 6, i*f.countAt i) : ℝ) ≤
      (∑ i ∈ Icc (1:ℕ) 6, (i:ℝ)*f.kept K i) + 21*8*K := by
  have h (i : ℕ) : (i:ℝ)*f.countAt i ≤ (i:ℝ)*f.kept K i + (i:ℝ)*(8*K) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  have hs : (∑ i ∈ Icc (1:ℕ) 6, (i:ℝ)) = 21 := by
    rw [← Nat.cast_sum]
    norm_cast
  push_cast
  have hu := sum_le_sum (s := Icc 1 6) (fun i _ => h i)
  rw [sum_add_distrib,← sum_mul,hs,← mul_assoc] at hu
  exact hu

theorem total_contra {K : ℕ} {x : ℕ → ℝ}
    (hd : 400000 ≤ transverse f.X f.x)
    (hk : 400000*K ≤ 14*transverse f.X f.x)
    (hc : 2999*transverse f.X f.x ≤ 1000*∑ j, f.rank j)
    (hp : 1000*f.tail 7 ≤ 236*transverse f.X f.x)
    (h : Roots (f.kept K) x (f.seven K) (f.higher K))
    (hm : ∀ j, 1 ≤ j → j ≤ 6 → x j ≤ 1.001*transverse f.X f.x) : False := by
  let D := transverse f.X f.x
  have hs : (f.countAt 7:ℝ)-slack D K ≤ f.seven K := le_max_right _ _
  have ht : ((f.above 8).card:ℝ)-slack D K ≤ f.higher K := le_max_right _ _
  have hh := mass h hm
  have hr := f.kept_sum K
  rw [f.rank_sum] at hc
  unfold slack D at hs ht
  have hc' : 2999*(D:ℝ) ≤ 1000*((↑(∑ i ∈ Icc 1 6, i*f.countAt i) : ℝ) +
      7*((f.countAt 7:ℝ)+(f.above 8).card)+f.tail 7) := by exact_mod_cast hc
  have hp' : 1000*(f.tail 7:ℝ) ≤ 236*(D:ℝ) := by exact_mod_cast hp
  have hd' : 400000 ≤ (D:ℝ) := by exact_mod_cast hd
  have hk' : 400000*(K:ℝ) ≤ 14*(D:ℝ) := by exact_mod_cast hk
  linarith only [hd',hk',hc',hp',hs,ht,hh,hr]

end
end Cascade.Failure
