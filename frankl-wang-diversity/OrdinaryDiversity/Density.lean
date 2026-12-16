module

public import Mathlib.Tactic.LinearCombination
public import OrdinaryDiversity.DensityInput
public import OrdinaryDiversity.Layers
public import OrdinaryDiversity.Caps

@[expose] public section

open Finset
namespace FranklWang
variable {n t : ℕ} {F : Family n} {i j : Fin n}

noncomputable def delDen (F : Family n) (t : ℕ) (i : Fin n) : ℝ :=
  (#(avoiding F i) : ℝ) / (n-1).choose t

noncomputable def excDen (F : Family n) (t : ℕ) (i j : Fin n) : ℝ :=
  (#(exclusive F i j) : ℝ) / (n-2).choose (t-1)

noncomputable def delThreshold (n t : ℕ) : ℝ :=
  t*((t:ℝ)-1)*(t-2)*(4*n-3*t-7)/(((n:ℝ)-1)*(n-2)*(n-3)*(n-4))

noncomputable def secThreshold (n t : ℕ) : ℝ :=
  ((t:ℝ)-1)*(t-2)*(3*n-2*t-6)/(((n:ℝ)-2)*(n-3)*(n-4))

private theorem choose_shift {a b k : ℕ} (ha : k+1 ≤ a) (hb : k+1 ≤ b) :
    ((a:ℝ)-k)*(↑((a-(k+1)).choose (b-(k+1))) : ℝ) =
      ((b:ℝ)-k)*((a-k).choose (b-k)) := by
  have h := Nat.add_one_mul_choose_eq (a-(k+1)) (b-(k+1))
  rw [show a-(k+1)+1 = a-k by omega, show b-(k+1)+1 = b-k by omega,mul_comm _ (b-k)] at h
  rw [← Nat.cast_sub (show k ≤ a by omega), ← Nat.cast_sub (show k ≤ b by omega)]
  exact_mod_cast h

theorem den_shift (hk : 4 ≤ t) (hn : 2*t < n) :
    ((n:ℝ)-1)*((n-2).choose (t-1)) = (t:ℝ)*((n-1).choose t) := by
  have g := Nat.add_one_mul_choose_eq (n-2) (t-1)
  rw [show n-2+1=n-1 by omega,show t-1+1=t by omega,mul_comm _ t] at g
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ n by omega)]
  exact_mod_cast g

private theorem next_shift {k : ℕ} (hk : k+1 ≤ t) (hn : 2*t < n) :
    ((n:ℝ)-(↑k+1)) * ((n-(k+2)).choose (t-(k+1))) =
      ((t:ℝ)-k)*((n-(k+1)).choose (t-k)) := by
  have g := choose_shift (a := n-1) (k := k) (by omega) hk
  rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,
    show n-1-(k+1) = n-(k+2) by omega,show n-1-k = n-(k+1) by omega] at g
  rw [show (n:ℝ)-(↑k+1)=n-1-k by ring]
  exact g

private theorem pascal (hk : 4 ≤ t) (hn : 2*t < n) :
    (bound n t : ℝ) + (n-6).choose (t-4) - (n-6).choose (t-2)
      = 3*((n-4).choose (t-3) : ℝ) - 2*((n-5).choose (t-4) : ℝ) ∧
    (bound n t : ℝ) + 2*((n-6).choose (t-4) : ℝ) + (n-6).choose (t-3) - (n-6).choose (t-2)
      = 4*((n-4).choose (t-3) : ℝ) - 3*((n-5).choose (t-4) : ℝ) := by
  have aux (a b : ℕ) (ha : a ≤ 5) (hb : b ≤ 3) :
      ((n-a).choose (t-b) : ℝ) = ((n-(a+1)).choose (t-(b+1)) : ℝ) + (n-(a+1)).choose (t-b) := by
    have e := Nat.choose_succ_left (n-(a+1)) (t-b) (by omega)
    rw [show n-(a+1)+1 = n-a by omega, show t-b-1 = t-(b+1) by omega] at e
    exact_mod_cast e
  unfold bound
  constructor <;> linarith only [aux 3 2 (by decide) (by decide), aux 4 2 (by decide) (by decide),
    aux 5 2 (by decide) (by decide), aux 4 3 (by decide) (by decide), aux 5 3 (by decide) (by decide)]

theorem delThreshold_count (hk : 4 ≤ t) (hn : 2*t < n) :
    delThreshold n t * ((n-1).choose t) =
      (bound n t : ℝ) + 2*((n-6).choose (t-4) : ℝ) + (n-6).choose (t-3) - (n-6).choose (t-2) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast (show 9 ≤ n by omega)
  have h1 := next_shift (k:=1) (by omega : 1+1 ≤ t) hn
  have h2 := next_shift (k:=2) (by omega : 2+1 ≤ t) hn
  have h3 := next_shift (k:=3) (by omega : 3+1 ≤ t) hn
  norm_num at h1 h2 h3
  unfold delThreshold
  rw [(pascal hk hn).2, div_mul_eq_mul_div, div_eq_iff
    (show ((n:ℝ)-1)*(n-2)*(n-3)*(n-4) ≠ 0 by
      exact ne_of_gt (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)))]
  linear_combination
    - ((t:ℝ)-1)*(t-2)*(4*n-3*t-7) * (den_shift hk hn)
    - ((n:ℝ)-1)*(t-2)*(4*n-3*t-7) * h1
    - ((n:ℝ)-1)*(n-2)*(4*n-3*t-7) * h2
    + 3*((n:ℝ)-1)*(n-2)*(n-3) * h3

theorem secThreshold_count (hk : 4 ≤ t) (hn : 2*t < n) :
    secThreshold n t * ((n-2).choose (t-1)) =
      (bound n t : ℝ) + (n-6).choose (t-4) - (n-6).choose (t-2) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast (show 9 ≤ n by omega)
  have h1 := next_shift (k:=1) (by omega : 1+1 ≤ t) hn
  have h2 := next_shift (k:=2) (by omega : 2+1 ≤ t) hn
  have h3 := next_shift (k:=3) (by omega : 3+1 ≤ t) hn
  norm_num at h1 h2 h3
  unfold secThreshold
  rw [(pascal hk hn).1, div_mul_eq_mul_div, div_eq_iff
    (show ((n:ℝ)-2)*(n-3)*(n-4) ≠ 0 by
      exact ne_of_gt (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)))]
  linear_combination
    - ((t:ℝ)-2)*(3*n-2*t-6) * h1
    - ((n:ℝ)-2)*(3*n-2*t-6) * h2
    + 2*((n:ℝ)-2)*(n-3) * h3

theorem delDen_pos_den (hn : 2*t < n) : 0 < ((n-1).choose t : ℝ) := by
  exact_mod_cast Nat.choose_pos (show t ≤ n-1 by omega)

theorem excDen_pos_den (hk : 4 ≤ t) (hn : 2*t < n) :
    0 < ((n-2).choose (t-1) : ℝ) := by
  exact_mod_cast Nat.choose_pos (show t-1 ≤ n-2 by omega)

theorem section_dichotomy (hk : 4 ≤ t) (hn : 2*t < n)
    (hu : uniform F t) (hf : intersecting F) (hl : large F t)
    (hfk : CommonPoint n t) (hno : ¬∃ T, #T = 3 ∧ upper F T)
    (hd : ∀ i, delThreshold n t < delDen F t i) (hij : i ≠ j) :
    excDen F t j i ≤ secThreshold n t ∨ excDen F t i j ≤ secThreshold n t := by
  by_contra! h
  have big (x y : Fin n) (g : secThreshold n t < excDen F t x y) :
      bound n t + (n-6).choose (t-4) < #(exclusive F x y) + (n-6).choose (t-2) := by
    have e := (lt_div_iff₀ (excDen_pos_den hk hn)).mp g
    rw [secThreshold_count hk hn] at e
    exact_mod_cast (sub_lt_iff_lt_add.mp e)
  obtain ⟨c,hic,hjc,ga,gb⟩ := hfk hu hf hk hn hij (big _ _ h.1) (big _ _ h.2)
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun x => #(avoiding F x)) ⟨i,mem_univ _⟩
  let E := #(avoiding F a) - bound n t
  have he : bound n t + E = #(avoiding F a) := Nat.add_sub_of_le (hl a)
  have hE (x : Fin n) : bound n t + E ≤ #(avoiding F x) := he.le.trans (ha x (mem_univ _))
  have g := (lt_div_iff₀ (delDen_pos_den hn)).mp (hd a)
  rw [delThreshold_count hk hn,← he] at g
  have gd : 2*(n-6).choose (t-4)+(n-6).choose (t-3) < E+(n-6).choose (t-2) := by
    push_cast at g
    exact_mod_cast (show 2*((n-6).choose (t-4) : ℝ)+(n-6).choose (t-3) <
      (E:ℝ)+(n-6).choose (t-2) by linarith only [g])
  exact hno ⟨{i,j,c},by simp [hij,hic,hjc],upper_of_common_point hu hf hk hn hij hic hjc hE gd
    (big _ _ h.1) (big _ _ h.2) ga gb⟩

private theorem count_partition (F : Family n) (i j : Fin n) :
    #(exclusive F j i) + #(avoiding F i ∩ avoiding F j) = #(avoiding F i) := by
  have e : exclusive F j i = (avoiding F i).filter (fun A => j ∈ A) := by
    ext; simp [exclusive,avoiding]; tauto
  have g : avoiding F i ∩ avoiding F j = (avoiding F i).filter (fun A => j ∉ A) := by
    ext; simp [avoiding]; tauto
  rw [e,g,card_filter_add_card_filter_not]

theorem exclusive_balance (F : Family n) (i j : Fin n) (hk : 4 ≤ t) (hn : 2*t < n) :
    (t:ℝ)/(n-1)*(excDen F t j i - excDen F t i j) = delDen F t i - delDen F t j := by
  have g := count_partition F i j
  have h := count_partition F j i
  rw [inter_comm] at h
  have e : (#(exclusive F j i) : ℝ) - #(exclusive F i j) =
      (#(avoiding F i) : ℝ) - #(avoiding F j) := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact_mod_cast (show #(exclusive F j i) + #(avoiding F j) =
      #(avoiding F i) + #(exclusive F i j) by omega)
  unfold delDen excDen
  rw [← sub_div,← sub_div,e]
  have hp : 0 < (n:ℝ)-1 := by
    have g : (9:ℝ) ≤ n := by exact_mod_cast (show 9 ≤ n by omega)
    linarith
  have hd := delDen_pos_den hn
  have he := excDen_pos_den hk hn
  field_simp
  linear_combination -((#(avoiding F i):ℝ)-#(avoiding F j)) * (den_shift hk hn)

theorem exc_sum (hu : uniform F t) (i : Fin n) :
    ∑ j ∈ univ.erase i, #(exclusive F j i) = #(avoiding F i)*t := by
  calc
    _ = ∑ j ∈ univ.erase i, ∑ A ∈ avoiding F i, if j ∈ A then 1 else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      have e : exclusive F j i = (avoiding F i).filter (fun A => j ∈ A) := by
        ext; simp [exclusive,avoiding]; tauto
      simp [e]
    _ = ∑ _ ∈ avoiding F i, t := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A ha
      obtain ⟨hm,hi⟩ := mem_filter.mp ha
      have g : (univ.erase i).filter (fun j => j ∈ A) = A := by
        ext; simp; grind
      rw [← sum_filter,g]
      simp [hu A hm]
    _ = _ := by simp

theorem exists_exc_ge_del (hu : uniform F t) (hk : 4 ≤ t) (hn : 2*t < n) (i : Fin n) :
    ∃ j, i ≠ j ∧ delDen F t i ≤ excDen F t j i := by
  by_contra! h
  have ne : (univ.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; omega
  have e : ∑ j ∈ univ.erase i, (#(exclusive F j i) : ℝ) <
      ∑ _j ∈ univ.erase i, delDen F t i * ((n-2).choose (t-1)) := by
    exact sum_lt_sum_of_nonempty ne fun j hj =>
      (div_lt_iff₀ (excDen_pos_den hk hn)).mp (h j (mem_erase.mp hj).1.symm)
  rw [← Nat.cast_sum,exc_sum hu,sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at e
  apply e.ne
  unfold delDen
  have hd := delDen_pos_den hn
  field_simp
  linear_combination -(#(avoiding F i):ℝ)*(den_shift hk hn)

theorem delDen_min (F : Family n) (t : ℕ) (hn : 2*t < n) :
    ∃ i, ∀ j, delDen F t i ≤ delDen F t j := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (delDen F t) ⟨⟨0,by omega⟩,mem_univ _⟩
  exact ⟨i,fun j => hi j (mem_univ _)⟩

theorem del_threshold_limit (hk : 4 ≤ t) (hn : 2*t < n)
    (hu : uniform F t) (hf : intersecting F) (hl : large F t)
    (hfk : CommonPoint n t) (hno : ¬∃ T, #T = 3 ∧ upper F T)
    {d : ℝ} (hd : delThreshold n t < d) (hm : ∀ i, d ≤ delDen F t i) :
    d ≤ secThreshold n t := by
  obtain ⟨i,hi⟩ := delDen_min F t hn
  obtain ⟨j,hij,hj⟩ := exists_exc_ge_del hu hk hn i
  rcases section_dichotomy hk hn hu hf hl hfk hno (fun i => hd.trans_le (hm i)) hij with h | h
  · exact (hm i).trans (hj.trans h)
  have p : 0 < (t:ℝ)/(n-1) := div_pos (by exact_mod_cast (show 0 < t by omega))
    (sub_pos.mpr (by exact_mod_cast (show 1 < n by omega)))
  have g := exclusive_balance F i j hk hn
  have m := hi j
  have e : excDen F t j i ≤ excDen F t i j := by
    by_contra! h'
    linarith only [g,m,mul_pos p (sub_pos.mpr h')]
  exact (hm i).trans (hj.trans (e.trans h))

theorem deletion_cap (hk : 4 ≤ t) (hn : 2*t < n)
    (hu : uniform F t) (hf : intersecting F) (hl : large F t)
    (hfk : CommonPoint n t) (hno : ¬∃ T, #T = 3 ∧ upper F T)
    {d : ℝ} (hd : delThreshold n t < d) (hm : ∀ i, d ≤ delDen F t i) (hij : i ≠ j) :
    (excDen F t j i - delDen F t i)/(1-(t:ℝ)/(n-1)) ≤
    (secThreshold n t-d)/(1-(t:ℝ)/(n-1)) + (delDen F t i-d)/((t:ℝ)/(n-1)) := by
  let p := (t:ℝ)/(n-1)
  have g : (t:ℝ) < n-1 := by
    rw [lt_sub_iff_add_lt]
    exact_mod_cast (show t+1 < n by omega)
  have ht : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hp : 0 < p := div_pos ht (ht.trans g)
  have hq : 0 < 1-p := sub_pos.mpr ((div_lt_one (ht.trans g)).mpr g)
  have c : excDen F t j i ≤ secThreshold n t + (delDen F t i-d)/p := by
    rcases section_dichotomy hk hn hu hf hl hfk hno (fun i => hd.trans_le (hm i)) hij with h | h
    · exact h.trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hm i)) hp.le))
    rw [← sub_le_iff_le_add', le_div_iff₀ hp]
    have e : p*(excDen F t j i - excDen F t i j) = delDen F t i - delDen F t j :=
      exclusive_balance F i j hk hn
    linarith only [e,hm j,mul_le_mul_of_nonneg_left h hp.le]
  change (excDen F t j i-delDen F t i)/(1-p) ≤ (secThreshold n t-d)/(1-p)+(delDen F t i-d)/p
  rw [div_le_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne',mul_sub,mul_one,div_mul_cancel₀ _ hp.ne']
  linarith only [c]

end FranklWang
