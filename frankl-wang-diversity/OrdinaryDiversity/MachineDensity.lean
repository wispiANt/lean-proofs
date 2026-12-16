module

public import OrdinaryDiversity.Machine
public import OrdinaryDiversity.Density
public import OrdinaryDiversity.Reduction

@[expose] public section

open Finset
namespace FranklWang
variable {n t : ℕ} {F : Family n}

noncomputable def wholeDen (F : Family n) (t : ℕ) : ℝ :=
  (#F : ℝ) / n.choose t
noncomputable def minDel (F : Family n) (t : ℕ) : ℝ :=
  if hn : 0 < n then univ.inf' ⟨⟨0,hn⟩,mem_univ _⟩ (delDen F t) else 0

theorem minDel_le (F : Family n) (t : ℕ) (i : Fin n) :
    minDel F t ≤ delDen F t i := by
  rw [minDel,dite_eq_left (show 0 < n from i.pos)]
  exact inf'_le _ (mem_univ i)

theorem minDel_attained (F : Family n) (t : ℕ) (hn : 0 < n) :
    ∃ i, minDel F t = delDen F t i := by
  rw [minDel,dite_eq_left hn]
  obtain ⟨i,_,h⟩ := exists_mem_eq_inf' (s := univ) ⟨⟨0,hn⟩,mem_univ _⟩ (delDen F t)
  exact ⟨i,h⟩

theorem wholeDen_bound (hu : uniform F t) : wholeDen F t ≤ 1 := by
  have sub : F ⊆ powersetCard t univ := fun A h =>
    mem_powersetCard.mpr ⟨subset_univ _, hu A h⟩
  have g := card_le_card sub
  rw [card_powersetCard,card_univ,Fintype.card_fin] at g
  exact div_le_one_of_le₀ (by exact_mod_cast g) (Nat.cast_nonneg _)

theorem minDel_le_whole (hu : uniform F t) (ht : t < n) : minDel F t ≤ wholeDen F t := by
  have hn : 0 < n := by omega
  obtain ⟨i,hi⟩ := minDel_attained F t hn
  have hn' : 0 < ((n-1).choose t : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ n-1)
  have hn'' : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have h : n * #(avoiding F i) ≤ #F*(n-t) := by
    rw [← deletion_average hu]
    have le : ∀ j : Fin n, #(avoiding F i) ≤ #(avoiding F j) := by
      intro j
      have p := minDel_le F t j
      rw [hi] at p
      exact_mod_cast (div_le_div_iff_of_pos_right hn').mp p
    simpa using sum_le_sum (s := univ) (fun j _ => le j)
  rw [hi,delDen,wholeDen,div_le_div_iff₀ hn' hn'']
  have e := Nat.choose_mul_succ_eq (n-1) t
  rw [Nat.sub_add_cancel hn] at e
  have e' : #(avoiding F i)*n.choose t ≤ #F*(n-1).choose t := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.mul_assoc #F,e,mul_comm _ n,← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans_eq (by ac_rfl)
  exact_mod_cast e'

theorem layer_density_mono (F : Family n) (U : Finset (Fin n)) (ht : t < #U) :
    (#(layer F t U) : ℝ)/(#U).choose t ≤
    (#(layer F (t+1) U) : ℝ)/(#U).choose (t+1) := by
  have h : 0 < ((#U).choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have h' : 0 < ((#U).choose (t+1) : ℝ) := by exact_mod_cast Nat.choose_pos ht
  rw [div_le_div_iff₀ h h']
  have c : #(layer F t U)*(#U).choose (t+1) ≤ #(layer F (t+1) U)*(#U).choose t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
    rw [Nat.mul_assoc,Nat.choose_succ_right_eq,mul_comm ((#U).choose t),← Nat.mul_assoc,
      Nat.mul_right_comm #(layer F (t+1) U)]
    exact Nat.mul_le_mul_right _ (layer_monotone _)
  exact_mod_cast c

theorem wholeDen_mono (F : Family n) (ht : t < n) :
    wholeDen (up F t) t ≤ wholeDen (up F (t+1)) (t+1) := by
  simpa [layer,wholeDen] using layer_density_mono F univ (t := t) (by simpa)

theorem delDen_mono (F : Family n) (i : Fin n) (ht : t < n-1) :
    delDen (up F t) t i ≤ delDen (up F (t+1)) (t+1) i := by
  simpa [layer_delete,delDen] using
    layer_density_mono F (univ.erase i) (t := t) (by simpa)

theorem minDel_mono (F : Family n) (ht : t < n-1) :
    minDel (up F t) t ≤ minDel (up F (t+1)) (t+1) := by
  obtain ⟨i,h⟩ := minDel_attained (up F (t+1)) (t+1) (by omega)
  rw [h]
  exact (minDel_le _ _ _).trans (delDen_mono _ _ ht)

theorem minDel_start (hl : large F t) (ht : 2 ≤ t) (hn : t < n) :
    (Replay.f2 t : ℝ)/Replay.f2 (n-1) ≤ minDel F t := by
  obtain ⟨i,h⟩ := minDel_attained F t (by omega)
  rw [h,delDen,div_le_div_iff₀ (by exact_mod_cast (show 0 < Replay.f2 (n-1) from
      Nat.mul_pos (by omega) (by omega)))
    (by exact_mod_cast Nat.choose_pos (by omega : t ≤ n-1))]
  have e : Replay.f2 t * (n-1).choose t = bound n t * Replay.f2 (n-1) := by
    have g := Nat.add_one_mul_choose_eq (n-2) (t-1)
    have k := Nat.add_one_mul_choose_eq (n-3) (t-2)
    rw [show n-2+1=n-1 by omega,show t-1+1=t by omega] at g
    rw [show n-3+1=n-2 by omega,show t-2+1=t-1 by omega] at k
    unfold bound Replay.f2
    rw [show n-1-1=n-2 by omega]
    calc
      _ = ((n-1).choose t * t)*(t-1) := by ac_rfl
      _ = (n-1)*((n-2).choose (t-1)*(t-1)) := by rw [← g,mul_assoc]
      _ = _ := by rw [← k]; ac_rfl
  exact_mod_cast e.le.trans (Nat.mul_le_mul_right _ (hl i))

theorem wholeDen_ekr (hf : intersecting F) (ht : 0 < t) (hn : 2*t ≤ n) :
    wholeDen (up F t) t * n ≤ t := by
  rw [wholeDen,div_mul_eq_mul_div,div_le_iff₀
    (by exact_mod_cast Nat.choose_pos (by omega : t ≤ n)), mul_comm (t : ℝ)]
  exact_mod_cast ekr_limit hf ht hn

theorem wholeDen_complement (hf : intersecting F) (ht : t ≤ n) :
    wholeDen (up F (n-t)) (n-t) + wholeDen (up F t) t ≤ 1 := by
  rw [wholeDen,wholeDen,Nat.choose_symm ht,← add_div,add_comm]
  exact div_le_one_of_le₀ (by exact_mod_cast complement_limit hf ht) (Nat.cast_nonneg _)

namespace Replay

noncomputable def deletionTicks (F : Family n) (t : ℕ) : ℝ := minDel (up F t) t * S
noncomputable def familyTicks (F : Family n) (t : ℕ) : ℝ := wholeDen (up F t) t * S

theorem trajectory_of_family (hn : 16 ≤ n) (hu : uniform F (n/4)) (hf : intersecting F)
    (hl : large F (n/4)) : Trajectory n (deletionTicks F) (familyTicks F) := by
  have hS := Nat.cast_nonneg (α := ℝ) S
  constructor
  · have init := minDel_start (large_up hu (by omega) le_rfl (by omega) hl (by omega))
      (by omega) (by omega)
    have he : 0 < f2 (n-1) := Nat.mul_pos (by omega) (by omega)
    have h := (frac_holds (f2 (n/4)) (f2 (n-1)) (decide_eq_true he)).1
    rw [← div_mul_eq_mul_div] at h
    exact h.trans (mul_le_mul_of_nonneg_right init hS)
  · exact mul_le_of_le_one_left hS (wholeDen_bound up_uniform)
  · intro t _ ht
    exact mul_le_mul_of_nonneg_right (minDel_le_whole up_uniform (by omega)) hS
  · intro t _ ht
    exact mul_le_mul_of_nonneg_right (wholeDen_mono _ (by omega)) hS
  · intro t hs ht
    rw [familyTicks,mul_right_comm,mul_comm (S:ℝ)]
    exact mul_le_mul_of_nonneg_right (wholeDen_ekr hf (by omega) ht) hS
  · intro ho
    have h := wholeDen_complement (t := n/2) hf (by omega)
    rw [show n-n/2=n/2+1 by omega] at h
    rw [familyTicks,familyTicks,← add_mul]
    exact mul_le_of_le_one_left hS h

theorem finite_middle (hn : 16 ≤ n) (hn' : n < 200)
    (step : ∀ G : Family n, uniform G (n/4) → intersecting G → large G (n/4) →
      (∀ t, n/4 ≤ t → 2*t < n → ¬∃ T, #T = 3 ∧ upper (up G t) T) →
      Advances n (deletionTicks G) (familyTicks G)) : middleAssertion n := by
  intro G hu hf hl
  by_contra h
  apply machine_contradiction hn hn' (trajectory_of_family hn hu hf hl)
  apply step G hu hf hl
  rintro t hs ht ⟨T,hT,hg⟩
  exact h ⟨t,T,hs,by omega,hT,hg⟩

end Replay
end FranklWang
