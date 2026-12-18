module

public import Brace.Compare
public import Brace.Section
public import Brace.Estimate
public import Brace.Reduction
public import Brace.Half
public import EF.Bias
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open EF Finset Filter
namespace Brace
variable {n r : ℕ} {p : ℝ} {A : Family n}

theorem model (C : PointSet n) (hc : C.card = r + 1) (hp : 0 < p) :
    Feasible r (omissions C 1) ∧ μ p (omissions C 1) = value r p := by
  have hn := card_finset_fin_le C
  have sh : Shape r 1 1 (omissions C 1) := ⟨C,by omega,rfl⟩
  refine ⟨⟨sh.cross (by omega),?_⟩,?_⟩
  · intro i
    refine ⟨univ.erase i, mem_filter.mpr ⟨mem_univ _, ?_⟩,by simp⟩
    apply le_trans (card_le_card (t := {i}) ?_) (le_of_eq (card_singleton _))
    intro j
    simp
  rw [sh.measure hp,single, Nat.mul_one, Nat.add_comm 1 r,
    show 1 + odds p = p⁻¹ by unfold odds; field_simp; ring]
  have e : p ^ n * (p⁻¹) ^ (n - 1 - r) = p ^ (r+1) := by
    rw [inv_pow, ← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hp.ne'),← pow_add]
    congr 1
    omega
  rw [← mul_assoc,e]
  simp [S, sum_range_succ, value, odds, pow_succ]
  field_simp
  ring

theorem witness : Witness := by
  intro r n hr hn p hl _
  obtain ⟨C,_,hc⟩ := exists_subset_card_eq
    (show r+1 ≤ (univ : PointSet n).card by simpa using hn)
  exact ⟨C,hc,model C hc (lt_of_lt_of_le (by positivity) hl)⟩

theorem mass_half (A : Family n) : μ (1/2) A = A.card / (2:ℝ)^n := by
  have term (X : PointSet n) :
      (1/2:ℝ)^X.card * (1-1/2:ℝ)^(n-X.card) = 1/2^n := by
    rw [show (1-1/2:ℝ) = 1/2 by norm_num, ← pow_add,
      Nat.add_sub_of_le (card_finset_fin_le X),div_pow,one_pow]
  simp only [μ,term,sum_const,nsmul_eq_mul]
  ring

theorem half_bound (hr : 2 ≤ r) (hn : r+1 ≤ n) (h : Feasible r A) :
    μ (1/2) A ≤ value r (1/2) := by
  have hc : (2:ℝ)^(r+1) * A.card ≤ (r+2:ℝ) * 2^n := by
    exact_mod_cast half r n hr hn A h
  rw [mass_half,value,div_pow,one_pow]
  rw [pow_succ] at hc
  field_simp
  linarith

theorem two (hl : 1/(2:ℝ) ≤ p) (hu : p ≤ 1/2) (h : Feasible 2 A) :
    μ p A ≤ value 2 p := by
  have dis : Disjoint A (dual A) := by
    apply disjoint_left.mpr
    intro X hx hd
    let f : Fin 2 → PointSet n := fun i => if i = 0 then X else Xᶜ
    have hf (i) : f i ∈ A := by
      unfold f
      split
      · exact hx
      · exact mem_dual.mp hd
    obtain ⟨a,ha⟩ := card_pos.mp (h.1 f hf)
    have ha' := (mem_filter.mp ha).2
    have h0 : a ∈ X := by simpa [f] using ha' 0
    have h1 : a ∉ X := by simpa [f] using ha' 1
    exact h1 h0
  have hc := card_le_univ (A ∪ dual A)
  rw [card_union_of_disjoint dis,card_dual,Fintype.card_finset,Fintype.card_fin] at hc
  have hc' : (A.card:ℝ) + A.card ≤ 2^n := by exact_mod_cast hc
  rw [le_antisymm hu hl,mass_half,div_le_iff₀ (by positivity)]
  norm_num [value]
  linarith

theorem maximum_of_bound (h : Bound) : FiniteMaximum := by
  intro r n hr hn p hl hu
  obtain ⟨C,_,hf,he⟩ := witness r n hr hn p hl hu
  have hv : 0 ≤ value r p := by
    have hp : 0 < p := lt_of_lt_of_le (by positivity) hl
    have hq : 0 ≤ 1-p := by linarith
    rw [← he,μ]
    exact sum_nonneg fun _ _ => by positivity
  apply IsGreatest.csSup_eq
  constructor
  · exact Set.mem_insert_of_mem _ ⟨_,hf,he⟩
  · rintro m (rfl | ⟨A,ha,rfl⟩)
    · exact hv
    · exact h r n hr hn p hl hu A ha

theorem limit_of_maximum (h : FiniteMaximum) : SourceLimit := by
  intro r hr p hl hu
  apply tendsto_const_nhds.congr'
  exact (eventually_ge_atTop (r+1)).mono fun n hn => (h r n hr hn p hl hu).symm


theorem bound : Bound := by
  intro r n hr hn p hl hu A h
  rcases hr.eq_or_lt with rfl|hr
  · apply two _ hu h
    norm_num at hl ⊢
    exact hl
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hl
  obtain ⟨B,hb,up,hs,hm⟩ := reduction (by omega) (by omega) h hp hu
  apply hm.trans
  by_cases strong : ∀ X ∈ B, ∀ Y ∈ B, r ≤ (X ∩ Y).card
  · have c := compare_mass up strong hp hu (by linarith)
    have d : μ p B ≤ (p/(1/2))^r * μ (1/2) B := by
      rw [div_pow,div_mul_eq_mul_div,mul_comm (p^r),le_div_iff₀ (by positivity)]
      rwa [div_le_div_iff₀ (by positivity) (by positivity)] at c
    exact d.trans ((mul_le_mul_of_nonneg_left (half_bound (by omega) hn hb)
      (by positivity)).trans (strong_estimate hp hu r))
  push Not at strong
  obtain ⟨X,hx,Y,hy,e⟩ := strong
  have lo := pair (by omega : 2 ≤ r) (by omega) hb X hx Y hy
  have ex : ∃ X ∈ B, ∃ Y ∈ B, (X ∩ Y).card = r-1 := ⟨X,hx,Y,hy,by omega⟩
  obtain ⟨x,est⟩ := section_estimate hr hn hp hu hb up hs ex (by
    intro H inc pa
    have c := compare_mass inc pa hp (show p ≤ 1-p by linarith) (by linarith)
    rw [odds,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (pow_pos (by linarith : 0 < 1-p) 2)] at c
    rwa [mul_comm (μ p H)] at c)
  exact tight_estimate hr hl hu est

theorem finite_maximum : FiniteMaximum := maximum_of_bound bound

theorem source_limit : SourceLimit := limit_of_maximum finite_maximum

end Brace
