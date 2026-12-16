module

public import OrdinaryDiversity.MachineSteps
public import OrdinaryDiversity.LeafGrowth
public import OrdinaryDiversity.Growth

@[expose] public section

open Finset
namespace FranklWang.Replay
variable {n t : ℕ} {F : Family n}

noncomputable def displacement (F : Family n) (t : ℕ) (i : Fin n) :=
  wholeDen F t - delDen F t i

noncomputable def extension (F : Family n) (t : ℕ) (i : Fin n) :=
  wholeDen (up F (t+1)) (t+1) - wholeDen (up F t) t +
    prob n t * wholeVector (up F t) t i +
    (1-prob n (t+1)) * wholeVector (up F (t+1)) (t+1) i

noncomputable def corr (F : Family n) (t : ℕ) :=
  (1-1/(n:ℝ)) * (∑ i, displacement (up F (n/4)) (n/4) i * wholeVector (up F t) t i) /
    wholeDen (up F (n/4)) (n/4)

theorem displacement_zero (hu : uniform F t) (ht : t < n) :
    ∑ i, displacement F t i = 0 := by
  have hn : 0 < n := by omega
  have hp : 0 < ((n-1).choose t : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ n-1)
  have hq : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have e := Nat.choose_mul_succ_eq (n-1) t
  rw [Nat.sub_add_cancel hn] at e
  have e' : ((n-1).choose t : ℝ) * n = (n.choose t : ℝ) * (n-t : ℕ) := by exact_mod_cast e
  unfold displacement wholeDen delDen
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,deletion_average hu]
  rw [Nat.cast_mul]
  field_simp
  linear_combination (#F:ℝ) * e'

theorem vector_zero (hu : uniform F t) (ht : t < n) :
    ∑ i, wholeVector F t i = 0 := by
  change ∑ i, displacement F t i / prob n t = 0
  simp only [div_eq_mul_inv,← sum_mul,displacement_zero hu ht,zero_mul]

theorem extension_sum (F : Family n) (ht : t+1 < n) :
    ∑ i, extension F t i = n*(wholeDen (up F (t+1)) (t+1) - wholeDen (up F t) t) := by
  unfold extension
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,vector_zero up_uniform ht,
      vector_zero up_uniform (by omega : t < n),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem extension_nonneg (F : Family n) (i : Fin n) (hk : 0 < t) (ht : t+1 < n) :
    0 ≤ extension F t i := by
  have hn : 0 < n := by omega
  have hp : 0 < ((n-1).choose t : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ n-1)
  have hq : 0 < (n.choose (t+1) : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have hr : 0 < ((n-1).choose (t+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : t+1 ≤ n-1)
  have p : 0 < prob n t := div_pos (by exact_mod_cast hk) (by exact_mod_cast hn)
  have ins : #(avoiding (up F t) i) ≤ #(through (up F (t+1)) i) := by
    apply card_le_card_of_injOn (insert i)
    · intro A h
      obtain ⟨m,g⟩ := mem_avoiding.mp h
      obtain ⟨_,hA,B,hB,e⟩ := mem_filter.mp m
      exact mem_through.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [card_insert_of_notMem g,hA],
        B,hB,e.trans (subset_insert _ _)⟩,mem_insert_self i A⟩
    intro A h B g e
    simpa only [erase_insert (mem_avoiding.mp h).2,erase_insert (mem_avoiding.mp g).2] using
      congrArg (fun A => A.erase i) e
  have count : #(through (up F (t+1)) i) + #(avoiding (up F (t+1)) i) = #(up F (t+1)) :=
    card_filter_add_card_filter_not (fun X => i ∈ X)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq₁ : prob n (t+1) / (↑((n-1).choose t) : ℝ) = 1 / (n.choose (t+1) : ℝ) := by
    have g := Nat.add_one_mul_choose_eq (n-1) t
    rw [Nat.sub_add_cancel hn] at g
    rw [prob]
    field_simp
    rw [mul_comm]; exact_mod_cast g.symm
  have eq₂ : (1-prob n (t+1)) / (↑((n-1).choose (t+1)) : ℝ) = 1 / (n.choose (t+1) : ℝ) := by
    have e := Nat.choose_mul_succ_eq (n-1) (t+1)
    rw [Nat.sub_add_cancel hn] at e
    rw [prob,← div_self hn'.ne',← sub_div,← Nat.cast_sub ht.le]
    field_simp
    rw [mul_comm, mul_comm (n:ℝ)]; exact_mod_cast e.symm
  let z := (#(through (up F (t+1)) i) : ℝ)/(n-1).choose t
  have hz : delDen (up F t) t i ≤ z :=
    div_le_div_of_nonneg_right (by exact_mod_cast ins) hp.le
  have g : wholeDen (up F (t+1)) (t+1) = prob n (t+1)*z +
      (1-prob n (t+1))*delDen (up F (t+1)) (t+1) i := by
    unfold z wholeDen delDen
    rw [← count,Nat.cast_add]
    linear_combination -(#(through (up F (t+1)) i) : ℝ)*eq₁ - (#(avoiding (up F (t+1)) i) : ℝ)*eq₂
  unfold extension wholeVector
  rw [mul_div_cancel₀ _ p.ne']
  have p' : 0 < prob n (t+1) := div_pos (by positivity) hn'
  apply le_of_mul_le_mul_left _ p'
  rw [mul_zero,mul_add,← mul_assoc,mul_comm (prob n (t+1)) (1 - _),mul_assoc,
    mul_div_cancel₀ _ p'.ne']
  nlinarith only [g,mul_le_mul_of_nonneg_left hz p'.le]

theorem extension_identity (F : Family n) (t : ℕ) (hn : 0 < n)
    (ha : 0 < wholeDen (up F (n/4)) (n/4)) :
    ((n:ℝ)-1)*(∑ i, displacement (up F (n/4)) (n/4) i * extension F t i) =
      wholeDen (up F (n/4)) (n/4) * (t*corr F t + ((n:ℝ)-t-1)*corr F (t+1)) := by
  let w := displacement (up F (n/4)) (n/4)
  let H := fun j => wholeVector (up F j) j
  let δ := wholeDen (up F (t+1)) (t+1) - wholeDen (up F t) t
  have term (i : Fin n) : w i * extension F t i = w i*δ +
      prob n t*(w i*H t i)+(1-prob n (t+1))*(w i*H (t+1) i) := by
    unfold extension δ H
    ring
  have h0 : ∑ i, w i = 0 := displacement_zero up_uniform (by omega)
  change ((n:ℝ)-1)*(∑ i, w i * extension F t i) = _
  simp_rw [term]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,h0,zero_mul,zero_add,← mul_sum,← mul_sum]
  unfold corr w H prob
  rw [Nat.cast_add_one]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp
  ring

/-- The remaining growth assertion for a *single* rank: a spectral lower
bound on the source-to-target point correlation. -/
def CorrelationBound (F : Family n) : Prop :=
  ∀ t : ℕ, 50 ≤ n → 3*n ≤ 8*t → 2*t ≤ n → 0 < rateDen n (n/4) t →
    ∀ l : ℝ, 0 < l → l ≤ wholeDen (up F (n/4)) (n/4) → realRate n (n/4) t l ≤ corr F t

noncomputable def initialReal (n : ℕ) : ℝ := (f2 (n/4) : ℝ)/f2 (n-1)

theorem two_layer_growth (hn : 50 ≤ n) (hs : 3*n ≤ 8*t) (ht : 2*(t+1) ≤ n)
    (hl : large (up F (n/4)) (n/4)) (rate : CorrelationBound F)
    {l h : ℝ} (hlp : 0 < l) (hlo : l ≤ wholeDen (up F (n/4)) (n/4))
    (hhi : wholeDen (up F (n/4)) (n/4) ≤ h) (hh : initialReal n < h)
    (hc : 0 < rateDen n (n/4) t) (hc' : 0 < rateDen n (n/4) (t+1)) :
    (t*realRate n (n/4) t l + ((n:ℝ)-t-1)*realRate n (n/4) (t+1) l) /
        ((n:ℝ)*(n-1)*(1-initialReal n/h)) ≤
        wholeDen (up F (t+1)) (t+1) - wholeDen (up F t) t := by
  have hinit : initialReal n ≤ minDel (up F (n/4)) (n/4) := minDel_start hl (by omega) (by omega)
  have ha := hlp.trans_le hlo
  rw [mul_comm (n:ℝ) ((n:ℝ)-1)]
  refine growth_step ha (by unfold initialReal; positivity) hhi hh
    (by exact_mod_cast (show 1 < n by omega)) (Nat.cast_nonneg _) ?_
    (fun i _ => extension_nonneg F i (by omega) (by omega)) ?_ (extension_sum F (by omega))
    (extension_identity F t (by omega) ha) (rate t hn hs (by omega) hc l hlp hlo)
    (rate (t+1) hn (by omega) ht hc' l hlp hlo)
  · rw [le_sub_iff_add_le]
    exact_mod_cast (show t+1 ≤ n by omega)
  intro i _
  exact sub_le_sub_left (hinit.trans (minDel_le _ _ i)) _

theorem growth_advance (hn : 50 ≤ n) (hs : 3*n ≤ 8*t) (ht : t < n/2)
    (hl : large (up F (n/4)) (n/4)) (rate : CorrelationBound F)
    {l h : ℕ} (hlp : 0 < l) (hh : (initial n).h < h)
    (hlo : (l : ℝ) ≤ familyTicks F (n/4)) (hhi : familyTicks F (n/4) ≤ h)
    (ok : (growth n (n/4) t l h (initial n)).ok = true) :
    ((growth n (n/4) t l h (initial n)).l : ℝ) ≤ familyTicks F (t+1) - familyTicks F t := by
  have hL : Encl (initial n) (initialReal n) := Encl.ofFrac _ _
  have hL' : (initial n).ok = true := decide_eq_true (show 0 < f2 (n-1) from
    Nat.mul_pos (by omega) (by omega))
  have hcut : initialReal n < normTick h := by
    apply (hL.upper hL').trans_lt
    exact (div_lt_div_iff_of_pos_right unit_pos).mpr (by exact_mod_cast hh)
  obtain ⟨hc,hc',_⟩ := growth_den ok hL
  have ht' : 2*(t+1) ≤ n := by omega
  have g := two_layer_growth hn hs ht' hl rate
    (div_pos (Nat.cast_pos.mpr hlp) unit_pos)
    ((div_le_iff₀ unit_pos).mpr hlo) ((le_div_iff₀ unit_pos).mpr hhi) hcut hc hc'
  rw [familyTicks,familyTicks,← sub_mul]
  exact (div_le_iff₀ unit_pos).mp (((growth_real (by omega : 4 ≤ n/4) (by omega)
      ht' hL).lower ok).trans g)

end FranklWang.Replay
