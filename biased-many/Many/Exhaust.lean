module

public import Many.Cap
public import Many.Frequency

@[expose] public section

open Finset Real
namespace EF.Weighted
variable {r n t k d : ℕ} {w : ℝ}

noncomputable def charge (r d : ℕ) : ℝ := 1-2*(d+1:ℝ)*(27/100/r)

theorem charge_pos (hr : 6 ≤ r) (hd : d ≤ r) : 0 < charge r d := by
  have h : (6:ℝ) ≤ r := by exact_mod_cast hr
  have le : (d:ℝ) ≤ r := by exact_mod_cast hd
  unfold charge
  rw [← mul_div_assoc,sub_pos,div_lt_iff₀ (by linarith)]
  linarith

theorem budget_factor (hr : 6 ≤ r) (hp : 0 < d) (hd : d ≤ r) :
    1 ≤ (4:ℝ)^d * charge r d ^ (r-d) := by
  have h : (6:ℝ) ≤ r := by exact_mod_cast hr
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hp
  have le : (d:ℝ) ≤ r := by exact_mod_cast hd
  have cp := charge_pos hr hd
  have log4 : 6/5 ≤ log 4 := by
    have b := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num) 1
    norm_num at b
    linarith
  have slack : ((d:ℝ)*(6/5)+(r-d:ℝ))*charge r d ≥ (r-d:ℝ) := by
    unfold charge
    have rp : (0:ℝ) < r := by linarith
    field_simp
    by_cases e : d = 1
    · subst d; push_cast; linarith
    have h2 : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    linarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ (r:ℝ) by positivity),
      mul_le_mul_of_nonneg_right le (show 0 ≤ (d:ℝ) by positivity),le,h]
  rw [← Real.log_le_log_iff (by norm_num) (by positivity),log_one,Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow,Nat.cast_sub hd]
  have b := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos cp) (sub_nonneg.mpr le)
  have a := mul_le_mul_of_nonneg_left log4 (Nat.cast_nonneg d)
  apply le_trans _ (add_le_add a b)
  apply le_of_mul_le_mul_right _ cp
  linarith only [slack,congrArg (fun x : ℝ => ((r:ℝ)-d)*x) (inv_mul_cancel₀ cp.ne')]

theorem row_bound {F : Family (n+1)} (hw : 0 < w) (hs : Right F) (ne : F.Nonempty)
    (hf : freq w F ≤ 27/100/r) (hcap : ThreeWise.Cap F d k) (hd : d*k < n+1) :
    weight w F * (1-d*(27/100/r)) ≤ S w (n+1) k * (1-d*z w (n+1) k) := by
  have he : deg w F (Fin.last n) ≤ 27/100/r * weight w F := by
    rw [deg_last]
    exact (div_le_iff₀ (positive hw ne)).mp hf
  have b := shadow_bound hw hs Fin.le_last hcap hd he
  rw [rel,← mul_div_assoc,div_le_iff₀ (S_pos hw _ _)] at b
  linarith

theorem base_bound {F : Family (n+1)} (hr : 6 ≤ r) (hw : 0 < w)
    (hs : Right F) (ne : F.Nonempty) (hf : freq w F ≤ 27/100/r)
    (hk : ThreeWise.Peak F (2*r) k) :
    weight w F * (46/100) ≤ S w (n+1) k*(1-2*r*z w (n+1) k) := by
  obtain ⟨X,_,he,hsp⟩ := hk.attained
  have hd := ThreeWise.sparse_rank (by omega) hsp
  rw [he] at hd
  have b := row_bound hw hs ne hf hk.cap hd
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  push_cast at b
  rw [show 1-2*r*(27/100/(r:ℝ)) = 46/100 by field_simp; ring] at b
  exact b

theorem zero_cap {F : Family (n+1)} (hr : 6 ≤ r) (hw : 0 < w) (hc : 5 ≤ 2*r*w)
    (hs : Right F) (hd : Downward F) (ne : F.Nonempty) (hf : freq w F ≤ 27/100/r)
    (hk : ThreeWise.Peak F (2*r) 0) : F ⊆ {∅} := by
  have b := base_bound hr hw hs ne hf hk
  simp [S] at b
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have lt : deg w F (Fin.last n) < w := by
    rw [deg_last]
    have h := (div_le_iff₀ (positive hw ne)).mp hf
    rw [div_mul_eq_mul_div] at h
    apply lt_of_le_of_lt h
    field_simp
    linarith
  intro X hx
  rw [mem_singleton]
  by_contra he
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have h : {Fin.last n} ∈ F := by
    have h' := hd _ hx _ (singleton_subset_iff.mpr hi)
    rcases (Fin.le_last i).eq_or_lt with e|e
    · rwa [e] at h'
    simpa using hs _ h' i (mem_singleton_self i) _ e (by simp [e.ne'])
  apply lt.not_ge
  simpa [deg,weight] using single_le_sum (f := fun A : PointSet (n+1) => w^A.card)
    (s := F.filter fun A => Fin.last n ∈ A) (fun _ _ => by positivity)
    (mem_filter.mpr ⟨h,by simp⟩)

theorem exhaust {G : Fin r → Family (n+1)} {K : Fin r → ℕ}
    (hr : 6 ≤ r) (hw : 0 < w) (hc : 5 ≤ 2*r*w)
    (hs : ∀ i, Right (G i)) (hd : ∀ i, Downward (G i)) (ne : ∀ i, (G i).Nonempty)
    (hf : ∀ i, freq w (G i) ≤ 27/100/r) (hk : ∀ i, ThreeWise.Peak (G i) (2*r) (K i))
    (hu : UnionBound (n+1-t) G) (hb : M w r (n+1) t ≤ N w G) :
    ∑ i, K i = n+1-t := by
  classical
  have rp : 0 < r := by omega
  have pr : (6:ℝ) ≤ r := by exact_mod_cast hr
  have bd (i) : 2*r*K i < n+1 := by
    obtain ⟨X,_,e,h⟩ := (hk i).attained
    rw [← e]
    exact ThreeWise.sparse_rank (by omega) h
  have wz (i) (he : K i = 0) : weight w (G i) ≤ 1 := by
    have hz := zero_cap hr hw hc (hs i) (hd i) (ne i) (hf i) (he ▸ hk i)
    simpa [weight] using mono hw hz
  choose X hx he sp using fun i => (hk i).attained
  have le := sparse_budget hs hu X hx (show r ≤ 2*r by omega) (by omega) sp
  simp_rw [he] at le
  refine le.antisymm ?_
  by_contra! low
  have size : 2*r < n+1 := by
    by_contra! small
    have hz (i) : K i = 0 := by
      by_contra! pos
      exact (bd i).not_ge (small.trans (Nat.le_mul_of_pos_right _ (by omega)))
    have one : N w G ≤ 1 := by
      simpa [N] using prod_le_prod₀ (s := univ) (fun i _ => nonneg hw (G i))
        (g := fun _ => (1:ℝ)) (fun i _ => wz i (hz i))
    have lt : 1 < score w r (n+1) t (n+1-t) := by
      simp only [score,Nat.sub_self,Nat.zero_mod,Nat.zero_div,Nat.sub_zero,pow_zero,mul_one]
      simpa [S] using one_lt_pow₀ (show 1 < 1+w by linarith)
        (show r*(n+1-t) ≠ 0 by exact Nat.mul_ne_zero rp.ne' (by omega))
    exact lt.not_ge ((below le_rfl).trans (hb.trans one))
  let d := min (n+1-t-∑ i, K i) r
  have dp : 0 < d := by unfold d; omega
  have dr : d ≤ r := min_le_right _ _
  let E := univ.filter fun i => ¬ThreeWise.Cap (G i) (2*(d+1)) (K i)
  have small : E.card ≤ d := by
    by_cases e : d = r
    · simpa [e] using card_le_univ E
    apply exception_count rp hs hu (K := K) _ _ E
    · intro i hi
      have b := (mem_filter.mp hi).2
      unfold ThreeWise.Cap at b
      push Not at b
      obtain ⟨Y,hY,hsp,hgt⟩ := b
      exact ⟨Y,hY,hsp,hgt⟩
    · exact fun i => ⟨X i,hx i,sp i,he i⟩
    · unfold d at *
      omega
  obtain ⟨D,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ E) small (by simpa)
  let A := fun i => K i + if i ∈ D then 1 else 0
  have limit : ∑ i, A i ≤ n+1-t := by
    unfold A
    rw [sum_add_distrib,← sum_filter]
    simp [eq]
    unfold d
    omega
  let c := fun i => if i ∈ D then (4:ℝ) else charge r d
  have gain (i) (hi : i ∈ D) : weight w (G i) * c i < S w (n+1) (A i) := by
    simp only [c,A,if_pos hi,mul_comm _ (4:ℝ)]
    by_cases h : K i = 0
    · rw [h]
      have hn : 2*(r:ℝ) < ↑(n+1) := by exact_mod_cast size
      have hl : 5 < ↑(n+1)*w := hc.trans_lt (mul_lt_mul_of_pos_right hn hw)
      linarith only [wz i h,zero_gain hl]
    exact designated_gain pr hw hc (by omega) (bd i)
      (base_bound hr hw (hs i) (ne i) (hf i) (hk i))
  have rest (i) (_ : i ∈ univ) : weight w (G i) * c i ≤ S w (n+1) (A i) := by
    by_cases hi : i ∈ D
    · exact (gain i hi).le
    have cap : ThreeWise.Cap (G i) (2*(d+1)) (K i) :=
      by_contra fun h => hi (sub (mem_filter.mpr ⟨mem_univ _,h⟩))
    have dl : d < r := by
      by_contra! he'
      have hD := eq_of_subset_of_card_le (subset_univ D) (by simp [eq,he'])
      simp [hD] at hi
    have h := row_bound hw (hs i) (ne i) (hf i) cap
      ((Nat.mul_le_mul_right (K i) (by omega : 2*(d+1) ≤ 2*r)).trans_lt (bd i))
    simp only [c,A,if_neg hi,Nat.add_zero,charge]
    push_cast at h
    exact h.trans (mul_le_of_le_one_right (S_pos hw _ _).le
      (sub_le_self _ (mul_nonneg (by positivity) (z_nonneg hw _ _))))
  have lower : 1 ≤ ∏ i, c i := by
    unfold c
    rw [prod_ite,prod_const,prod_const,show univ.filter (fun i => i ∉ D) = univ \ D by ext; simp,
      card_sdiff_of_subset (subset_univ D)]
    simpa [eq] using budget_factor hr dp dr
  have pos (i) (_ : i ∈ univ) : 0 < weight w (G i)*c i := by
    apply mul_pos (positive hw (ne i))
    unfold c
    split
    · norm_num
    exact charge_pos hr dr
  obtain ⟨i,hi⟩ := card_pos.mp (eq.symm ▸ dp : 0 < D.card)
  have lt := prod_lt_prod₀ pos rest ⟨i,mem_univ _,gain i hi⟩
  rw [prod_mul_distrib] at lt
  exact lt.not_ge ((balls_dom hw rp limit).trans (hb.trans
    (le_mul_of_one_le_right (prod_nonneg fun i _ => nonneg hw _) lower)))
end EF.Weighted
