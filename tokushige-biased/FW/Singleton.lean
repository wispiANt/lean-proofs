module

public import FW.Step
public import FW.Pair
public import FW.Reverse

@[expose] public section

/-! The strict singleton branch and the two-family averaging estimate. -/
namespace FW
open Finset Cells
noncomputable section
variable {n : ℕ} {F : Fin 3 → Family n}

theorem mass_le_one (F : Family n) : mass Q F ≤ 1 := by
  have he : F ⊆ star ∅ := by intro X _; simp [star]
  simpa [mass_star] using mass_mono Q_pos Q_lt_one he

theorem normalized_total {b : ℝ} (x : Vector3) (h : ∀ i, 0 ≤ x i) :
    total b x = (∑ i, (x i)^b)/(P^2)^b := by
  unfold total normPow
  rw [div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => by rw [← div_eq_mul_inv, Real.div_rpow (h i) (sq_nonneg P)]

theorem half_bound {m : ℕ} {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (h : x+y ≤ val m) :
    x^b+y^b ≤ 2*val (up m 2)^b := by
  have he : (1/2:ℝ)*x+1/2*y ≤ val (up m 2) := by
    have hs := S_pos
    have hm : (m:ℝ) ≤ (up m 2:ℝ)*2 := by exact_mod_cast ceil_mul m (by decide : 0 < 2)
    unfold Cells.val at *
    rw [le_div_iff₀ hs] at h ⊢
    linarith
  have hc := (Real.concaveOn_rpow hb hb').2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  linarith only [hc,Real.rpow_le_rpow (by positivity) he hb]

theorem partner_pair (hc : UnionBound (n-2) F) (hne : ∀ i, (F i).Nonempty)
    {i j : Fin 3} (h : i ≠ j) : PairBound (F i) (F j) := by
  intro X hx Y hy
  choose Z hz using hne
  let W := fun l => if l=i then X else if l=j then Y else Z l
  have hw : ∀ l, W l ∈ F l := by
    intro l
    unfold W
    split
    · subst l; exact hx
    split
    · subst l; exact hy
    exact hz l
  apply le_trans _ (hc W hw)
  apply card_le_card
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [W] using ha⟩
  exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [W,h.symm] using ha⟩

theorem singleton_sum {F : Fin 3 → Family (n+1)} (hn : 5 ≤ n)
    (hc : UnionBound (n+1-2) F) (hne : ∀ i, (F i).Nonempty) (hr : ∀ i, Right (F i))
    {j : Fin 3} (hj : ¬(present (F j)).Nonempty) :
    total (e (n+1)) (fun i => mass Q (F i)) < 3 := by
  have hf : F j = {∅} := by
    have aux (X) (hx : X ∈ F j) : X = ∅ := by
      have hl : ∀ Y ∈ F j, Fin.last n ∉ Y := by
        intro Y hy h
        obtain ⟨Z,rfl|rfl⟩ := split_set Y
        · exact last_out _ h
        exact hj ⟨Z,mem_present.mpr hy⟩
      apply eq_empty_of_forall_notMem
      intro i hi
      have ht := lt_of_le_of_ne (Fin.le_last i) (by rintro rfl; exact hl _ hx hi)
      exact hl _ (hr j _ hx _ hi _ ht (hl _ hx)) (mem_insert_self _ _)
    obtain ⟨X,hx⟩ := hne j
    ext Y
    rw [mem_singleton]
    exact ⟨aux Y,fun h => by rw [h,← aux X hx]; exact hx⟩
  let d := min (n+1) 28
  have hd : 0 < d := by unfold d; omega
  obtain ⟨r,t,h⟩ := certified n hn
  have dom := domain h
  obtain ⟨hb,_,_⟩ := dom.ex.properties
  have hu := (dom.ex.properties.2.1.trans dom.ex.le)
  have hsmall : mass Q (F j) ≤ val (w d 0) := by
    rw [hf]
    simp only [mass,sum_singleton,card_empty,pow_zero,one_mul,Nat.sub_zero,Q_add]
    have h0 : P^d ≤ val (w d 0) := by
      simpa [wt] using weight_bound (k := 0) hd (by omega)
    exact (pow_le_pow_of_le_one P_pos.le P_lt_one.le (min_le_left _ _)).trans h0
  have hpair (i k : Fin 3) (hik : i ≠ k) :
      mass Q (F i)+mass Q (F k) ≤ val (pairLimit d) := by
    unfold pairLimit
    split
    · rw [show 2*S = S+S by omega,val_add,val_S]
      linarith [mass_le_one (F i),mass_le_one (F k)]
    · have he : d = n+1 := by unfold d at *; omega
      rw [he]
      exact pair_total (partner_pair hc hne hik) (by omega) (hne i) (hne k)
  have haux (i k : Fin 3) (hik : i ≠ k) :
      mass Q (F j)^e (n+1) + (mass Q (F i)^e (n+1)+mass Q (F k)^e (n+1)) <
      3*(P^2)^e (n+1) :=
    lt_of_le_of_lt (add_le_add
      (Real.rpow_le_rpow (mass_nonneg Q_pos.le Q_lt_one.le _) hsmall hb.le)
      (half_bound (mass_nonneg Q_pos.le Q_lt_one.le _) (mass_nonneg Q_pos.le Q_lt_one.le _)
        hb.le hu (hpair i k hik))) dom.singleton
  have hp := P_pos
  rw [normalized_total _ (fun _ => mass_nonneg Q_pos.le Q_lt_one.le _),
    div_lt_iff₀ (by positivity),Fin.sum_univ_three]
  fin_cases j
  · simpa [add_assoc] using haux 1 2 (by decide)
  · have ht := haux 0 2 (by decide)
    change mass Q (F 1)^e (n+1) + _ < _ at ht
    linarith only [ht]
  · simpa [add_assoc,add_comm,add_left_comm] using haux 0 1 (by decide)

end
end FW
