module

public import Many.Latest
public import Many.Restricted

@[expose] public section

open Finset EMC
namespace EF.Tail
open Weighted
variable {n k r t b : ℕ} {G : Family n} {U Y : PointSet n} {p w δ : ℝ}

def fiber (G : Family n) (U Y : PointSet n) : Family n :=
  univ.filter fun A => (A ∩ U) ∪ Y ∈ G

theorem fiber_right (hs : Right G) (hd : Downward G) {m : ℕ} (hy : Y ⊆ (front n m)ᶜ) :
    Right (fiber G (front n m) Y) := by
  intro A ha i hi j hij hj
  have h := (mem_filter.mp ha).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_cases e : j ∈ front n m
  · have ei := mem_front.mpr (lt_trans hij (mem_front.mp e))
    have no (a) (h : a ∈ front n m) : a ∉ Y := fun f => mem_compl.mp (hy f) h
    apply hd _ (hs _ h i (mem_union_left _ (mem_inter.mpr ⟨hi,ei⟩)) j hij
      (by simp [hj,no j e]))
    intro a h
    by_cases ai : a = i
    · subst a; simp [no i ei,hij.ne] at h
    simp only [mem_insert,mem_erase,mem_inter,mem_union] at *
    tauto
  apply hd _ h
  intro a h
  simp only [mem_insert,mem_erase,mem_inter,mem_union] at *
  rcases h with ⟨(rfl|h),f⟩|h
  · contradiction
  · exact Or.inl ⟨h.2,f⟩
  · exact Or.inr h

noncomputable def loss (G : Family n) (U : PointSet n) (k : ℕ) (Y : PointSet n) :=
  1 - avg (U.powersetCard k) (ind (fiber G U Y))

theorem density (U : PointSet n) (k : ℕ) (E : Family n) :
    avg (U.powersetCard k) (ind E) = ((U.powersetCard k ∩ E).card:ℝ) / U.card.choose k := by
  simp [avg,ind]

theorem loss_nn (hk : k ≤ U.card) (G : Family n) (Y : PointSet n) : 0 ≤ loss G U k Y := by
  rw [loss,density,sub_nonneg,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hk),one_mul]
  exact_mod_cast (card_le_card inter_subset_left).trans (card_powersetCard _ _).le

def slab (U : PointSet n) (k : ℕ) := box U (U.powersetCard k) Uᶜ.powerset

theorem missing_sum (hw : 0 < w) (hk : k ≤ U.card) (G : Family n) :
    weight w (slab U k \ G) =
      (U.card.choose k*w^k)*∑ Y ∈ Uᶜ.powerset, w^Y.card*loss G U k Y := by
  let L := U.powersetCard k
  calc
    _ = ∑ Y ∈ Uᶜ.powerset, ∑ A ∈ L, if A ∪ Y ∈ G then 0 else w^A.card*w^Y.card := by
      have e : slab U k \ G = (slab U k).filter (· ∉ G) := by ext; simp
      rw [weight,e,sum_filter,← sum_product']
      apply sum_bij' (fun X _ => (X \ U,X ∩ U)) (fun p _ => p.2 ∪ p.1)
      · exact fun X h => mem_product.mpr (mem_box.mp h).symm
      · rintro ⟨V,X⟩ h
        obtain ⟨hv,hx⟩ := mem_product.mp h
        obtain ⟨a,b⟩ := join_parts (mem_powersetCard.mp hx).1 (mem_powerset.mp hv)
        exact mem_box.mpr (by simpa only [a,b] using And.intro hx hv)
      · intro X _; ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto
      · rintro ⟨V,X⟩ h
        obtain ⟨hv,hx⟩ := mem_product.mp h
        have e := join_parts (mem_powersetCard.mp hx).1 (mem_powerset.mp hv)
        exact Prod.ext e.2 e.1
      · intro X _
        have e : X ∩ U ∪ X \ U = X := by ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto
        dsimp
        rw [e,← pow_add,card_inter_add_card_sdiff,ite_not]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun Y _ => ?_
      have e (A) (ha : A ∈ L) :
          (if A ∪ Y ∈ G then 0 else w^A.card*w^Y.card) =
            (1-ind (fiber G U Y) A)*(w^k*w^Y.card) := by
        obtain ⟨s,c⟩ := mem_powersetCard.mp ha
        simp [ind,fiber,inter_eq_left.mpr s,c]; split <;> simp
      rw [sum_congr rfl e,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
      unfold loss avg L
      rw [card_powersetCard]
      have h : (0:ℝ) < U.card.choose k := by exact_mod_cast Nat.choose_pos hk
      field_simp

open Real
theorem pick (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p))
    (hk : k ≤ U.card) (hδ : 0 ≤ δ) (hl : δ ≤ 1/3)
    (he : (∑ Y ∈ Uᶜ.powerset, odds p^Y.card*loss G U k Y) = (1+odds p)^Uᶜ.card*δ) :
    ∃ b : ℕ, 0 < b ∧ b < r ∧ b*(1-p) ≤ 7/6 ∧
      ((b:ℝ)-1)*(1-p) ≤ 2*δ ∧ ∃ Y ⊆ Uᶜ, Y ∉ walk Uᶜ (r-b) b ∧
        loss G U k Y < 84/100 ∧ (b = 1 → loss G U k Y * (1-p) ≤ 2*δ) := by
  let q := 1-p
  have hq : 0 < q := sub_pos.mpr hu
  let b := ⌊2*δ/q⌋₊ + 1
  have a : ((b:ℝ)-1)*q ≤ 2*δ := by
    simp only [b,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact (le_div_iff₀ hq).mp (Nat.floor_le (by positivity))
  have c : 2*δ < b*q := (div_lt_iff₀ hq).mp (by
    simpa [b] using Nat.lt_floor_add_one (2*δ/q))
  have d : (b:ℝ)*q ≤ 7/6 := by unfold q at *; linarith
  have br : b < r := by
    exact_mod_cast lt_of_mul_lt_mul_right (show (b:ℝ)*q < r*q by unfold q at *; linarith) hq.le
  have rate : 15/4 ≤ ((r-b:ℕ):ℝ)*(1-p) := by rw [Nat.cast_sub br.le]; unfold q at *; linarith
  let v := 1-96/100*q
  have vp : 0 < v := by unfold v q; linarith
  have vb : v^b < 1 := pow_lt_one₀ vp.le (by unfold v; linarith) (by unfold b; omega)
  have bound : δ < 84/100*(1-v^b) := by
    let x := 96/100*((b:ℝ)*q)
    have h := pow_drop (d := b) (c := x) vp (by unfold v x; linarith)
    rw [exp_neg] at h
    have f : v^b*exp x ≤ 1 := by rw [← one_div] at h; exact (le_div_iff₀ (exp_pos _)).mp h
    by_cases l : 55/100 ≤ (b:ℝ)*q
    · have g := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 528/1000) 5).trans
        (exp_le_exp.mpr (show 528/1000 ≤ x by unfold x; linarith))
      norm_num [sum_range_succ,Nat.factorial] at g
      linarith only [mul_le_mul_of_nonneg_left g (pow_nonneg vp.le b),f,hl]
    · have g := (mul_le_mul_of_nonneg_left (add_one_le_exp x) (pow_nonneg vp.le b)).trans f
      have i := mul_le_mul_of_nonneg_left (le_of_not_ge l) (sub_nonneg.mpr vb.le)
      unfold x at g
      linarith
  refine ⟨b,by unfold b; omega,br,d,a,?_⟩
  let D := Uᶜ.powerset \ walk Uᶜ (r-b) b
  let M := (1+odds p)^Uᶜ.card
  have hw : 0 < odds p := div_pos hq (by linarith)
  have mp : 0 < M := by unfold M; positivity
  have l : M*(1-v^b) ≤ weight (odds p) D := by
    have g := walk_bound hw vp (long_rate hp hu rate) Uᶜ b
    have e : walk Uᶜ (r-b) b ⊆ Uᶜ.powerset := fun _ h => mem_powerset.mpr (mem_walk.mp h).1
    unfold D weight
    rw [sum_sdiff_eq_sub e]
    unfold M
    rw [← weight_power]
    rw [← weight_power] at g
    unfold weight at *
    linarith
  have ne := ne_of_pos (lt_of_lt_of_le (mul_pos mp (sub_pos.mpr vb)) l)
  obtain ⟨Y,hY,hmin⟩ := exists_min_image D (loss G U k) ne
  have yn := loss_nn hk G Y
  have i : loss G U k Y * (1-v^b) ≤ δ := by
    apply le_of_mul_le_mul_left _ mp
    rw [← mul_assoc,mul_comm M,mul_assoc]
    refine (mul_le_mul_of_nonneg_left l yn).trans ?_
    unfold M
    rw [← he,weight,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show D ⊆ Uᶜ.powerset from sdiff_subset) (fun A _ _ => mul_nonneg (pow_nonneg hw.le _) (loss_nn hk G A)))
    apply sum_le_sum
    intro A h
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin A h) (pow_nonneg hw.le A.card)
  refine ⟨Y,mem_powerset.mp (mem_sdiff.mp hY).1,(mem_sdiff.mp hY).2,
    lt_of_mul_lt_mul_right (i.trans_lt bound) (sub_nonneg.mpr vb.le),fun e => ?_⟩
  rw [e,pow_one] at i
  unfold v q at i
  linarith
end EF.Tail
