module

public import Joined.Tree.RepartitionPositionStep
public import Joined.Tree.RepartitionProductIterate

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Average one more split of the positional path. The initial
observable is evaluated on the same original pair of orders. -/
noncomputable def repartitionPathAverage {m N k l : ℕ}
    (start : RowPair m N) (fresh : ℕ → RowPair m N) :
    ℕ → (RowPair m N → ℝ) → ℝ
  | 0, f => f start
  | j+1, f =>
    letI : CharZero ℝ := Last.Lev.averagingCharZero
    repartitionPathAverage (k := k) (l := l) start fresh j (fun X =>
      𝔼 U ∈ (X.1 ∪ (fresh j).1).powersetCard k, 𝔼 V ∈ (X.2 ∪ (fresh j).2).powersetCard l, f (U,V))

private theorem repartition_path_average_mono {m N k l : ℕ}
    (start : RowPair m N) (fresh : ℕ → RowPair m N) (used : ℕ → RowPair m N)
    (hstart₁ : start.1 ∈ (used 0).1.powersetCard k) (hstart₂ : start.2 ∈ (used 0).2.powersetCard l)
    (hstep : ∀ j, (used (j+1)).1 = (used j).1 ∪ (fresh j).1 ∧
      (used (j+1)).2 = (used j).2 ∪ (fresh j).2)
    (j : ℕ) (f g : RowPair m N → ℝ)
    (hfg : ∀ X, X.1 ∈ (used j).1.powersetCard k → X.2 ∈ (used j).2.powersetCard l → f X ≤ g X) :
    repartitionPathAverage (k := k) (l := l) start fresh j f ≤
      repartitionPathAverage (k := k) (l := l) start fresh j g := by
  induction j generalizing f g with
  | zero => exact hfg start hstart₁ hstart₂
  | succ j ih =>
    rw [repartitionPathAverage,repartitionPathAverage]
    refine ih _ _ fun X hX hY => ?_
    have h₁ : X.1 ∪ (fresh j).1 ⊆ (used (j+1)).1 := by
      rw [(hstep j).1]
      exact union_subset_union (mem_powersetCard.mp hX).1 Subset.rfl
    have h₂ : X.2 ∪ (fresh j).2 ⊆ (used (j+1)).2 := by
      rw [(hstep j).2]
      exact union_subset_union (mem_powersetCard.mp hY).1 Subset.rfl
    exact expect_le_expect fun U hU => expect_le_expect fun V hV =>
      hfg (U,V) (powersetCard_mono h₁ hU) (powersetCard_mono h₂ hV)

private theorem repartition_path_average_add_const {m N k l : ℕ}
    (start : RowPair m N) (fresh : ℕ → RowPair m N) (used : ℕ → RowPair m N)
    (hstart₁ : start.1 ∈ (used 0).1.powersetCard k) (hstart₂ : start.2 ∈ (used 0).2.powersetCard l)
    (hstep : ∀ j, (used (j+1)).1 = (used j).1 ∪ (fresh j).1 ∧
      (used (j+1)).2 = (used j).2 ∪ (fresh j).2)
    (j : ℕ) (f : RowPair m N → ℝ) (δ : ℝ) :
    repartitionPathAverage (k := k) (l := l) start fresh j (fun X => f X+δ) =
      repartitionPathAverage (k := k) (l := l) start fresh j f+δ := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [repartitionPathAverage,repartitionPathAverage,← ih]
    apply le_antisymm <;> apply repartition_path_average_mono start fresh used hstart₁ hstart₂ hstep j
    all_goals
      intro X hX hY
      have hne₁ : ((X.1∪(fresh j).1).powersetCard k).Nonempty :=
        ⟨X.1,mem_powersetCard.mpr ⟨subset_union_left,(mem_powersetCard.mp hX).2⟩⟩
      have hne₂ : ((X.2∪(fresh j).2).powersetCard l).Nonempty :=
        ⟨X.2,mem_powersetCard.mpr ⟨subset_union_left,(mem_powersetCard.mp hY).2⟩⟩
      simp_rw [expect_add_distrib,expect_const hne₁,expect_const hne₂]
      exact le_rfl

/-- Conditional transitions along a fixed descendant path can be
replaced by the unrestricted reference with the sum of their errors.
Each one-stage estimate is used inside the actual positional law. -/
theorem repartition_positional_path_telescope {m N k l : ℕ}
    (start : RowPair m N) (fresh : ℕ → RowPair m N) (used : ℕ → RowPair m N)
    (hstart₁ : start.1 ∈ (used 0).1.powersetCard k) (hstart₂ : start.2 ∈ (used 0).2.powersetCard l)
    (hstep : ∀ j, (used (j+1)).1 = (used j).1 ∪ (fresh j).1 ∧
      (used (j+1)).2 = (used j).2 ∪ (fresh j).2)
    (d : ℕ) (ε : ℕ → ℝ) (E : ℕ → RowPair m N → ℝ)
    (hE : ∀ j ∈ range d, ∀ X, X.1 ∈ (used j).1.powersetCard k → X.2 ∈ (used j).2.powersetCard l →
      |(𝔼 U ∈ (X.1 ∪ (fresh j).1).powersetCard k, 𝔼 V ∈ (X.2 ∪ (fresh j).2).powersetCard l,
          E (j+1) (U,V))-E j X| ≤ ε j) :
    |repartitionPathAverage (k := k) (l := l) start fresh d (E d)-E 0 start| ≤ ∑ j ∈ range d, ε j := by
  let M j := repartitionPathAverage (k := k) (l := l) start fresh j (E j)
  have hM (j : ℕ) (hj : j ∈ range d) : |M (j+1)-M j| ≤ ε j := by
    apply abs_le.mpr
    have h₁ := repartition_path_average_mono start fresh used hstart₁ hstart₂ hstep j
      (fun X => E j X-ε j) (fun X => 𝔼 U ∈ (X.1∪(fresh j).1).powersetCard k,
        𝔼 V ∈ (X.2∪(fresh j).2).powersetCard l, E (j+1) (U,V))
      (fun X hX hY => by have h := (abs_le.mp (hE j hj X hX hY)).1; linarith only [h])
    have h₂ := repartition_path_average_mono start fresh used hstart₁ hstart₂ hstep j
      (fun X => 𝔼 U ∈ (X.1∪(fresh j).1).powersetCard k, 𝔼 V ∈ (X.2∪(fresh j).2).powersetCard l, E (j+1) (U,V))
      (fun X => E j X+ε j)
      (fun X hX hY => by have h := (abs_le.mp (hE j hj X hX hY)).2; linarith only [h])
    simp only [sub_eq_add_neg] at h₁
    rw [repartition_path_average_add_const start fresh used hstart₁ hstart₂ hstep] at h₁ h₂
    change M j + -ε j ≤ M (j+1) at h₁
    change M (j+1) ≤ M j + ε j at h₂
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hTel (k : ℕ) (hk : k ≤ d) : |M k-M 0| ≤ ∑ j ∈ range k, ε j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,show M (k+1)-M 0 = (M (k+1)-M k)+(M k-M 0) by ring]
      exact (abs_add_le ..).trans ((add_le_add (hM k (mem_range.mpr hk)) (ih (by omega))).trans_eq (add_comm ..))
  exact hTel d le_rfl

private theorem repartition_order_split {m N k l : ℕ} (X P : RowPair m N)
    (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin N)) (f : Row m → Row N → ℝ) :
    (𝔼 U ∈ (X.1∪P.1).powersetCard k, 𝔼 V ∈ (X.2∪P.2).powersetCard l, f (π • U) (ρ • V)) =
      𝔼 U ∈ ((π • X.1)∪(π • P.1)).powersetCard k,
      𝔼 V ∈ ((ρ • X.2)∪(ρ • P.2)).powersetCard l, f U V := by
  have hmap {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Row n) : π • S = S.map π.toEmbedding := by
    rw [← image_smul,map_eq_image]
    rfl
  simp only [hmap,← map_union,powersetCard_map,expect_eq_sum_div_card,card_map,sum_map]
  rfl

set_option maxHeartbeats 1100000 in
/-- A fixed descendant of the original row has the product spectral
kernel up to the sum of the actual fresh-position exclusion errors.
Both original row inventories are kept disjoint from every fresh
pair throughout the path. -/
theorem actual_repartition_positional_path {m N k l : ℕ}
    (start : RowPair m N) (fresh used : ℕ → RowPair m N)
    (hused : used 0 = start) (hstart₁ : start.1.card = k) (hstart₂ : start.2.card = l)
    (hstep : ∀ j, (used (j+1)).1 = (used j).1 ∪ (fresh j).1 ∧
      (used (j+1)).2 = (used j).2 ∪ (fresh j).2)
    (d : ℕ) (hk : 0 < k) (hl : 0 < l) (hm : (d+3)*k ≤ m) (hN : (d+3)*l ≤ N)
    (hfresh : ∀ j ∈ range d, (fresh j).1 ∈ ((used j).1)ᶜ.powersetCard k ∧
      (fresh j).2 ∈ ((used j).2)ᶜ.powersetCard l)
    (f g : Row m → Row N → ℝ)
    (hf : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |f X Y| ≤ 1)
    (hg : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |g X Y| ≤ 1) :
    let first (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin N)) := f (π • start.1) (ρ • start.2)
    let K := repartitionProductPower (univ : Row m) (univ : Row N) k l
    let Test (X : RowPair m N) :=
      𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), first π ρ*g (π • X.1) (ρ • X.2)
    |repartitionPathAverage (k := k) (l := l) start fresh d Test -
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), first π ρ*
        K d g (π • start.1) (ρ • start.2))| ≤
      ∑ j ∈ range d, Real.sqrt (2*(((j*k : ℕ) : ℝ)/(m-k-k : ℕ)*((k : ℝ)/(m-k-j*k : ℕ))+
        (((j*l : ℕ) : ℝ)/(N-l-l : ℕ))*((l : ℝ)/(N-l-j*l : ℕ)))) := by
  intro first K Test
  let E (j : ℕ) (X : RowPair m N) :=
    𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), first π ρ*
      K (d-j) g (π • X.1) (ρ • X.2)
  let ε (j : ℕ) := Real.sqrt (2*(((j*k : ℕ) : ℝ)/(m-k-k : ℕ)*((k : ℝ)/(m-k-j*k : ℕ))+
    (((j*l : ℕ) : ℝ)/(N-l-l : ℕ))*((l : ℝ)/(N-l-j*l : ℕ))))
  have hstartI : start.1 ∈ (used 0).1.powersetCard k := mem_powersetCard.mpr ⟨by rw [hused],hstart₁⟩
  have hstartO : start.2 ∈ (used 0).2.powersetCard l := mem_powersetCard.mpr ⟨by rw [hused],hstart₂⟩
  have hkeep (j : ℕ) : start.1 ⊆ (used j).1 ∧ start.2 ⊆ (used j).2 := by
    induction j with
    | zero => simp [hused]
    | succ j ih => exact ⟨ih.1.trans ((hstep j).1 ▸ subset_union_left),ih.2.trans ((hstep j).2 ▸ subset_union_left)⟩
  have hcount (j : ℕ) (hj : j ≤ d) : (used j).1.card = (j+1)*k ∧ (used j).2.card = (j+1)*l := by
    induction j with
    | zero => simpa only [hused,zero_add,one_mul] using And.intro hstart₁ hstart₂
    | succ j ih =>
      obtain ⟨hI,hO⟩ := ih (by omega)
      have hf := hfresh j (mem_range.mpr (by omega))
      have hdis₁ : Disjoint (used j).1 (fresh j).1 := disjoint_left.mpr fun _ hx hy =>
        mem_compl.mp ((mem_powersetCard.mp hf.1).1 hy) hx
      have hdis₂ : Disjoint (used j).2 (fresh j).2 := disjoint_left.mpr fun _ hx hy =>
        mem_compl.mp ((mem_powersetCard.mp hf.2).1 hy) hx
      rw [(hstep j).1,(hstep j).2,card_union_of_disjoint hdis₁,card_union_of_disjoint hdis₂,
        hI,hO,(mem_powersetCard.mp hf.1).2,(mem_powersetCard.mp hf.2).2]
      simp only [Nat.succ_eq_add_one,Nat.add_mul,one_mul,and_self]
  have hpow (p : ℕ) (X : Row m) (hX : X ∈ slice m k) (Y : Row N) (hY : Y ∈ slice N l) :
      |K p g X Y| ≤ 1 := repartition_product_power_bounded _ _ k l p g
    (by simp only [card_univ,Fintype.card_fin]; nlinarith only [hm,Nat.zero_le (d*k)])
    (by simp only [card_univ,Fintype.card_fin]; nlinarith only [hN,Nat.zero_le (d*l)]) hg X hX Y hY
  have hE (j : ℕ) (hj : j ∈ range d) (X : RowPair m N)
      (hX : X.1 ∈ (used j).1.powersetCard k) (hY : X.2 ∈ (used j).2.powersetCard l) :
      |(𝔼 U ∈ (X.1 ∪ (fresh j).1).powersetCard k, 𝔼 V ∈ (X.2 ∪ (fresh j).2).powersetCard l,
          E (j+1) (U,V))-E j X| ≤ ε j := by
    let F := K (d-(j+1)) g
    let U := (used j).1 \ X.1
    let V := (used j).2 \ X.2
    have hj' := mem_range.mp hj
    have hXU : X.1∪U = (used j).1 := by
      exact union_sdiff_of_subset (mem_powersetCard.mp hX).1
    have hYV : X.2∪V = (used j).2 := by
      exact union_sdiff_of_subset (mem_powersetCard.mp hY).1
    have hU : U ∈ X.1ᶜ.powersetCard (j*k) := by
      refine mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,?_⟩
      rw [card_sdiff_of_subset (mem_powersetCard.mp hX).1,(hcount j hj'.le).1,(mem_powersetCard.mp hX).2,
        Nat.add_mul,one_mul,Nat.add_sub_cancel]
    have hV : V ∈ X.2ᶜ.powersetCard (j*l) := by
      refine mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,?_⟩
      rw [card_sdiff_of_subset (mem_powersetCard.mp hY).1,(hcount j hj'.le).2,(mem_powersetCard.mp hY).2,
        Nat.add_mul,one_mul,Nat.add_sub_cancel]
    have hfit₁ : (j+2)*k+k ≤ m := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ (by omega : j+2+1 ≤ d+3)).trans hm
    have hfit₂ : (j+2)*l+l ≤ N := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ (by omega : j+2+1 ≤ d+3)).trans hN
    simp only [Nat.add_mul] at hfit₁ hfit₂
    have hF₁ (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin N)) : |first π ρ| ≤ 1 :=
      hf _ (mem_powersetCard.mpr ⟨subset_univ _,(Finset.card_smul_finset ..).trans hstart₁⟩)
        _ (mem_powersetCard.mpr ⟨subset_univ _,(Finset.card_smul_finset ..).trans hstart₂⟩)
    have hRef : K 1 F = K (d-j) g := by
      have hi := repartition_product_power_iterate (univ : Row m) (univ : Row N) k l (d-(j+1)) g
      have hs := repartition_product_power_iterate (univ : Row m) (univ : Row N) k l (d-j) g
      rw [show d-j = d-(j+1)+1 by omega,Function.iterate_succ_apply'] at hs
      exact (congrArg (K 1) hi.symm).trans (by simpa only [show d-(j+1)+1 = d-j by omega] using hs)
    have hcur := fresh_position_repartition_error X.1 U (fresh j).1 X.2 V (fresh j).2
      (mem_powersetCard.mp hX).2 (mem_powersetCard.mp hY).2 hU hV
      (hXU.symm ▸ (hfresh j hj).1) (hYV.symm ▸ (hfresh j hj).2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      first hF₁
      (fun π η ρ hη => by
        dsimp only [first]
        rw [exposed_perm_finset π η (hXU.symm ▸ (hkeep j).1) hη])
      (fun π ρ η hη => by
        dsimp only [first]
        rw [exposed_perm_finset ρ η (hYV.symm ▸ (hkeep j).2) hη])
      F (fun U hU V hV => hpow _ U hU V hV)
    dsimp only at hcur
    have hex : (𝔼 U ∈ (X.1 ∪ (fresh j).1).powersetCard k,
        𝔼 V ∈ (X.2 ∪ (fresh j).2).powersetCard l, E (j+1) (U,V)) =
        𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), first π ρ*
          (𝔼 U ∈ ((π • X.1)∪(π • (fresh j).1)).powersetCard k,
            𝔼 V ∈ ((ρ • X.2)∪(ρ • (fresh j).2)).powersetCard l, F U V) := by
      dsimp only [E,F]
      calc
        _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
            𝔼 U ∈ (X.1 ∪ (fresh j).1).powersetCard k,
            𝔼 V ∈ (X.2 ∪ (fresh j).2).powersetCard l,
            first π ρ*K (d-(j+1)) g (π • U) (ρ • V) := by
          rw [expect_congr rfl (fun U _ => expect_comm ..),expect_comm]
          refine expect_congr rfl fun π _ => ?_
          rw [expect_congr rfl (fun U _ => expect_comm ..),expect_comm]
        _ = _ := by
          simp only [← mul_expect]
          simp_rw [repartition_order_split X (fresh j)]
    rw [hex]
    rw [show repartitionProductPower (univ : Row m) (univ : Row N) k l 1 F = K (d-j) g from hRef] at hcur
    exact hcur
  have hfinal := repartition_positional_path_telescope start fresh used hstartI hstartO hstep d ε E hE
  have hLast : E d = Test := by
    funext X
    simp only [E,Test,K,Nat.sub_self,repartitionProductPower,Function.iterate_zero_apply]
  rw [hLast] at hfinal
  simpa only [E,Nat.sub_zero] using hfinal

end WindowTree
