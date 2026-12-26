module

public import CrossUniform.Layers
public import Mathlib.Data.Int.Interval

@[expose] public section

open Finset
namespace CrossUniform
open Orders

open Classical in
noncomputable def support (M N s r : ℕ) :=
  ((Finset.Icc (-(s:ℤ)) (M:ℤ)).filter (Genuine M N s r))

variable {n M N s r k t u : ℕ} {P Q : ℕ → Fin n} {A B : Family n} {i y : ℤ}
  {I : Code M → Code N → ℤ} {R : ℚ}

@[simp] theorem mem_support : i ∈ support M N s r ↔ Genuine M N s r i := by
  classical
  rw [support,mem_filter,Finset.mem_Icc]
  refine and_iff_right_of_imp ?_
  intro h
  have := h.lo
  have hh := h.hi
  unfold ask at hh
  omega

theorem Frame.genuine (fr : Frame M N P Q) (hm : M = t+2*s) (hk : k = t+s+r)
    {F : Point n} (hf : F.card = k) :
    Genuine M N s r (((ground M P \ F).card:ℤ)-s) := by
  have h := fr.balance F
  have h1 := (card_le_card (show ground M P \ F ⊆ ground M P from sdiff_subset)).trans_eq
    (ground_card fr.left)
  have h2 := (card_le_card (show F ∩ ground N Q ⊆ ground N Q from inter_subset_right)).trans_eq
    (ground_card fr.right)
  constructor <;> try unfold ask
  all_goals omega

theorem Frame.sum_layers (fr : Frame M N P Q) (hm : M = t+2*s) (hk : k = t+s+r)
    (hu : A ⊆ layer n k) :
    (∑ i ∈ support M N s r, ((atRank (ground M P) A s i).card:ℚ)) = A.card := by
  have eq (i : ℤ) : ((atRank (ground M P) A s i).card:ℚ) =
      ∑ F ∈ A, if ((ground M P \ F).card:ℤ)-s = i then (1:ℚ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext F; simp only [atRank,mem_filter]; exact and_congr_right fun _ => by omega
  simp only [eq]
  rw [sum_comm]
  have hh (F) (hf : F ∈ A) := mem_support.mpr (fr.genuine hm hk (mem_layer.mp (hu hf)))
  exact (sum_congr rfl (fun F hf => by
    simp [hh F hf] : ∀ F ∈ A, (∑ i ∈ support M N s r,
      if ((ground M P \ F).card:ℤ)-s = i then (1:ℚ) else 0) = 1)).trans (by simp)

theorem joint_sum {ι : Type} (S : Finset ι) (f : ι → Code M → Code N → ℚ) :
    joint M N (fun o p => ∑ i ∈ S, f i o p) = ∑ i ∈ S, joint M N (f i) := by
  have comm {m : ℕ} (g : ι → Code m → ℚ) :
      mean m (fun o => ∑ i ∈ S, g i o) = ∑ i ∈ S, mean m (g i) := by
    simp only [mean,div_eq_mul_inv,Finset.sum_mul]
    rw [sum_comm]
  unfold joint
  simp_rw [comm]

theorem joint_scale (c : ℚ) (f : Code M → Code N → ℚ) :
    joint M N (fun o p => f o p * c) = joint M N f * c := by
  simp only [joint,mul_comm _ c,mean_mul]

theorem joint_sub (f g : Code M → Code N → ℚ) :
    joint M N (fun o p => f o p - g o p) = joint M N f - joint M N g := by
  simp only [joint,mean,sum_sub_distrib,sub_div]

noncomputable def cumulative (M N s r : ℕ) (j : ℤ) :=
  ∑ i ∈ support M N s r, (if i ≤ j then (1:ℚ) else 0) * mass M N s r i

theorem Frame.first_sum (fr : Frame M N P Q) (ha : Shifted A) (hu : A ⊆ layer n k)
    (hm : M = t+2*s) (hk : k = t+s+r)
    (hi : Last M N P Q s r (request (ground M P) (ground N Q) A) I) :
    joint M N (fun o p => cumulative M N s r (I o p)) = A.card := by
  rw [← fr.sum_layers hm hk hu]
  unfold cumulative
  rw [joint_sum]
  exact sum_congr rfl fun i hg => (joint_scale _ (event I i)).trans
    (fr.first_layer ha hu hm hk hi (mem_support.mp hg)).symm

theorem Frame.model_sum (fr : Frame M N P Q) (hm : M = t+2*s) (hk : k = t+s+r) :
    cumulative M N s r 0 = ((model k t s (ground M P)).card:ℚ) := by
  rw [← fr.sum_layers hm hk model_sub]
  apply sum_congr rfl
  intro i hi
  have hg := mem_support.mp hi
  let J := ground M P
  let K := ground N Q
  have test (F : Point n) (hf : ((J \ F).card:ℤ) = s+i) :
      t+s ≤ (F ∩ J).card ↔ i ≤ 0 := by
    have h := card_sdiff_add_card_inter J F
    rw [inter_comm,show J.card = M from ground_card fr.left] at h
    omega
  by_cases hi0 : i ≤ 0
  · have eq : atRank J (model k t s J) s i = atRank J (layer n k) s i := by
      ext F
      simp only [atRank,model,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(test F h.2).mpr hi0⟩,h.2⟩⟩
    have hshift : Shifted (layer n k) := by
      intro F hf x y _ hx hy
      rw [mem_layer,← swap_down hx hy,swap_card,mem_layer.mp hf]
    have hreq : pairCount J K (ask s i) (ask r i) (request J K (layer n k)) =
        M.choose (ask s i) * N.choose (ask r i) := by
      classical
      unfold pairCount
      rw [filter_true_of_mem,card_product,card_powersetCard,card_powersetCard,
        show J.card = M from ground_card fr.left,show K.card = N from ground_card fr.right]
      rintro ⟨X,Y⟩ hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      obtain ⟨hs,he⟩ := mem_powersetCard.mp hx
      obtain ⟨hr,hf⟩ := mem_powersetCard.mp hy
      have hd : Disjoint J Y := fr.disj.mono_right hr
      refine ⟨(J \ X) ∪ Y,mem_layer.mpr ?_,?_,?_⟩
      · rw [card_union_of_disjoint (hd.mono_left sdiff_subset),card_sdiff_of_subset hs,
          show J.card = M from ground_card fr.left,he,hf]
        have := hg.lo
        have := hg.lo'
        have := hg.hi
        unfold ask at *
        omega
      · intro z hz
        exact mem_sdiff.mpr ⟨hs hz,by simp [hz,disjoint_left.mp hd (hs hz)]⟩
      · exact subset_inter subset_union_right hr
    rw [ite_eq_left hi0,one_mul,eq,fr.rank_count hshift Subset.rfl hm hk hg.lo hg.lo',hreq]
    unfold mass; rw [Nat.cast_mul]
  · have he : atRank J (model k t s J) s i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro F hf
      obtain ⟨h,hc⟩ := mem_filter.mp hf
      exact hi0 ((test F hc).mp (mem_filter.mp h).2)
    rw [ite_eq_right hi0,zero_mul,he,card_empty,Nat.cast_zero]

theorem Frame.second_sum (fr : Frame M N P Q) (ha : Shifted A) (hne : A.Nonempty)
    (hc : admissible k t A B) (hm : M = t+2*s) (hn : N = u+2*r) (hk : k = t+s+r)
    (ht : 1 ≤ t) (hu : 1 ≤ u)
    (bl : Block M (t-1) s P R) (br : Block N (u-1) r Q R)
    (hi : Last M N P Q s r (request (ground M P) (ground N Q) A) I) :
    let z := fun o p => R^(I o p)
    let lhs := (B.card:ℚ) * joint M N z
    let rhs := joint M N (fun o p => z o p * cumulative M N s r (-(I o p)))
    lhs ≤ rhs ∧ (lhs = rhs → ∀ y, Genuine M N s r y → TightLayer M N s r P Q R A y) := by
  intro z lhs rhs
  let f (i : ℤ) := ((atRank (ground M P) B s i).card:ℚ)*joint M N z
  let g (i : ℤ) := (joint M N z - joint M N (fun o p => z o p * event I (1-i) o p))*mass M N s r i
  have le (i) (hg : i ∈ support M N s r) : f i ≤ g i :=
    (fr.second_layer ha hne hc hm hn hk ht hu bl br hi (mem_support.mp hg)).1
  have left : lhs = ∑ i ∈ support M N s r, f i := by
    unfold lhs f
    rw [← Finset.sum_mul,fr.sum_layers hm hk hc.2.1]
  have right : rhs = ∑ i ∈ support M N s r, g i := by
    unfold rhs cumulative
    simp only [Finset.mul_sum]
    rw [joint_sum]
    apply sum_congr rfl
    intro i _
    unfold g
    rw [← joint_sub,← joint_scale]
    apply congrArg (joint M N)
    funext o p
    unfold event
    split <;> split <;> first | omega | ring
  rw [left,right]
  refine ⟨sum_le_sum le,fun he y hy => ?_⟩
  have eq : f y = g y := by
    by_contra h
    exact (sum_lt_sum le ⟨y,mem_support.mpr hy,(le y (mem_support.mpr hy)).lt_of_ne h⟩).ne he
  exact (fr.second_layer ha hne hc hm hn hk ht hu bl br hi hy).2 eq

end CrossUniform
