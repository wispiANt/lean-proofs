module
public import CrossMany.Inside
@[expose] public section
noncomputable section
open EF Finset Unequal EMC Equiv.Perm
namespace CrossMany
variable {m a k d j : ℕ} {c K : ℝ} {S X Y : PointSet m} {E P : Family m}

theorem couple (hm : 0 < m) (hd : d < m) (hk : 0 < K)
    (he : c = (1+1/K^2)*(1-(d:ℝ)/m))
    (hj : j ≤ S.card) (sub : P ⊆ layer j S)
    (lift : ∀ Y : PointSet m, Thin c Yᶜ → ∃ W ⊆ S, W.card = j ∧
      ∀ π : Inside S, im (ofSubtype π) W ∈ P → im (ofSubtype π) Y ∈ badSets E a) :
    (P.card:ℝ) ≤ (K^2+1)*delta E a d*(S.card.choose j) := by
  classical
  obtain ⟨B,_,hb⟩ := exists_subset_card_eq (s := (univ : PointSet m)) (n := d) (by simpa using hd.le)
  have bc : Bᶜ.card = m-d := by rw [card_compl,Fintype.card_fin,hb]
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have b := ballot hm B (by omega) hk (K := K) (c := c) (by
    rw [he,bc,Nat.cast_sub hd.le,sub_div,div_self mp.ne'])
  let N := (Fintype.card (Inside S):ℝ)
  let M := (Fintype.card (Pm m):ℝ)
  let D := (S.card.choose j:ℝ)
  have np : 0 < N := by unfold N; positivity
  have mp' : 0 < M := by unfold M; positivity
  have dp : 0 < D := by unfold D; exact_mod_cast Nat.choose_pos hj
  let f := fun Y : PointSet m => hit (badSets E a) Y
  have point (σ : Pm m) : N*P.card*safe c (im σ B) ≤
      D*∑ π : Inside S, f (im (ofSubtype π) (im σ B)) := by
    unfold safe
    split
    next u =>
      obtain ⟨W,sw,cw,l⟩ := lift _ u
      rw [mul_one,show N*P.card = _ from (inside_uniform sw cw P sub).symm]
      apply mul_le_mul_of_nonneg_left _ dp.le
      apply sum_le_sum
      intro π _
      unfold f hit
      split_ifs with h g
      · exact le_rfl
      · exact (g (l π h)).elim
      all_goals norm_num
    rw [mul_zero]
    exact mul_nonneg dp.le (sum_nonneg fun π _ => by unfold f hit; split <;> norm_num)
  have each (π : Inside S) :
      ∑ σ : Pm m, f (im (ofSubtype π) (im σ B)) = M*delta E a d := by
    simp_rw [← im_mul]
    trans ∑ σ : Pm m, f (im σ B)
    · exact Fintype.sum_equiv (Equiv.mulLeft (ofSubtype π)) _ _ fun _ => rfl
    exact hit_sum _ hb
  have u := sum_le_sum (s := univ) (fun σ _ => point σ)
  rw [← mul_sum,← mul_sum,sum_comm (f := fun σ π => f (im (ofSubtype π) (im σ B))),
    sum_congr rfl (fun π _ => each π),sum_const,card_univ,nsmul_eq_mul] at u
  have v := (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ N*P.card)).trans u
  change N*P.card*(M/(K^2+1)) ≤ D*(N*(M*delta E a d)) at v
  change _ ≤ _ * D
  field_simp at v
  linarith

theorem thin_lower (h : Thin c Yᶜ) (p : 0 < k) (l : k ≤ m) :
    (1-c)*k < ((Y ∩ suffix m k).card:ℝ) := by
  have z : Yᶜ ∩ suffix m k = suffix m k \ Y := by ext; simp [and_comm]
  have e := card_sdiff_add_card_inter (suffix m k) Y
  rw [card_suffix l,inter_comm] at e
  have q := h k p l
  rw [z] at q
  have w : ((suffix m k \ Y).card:ℝ) + (Y ∩ suffix m k).card = k := by exact_mod_cast e
  linarith

def late (a k : ℕ) (c : ℝ) (X : PointSet m) : Prop :=
  ∀ s, k < s → s ≤ m →
    ((X ∩ suffix m s).card:ℝ) + (a+1:ℕ) < (1-c)*s + X.card

theorem late_bad (hr : Right E) (hd : Downward E) (hx : X ∈ E) (ha : a < X.card)
    (l : late a k c X) (hy : Thin c Yᶜ) (π : Inside (suffix m k))
    (early : ∀ s, 0 < s → s ≤ k →
      (X ∩ suffix m s).card + (a+1) ≤ (im (ofSubtype π) Y ∩ suffix m s).card + X.card) :
    im (ofSubtype π) Y ∈ badSets E a := by
  apply dominance hr hd hx ha
  intro s hs sm
  by_cases u : s ≤ k
  · exact early s hs u
  rw [inside_card π Y (suffix_mono (by omega : k ≤ s))]
  have e := l s (by omega) sm
  have v := thin_lower hy hs sm
  exact_mod_cast (show ((X ∩ suffix m s).card:ℝ)+(a+1:ℕ) ≤
    ((Y ∩ suffix m s).card:ℝ)+X.card by linarith)

open scoped Classical in
def patterns (E : Family m) (a k j : ℕ) (c : ℝ) : Family m :=
  (layer j (suffix m k)).filter fun W =>
    ∃ X ∈ E, a < X.card ∧ late a k c X ∧ X ∩ suffix m k = W ∧
      j+(a+1) = ⌈(1-c)*k⌉₊+X.card

theorem pattern_bound (hm : 0 < m) (hd : d < m) (hk : 0 < K)
    (he : c = (1+1/K^2)*(1-(d:ℝ)/m))
    (hr : Right E) (down : Downward E) (kp : 0 < k) (km : k ≤ m) (jk : j ≤ k) :
    ((patterns E a k j c).card:ℝ) ≤ (K^2+1)*delta E a d*(k.choose j) := by
  classical
  let S := suffix m k
  let z := ⌈(1-c)*k⌉₊
  have cs : S.card = k := card_suffix km
  conv_rhs => rw [← cs]
  apply couple hm hd hk he (show j ≤ S.card by omega) (filter_subset _ _)
  intro Y hY
  have zy : z ≤ (Y ∩ S).card := Nat.ceil_le.mpr (thin_lower hY kp km).le
  have ex : ∃ W ⊆ S, W.card = j ∧ (W ⊆ Y ∨ Y ∩ S ⊆ W) := by
    by_cases b : j ≤ (Y ∩ S).card
    · obtain ⟨W,u,v⟩ := exists_subset_card_eq b
      exact ⟨W,u.trans inter_subset_right,v,.inl (u.trans inter_subset_left)⟩
    obtain ⟨W,u,v,e⟩ := exists_subsuperset_card_eq
      (show Y ∩ S ⊆ S from inter_subset_right) (by omega : (Y ∩ S).card ≤ j) (by omega)
    exact ⟨W,v,e,.inr u⟩
  obtain ⟨W,u,v,nest⟩ := ex
  refine ⟨W,u,v,?_⟩
  intro π hp
  obtain ⟨X,hx,ha,l,e,b⟩ := (mem_filter.mp hp).2
  change j+(a+1) = z+X.card at b
  apply late_bad hr down hx ha l hY π
  intro s hs sk
  let T := suffix m s
  have st : T ⊆ S := suffix_mono sk
  have eq : X ∩ T = im (ofSubtype π) W ∩ T := by
    rw [← e,inter_assoc,inter_eq_right.mpr st]
  change (X ∩ T).card + _ ≤ (im (ofSubtype π) Y ∩ T).card + _
  rw [eq]
  rcases nest with wy|yw
  · have sub : im (ofSubtype π) W ∩ T ⊆ im (ofSubtype π) Y ∩ T :=
      inter_subset_inter (fun _ h => mem_im.mpr (wy (mem_im.mp h))) Subset.rfl
    have := card_le_card sub
    omega
  let A := im (ofSubtype π) W
  let B := im (ofSubtype π) Y
  have low : z ≤ (A ∩ B).card := by
    apply zy.trans
    rw [← card_im (ofSubtype π) (Y ∩ S)]
    apply card_le_card
    intro x h
    exact mem_inter.mpr ⟨mem_im.mpr (yw (mem_im.mp h)),
      mem_im.mpr (mem_inter.mp (mem_im.mp h)).1⟩
  have sub : A ∩ T ⊆ (B ∩ T) ∪ (A \ B) := by
    intro x h
    simp only [mem_inter,mem_union,mem_sdiff] at *
    tauto
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 := card_sdiff_add_card_inter A B
  have h3 : A.card = j := (card_im _ _).trans v
  change (A ∩ T).card + _ ≤ (B ∩ T).card + _
  omega
end CrossMany
