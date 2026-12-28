module

public import FixedProof.LargeT.Template

@[expose] public section

open Finset
namespace LargeT
variable {r t m : ℕ}

/-- number of occurrences at labels `≥ j` -/
def suf (j : ℕ) (J : Fin r → Finset ℕ) : ℕ := ∑ i, ((J i).filter fun x => j ≤ x).card

/-- `j` starts the longest suffix with more occurrences than labels -/
def Start (m j : ℕ) (J : Fin r → Finset ℕ) : Prop := m + 1 < suf j J + j ∧ ∀ j' < j, ¬ m + 1 < suf j' J + j'

instance (m j : ℕ) (J : Fin r → Finset ℕ) : Decidable (Start m j J) := by unfold Start; infer_instance

/-- move `x` to `m` in row `i` -/
def mv (m x : ℕ) (i : Fin r) (J : Fin r → Finset ℕ) : Fin r → Finset ℕ :=
  if m ∈ J i then J else Function.update J i (insert m ((J i).erase x))

theorem suf_mv {x j : ℕ} {i : Fin r} {J : Fin r → Finset ℕ} (hx : x ∈ J i) (h1 : j ≤ x) (h2 : j ≤ m) :
    suf j (mv m x i J) = suf j J := by
  unfold mv
  split
  · rfl
  · next hm =>
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, filter_insert, ite_eq_left h2, card_insert_of_notMem (by simp [hm]),
        filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hx, h1⟩)]
      exact Nat.sub_add_cancel (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, h1⟩⟩)
    · rw [Function.update_of_ne hl]

theorem mv_inj {x : ℕ} {i : Fin r} (hxm : x ≠ m) {J J' : Fin r → Finset ℕ} (hx : x ∈ J i) (hx' : x ∈ J' i)
    (h : mv m x i J = mv m x i J') : J = J' := by
  have key : ∀ {J : Fin r → Finset ℕ}, x ∈ J i → (m ∈ J i ↔ x ∈ mv m x i J i) := fun {J} hx => by
    unfold mv; split
    · next h => exact ⟨fun _ => hx, fun _ => h⟩
    · next h => rw [Function.update_self]; simp [h, hxm]
  have h1 : m ∈ J i ↔ m ∈ J' i := by rw [key hx, key hx', h]
  unfold mv at h
  by_cases hm : m ∈ J i
  · rwa [ite_eq_left hm, ite_eq_left (h1.mp hm)] at h
  · rw [ite_eq_right hm, ite_eq_right (fun h2 => hm (h1.mpr h2))] at h
    have hm' : m ∉ J' i := fun h2 => hm (h1.mpr h2)
    funext l
    have := congrFun h l
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, Function.update_self] at this
      have e : ∀ {A : Finset ℕ}, x ∈ A → m ∉ A → insert x ((insert m (A.erase x)).erase m) = A := fun {A} h1 h2 => by
        rw [erase_insert (by simp [h2]), insert_erase h1]
      rw [← e hx hm, ← e hx' hm', this]
    · rwa [Function.update_of_ne hl, Function.update_of_ne hl] at this

/-- **Lemma 12** -/
theorem last_shares {K : Fin r → ℕ} {R : Fin r → Finset (Finset ℕ)} (hne : ∀ i, (R i).Nonempty)
    (hsub : ∀ i, ∀ J ∈ R i, J ⊆ range (m+1) ∧ J.card = K i)
    (hmv : ∀ i, ∀ J ∈ R i, ∀ x ∈ J, m ∉ J → insert m (J.erase x) ∈ R i)
    (hw : Wit t (m+1) R) (hK : m + 1 < ∑ i, K i + t) :
    1 ≤ ∑ i, (((R i).filter fun J => m ∈ J).card : ℝ) / (R i).card := by
  classical
  set Tr := Fintype.piFinset R with hTr
  have mvR : ∀ J ∈ Tr, ∀ i, ∀ x ∈ J i, mv m x i J ∈ Tr := by
    intro J hJ i x hx
    rw [hTr, Fintype.mem_piFinset] at hJ ⊢
    intro l
    unfold mv
    split
    · exact hJ l
    · next h =>
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hmv l _ (hJ l) x hx h
      · rw [Function.update_of_ne hl]; exact hJ l
  -- every transversal has a start
  have hst : ∀ J ∈ Tr, ∃ j ∈ range (m+1), Start m j J := by
    intro J hJ
    have hJ' := Fintype.mem_piFinset.mp hJ
    obtain ⟨j, h1, h2⟩ := hw J hJ'
    have ex : m + 1 < suf j J + j := by
      have : ∀ i, sz j (J i) + ((J i).filter fun x => j ≤ x).card = K i := fun i => by
        rw [← (hsub i _ (hJ' i)).2, ← card_filter_add_card_filter_not (s := J i) (fun x => x < j)]
        have e1 : (J i).filter (fun x => x < j) = J i ∩ range j := by ext x; simp [mem_inter]
        have e2 : (J i).filter (fun x => ¬ x < j) = (J i).filter fun x => j ≤ x := by ext x; simp
        rw [e1, e2]; rfl
      have e : ∑ i, K i = ∑ i, sz j (J i) + suf j J := by
        unfold suf; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => (this i).symm
      omega
    have ex' : ∃ j, m + 1 < suf j J + j := ⟨j, ex⟩
    refine ⟨Nat.find ex', mem_range.mpr ?_, Nat.find_spec ex', fun j' h => Nat.find_min ex' h⟩
    by_contra h
    push Not at h
    have h3 := Nat.find_spec ex'
    have h4 := Nat.find_min' ex' ex
    have h5 : suf (Nat.find ex') J = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx h3
      have := mem_range.mp ((hsub i _ (hJ' i)).1 hx); omega
    omega
  -- one class
  have cls : ∀ j ∈ range (m+1), ((Tr.filter (Start m j)).card : ℕ) ≤
      ∑ i, ((Tr.filter (Start m j)).filter fun J => m ∈ J i).card := by
    intro j hj
    have hj := mem_range.mp hj
    set Q := Tr.filter (Start m j)
    have h1 : ∀ i, ∀ x ∈ Ico j (m+1), (Q.filter fun J => x ∈ J i).card ≤ (Q.filter fun J => m ∈ J i).card := by
      intro i x hx
      obtain ⟨hx1, hx2⟩ := mem_Ico.mp hx
      by_cases hxm : x = m
      · rw [hxm]
      refine card_le_card_of_injOn (mv m x i) (fun J hJ => ?_) fun J hJ J' hJ' h =>
        mv_inj hxm (mem_filter.mp hJ).2 (mem_filter.mp hJ').2 h
      obtain ⟨h2, h3⟩ := mem_filter.mp hJ
      obtain ⟨h4, h5, h6⟩ := mem_filter.mp h2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mvR J h4 i x h3, ?_, fun j' hj' => ?_⟩, ?_⟩
      · rw [suf_mv h3 hx1 (by omega)]; exact h5
      · rw [suf_mv h3 (by omega) (by omega)]; exact h6 j' hj'
      · unfold mv; split
        · next h => exact h
        · rw [Function.update_self]; exact mem_insert_self _ _
    have h2 : ∑ J ∈ Q, suf j J = ∑ i, ∑ x ∈ Ico j (m+1), (Q.filter fun J => x ∈ J i).card := by
      unfold suf
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun J hJ => ?_
      have hJ' := Fintype.mem_piFinset.mp (mem_filter.mp hJ).1
      rw [← card_filter, ← card_filter]
      congr 1; ext x
      simp only [mem_filter, mem_Ico]
      have : x ∈ J i → x < m + 1 := fun hx => mem_range.mp ((hsub i _ (hJ' i)).1 hx)
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, this h1⟩, h1⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h2, h1⟩
    have h3 : (m + 2 - j) * Q.card ≤ ∑ J ∈ Q, suf j J := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun J hJ => ?_
      have := (mem_filter.mp hJ).2.1; omega
    have h4 : ∑ i, ∑ x ∈ Ico j (m+1), (Q.filter fun J => x ∈ J i).card ≤
        (m + 1 - j) * ∑ i, (Q.filter fun J => m ∈ J i).card := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      refine (sum_le_sum fun x hx => h1 i x hx).trans ?_
      rw [sum_const, Nat.card_Ico, smul_eq_mul]
    by_contra hcon
    push Not at hcon
    have h5 := Nat.mul_lt_mul_of_pos_left hcon (show 0 < m + 1 - j by omega)
    have h6 : (m + 1 - j) * Q.card ≤ (m + 2 - j) * Q.card := Nat.mul_le_mul_right _ (by omega)
    omega
  have tot : (Tr.card : ℕ) ≤ ∑ i, (Tr.filter fun J => m ∈ J i).card := by
    have h1 : Tr.card ≤ ∑ j ∈ range (m+1), (Tr.filter (Start m j)).card := by
      refine (card_le_card fun J hJ => ?_).trans card_biUnion_le
      obtain ⟨j, h1, h2⟩ := hst J hJ
      exact mem_biUnion.mpr ⟨j, h1, mem_filter.mpr ⟨hJ, h2⟩⟩
    refine h1.trans ((sum_le_sum cls).trans ?_)
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← card_biUnion]
    · refine card_le_card fun J hJ => ?_
      obtain ⟨j, _, h2⟩ := mem_biUnion.mp hJ
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h2).1).1, (mem_filter.mp h2).2⟩
    · intro j _ j' _ hne
      refine disjoint_left.mpr fun J h1 h2 => ?_
      have h1 := (mem_filter.mp (mem_filter.mp h1).1).2
      have h2 := (mem_filter.mp (mem_filter.mp h2).1).2
      rcases lt_trichotomy j j' with h | h | h
      · exact h2.2 j h h1.1
      · exact hne h
      · exact h1.2 j' h h2.1
  have Rp : ∀ i, (0:ℝ) < (R i).card := fun i => by exact_mod_cast card_pos.mpr (hne i)
  have Tpos : (0:ℝ) < Tr.card := by rw [hTr, Fintype.card_piFinset]; push_cast; exact prod_pos fun i _ => Rp i
  have row : ∀ i, ((Tr.filter fun J => m ∈ J i).card : ℝ) = ((R i).filter fun J => m ∈ J).card / (R i).card * Tr.card := by
    intro i
    have e : (Tr.filter fun J => m ∈ J i) = Fintype.piFinset (Function.update R i ((R i).filter fun J => m ∈ J)) := by
      ext J
      rw [mem_filter, hTr, Fintype.mem_piFinset, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ l
        by_cases hl : l = i
        · subst hl; rw [Function.update_self]; exact mem_filter.mpr ⟨h1 l, h2⟩
        · rw [Function.update_of_ne hl]; exact h1 l
      · intro h
        have hi := h i
        rw [Function.update_self] at hi
        refine ⟨fun l => ?_, (mem_filter.mp hi).2⟩
        by_cases hl : l = i
        · subst hl; exact (mem_filter.mp hi).1
        · have := h l; rwa [Function.update_of_ne hl] at this
    rw [e, hTr, Fintype.card_piFinset, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun i => (R i).card) (mem_univ i), Function.update_self,
      prod_congr (s₁ := univ.erase i) rfl (fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)])]
    have := (Rp i).ne'
    push_cast; rw [← mul_assoc, div_mul_cancel₀ _ this]
  refine le_of_mul_le_mul_right ?_ Tpos
  rw [one_mul, sum_mul]
  calc (Tr.card : ℝ) ≤ ((∑ i, (Tr.filter fun J => m ∈ J i).card : ℕ) : ℝ) := by exact_mod_cast tot
    _ = _ := by push_cast; exact sum_congr rfl fun i _ => row i

end LargeT
