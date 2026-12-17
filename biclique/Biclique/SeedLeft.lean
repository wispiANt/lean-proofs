module
public import Biclique.SeedCount
@[expose] public section
namespace Biclique.Seed
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
theorem sumPriv (S : Finset A) (K : Finset T) (hk : K ⊆ priv) :
    ∑ t ∈ K, (col t ∩ S).card ≤ S.card := by
  rw [inc K S col word (fun _ _ => mem_col)]
  have h : ∀ a ∈ S, (word a ∩ K).card ≤ 1 := by
    intro a _
    rw [← (word_ok a).2.1]
    exact card_le_card (inter_subset_inter (Subset.refl _) hk)
  simpa using sum_le_sum h

/-- The only failed residual or empty survivor case with at most eight touches
is six pair deletions with zero overlap and two private deletions. -/
theorem num (d j m q s p b : ℕ)
    (cost : d + j ≤ 8)
    (hs : 630 + q ≤ 3*s + 90*d + 45*j)
    (hp : 3*s ≤ p*30) (hb : s ≤ b*15)
    (hl : d ≤ 4 → 14 ≤ b+j)
    (hq : d * (6*d + 6) ≤ d * (12*m) + q)
    (he : j ≤ 1 → 15 + 3*m ≤ p + 3*d)
    (hr : j = 0 → 5 ≤ d → d ≤ 6 → m ≤ 3 → 4 ≤ b)
    (ht : j = 0 → d = 7 → m ≥ 3 → 2 ≤ b)
    (hf : j ≤ 1 → 15 + 3*m ≤ s + 3*d)
    (bad : s = 0 ∨ 91*11*8 > 88*(p*3+b*2)+91*11*(d+j)) :
    d = 6 ∧ j = 2 ∧ 3 ≤ m ∧ q = 0 ∧ s = 0 := by
  have hd : d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hd with rfl|rfl|rfl|rfl <;> by_cases h : m ≤ 2 <;> omega

theorem shadow (S : Finset A) (K L : Finset T) (a b : ℕ)
    (hl : ∀ x ∈ S, word x ⊆ L)
    (hw : ∀ x, (word x ∩ K).card = a)
    (hc : ∀ t ∈ K, (col t ∩ S).card ≤ b) :
    S.card*a ≤ (L ∩ K).card*b := by
  have h (x : A) (hx : x ∈ S) : (word x ∩ (L ∩ K)).card = a := by
    rw [← inter_assoc, inter_eq_left.mpr (hl x hx), hw]
  have l := sum_le_sum (s := L ∩ K) (fun t ht => hc t (mem_inter.mp ht).2)
  rw [inc _ _ col word (fun _ _ => mem_col), sum_congr (s₂ := S) (g := fun _ => a) rfl h,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at l
  exact l

theorem starLive (D J L : Finset T) (hd : D ⊆ pairs) (hj : J ⊆ priv)
    (hl : ∀ a ∈ safe (D ∪ J), word a ⊆ L)
    (i : P) (hi : D.card ≤ 4 + (D ∩ star i).card) :
    star i ∩ priv ⊆ (L ∩ priv) ∪ J := by
  intro t ht
  obtain ⟨hi',ht'⟩ := mem_inter.mp ht
  by_cases hn : t ∈ J
  · exact mem_union_right _ hn
  have g := expose D J hd hj t ht' hn i (mem_star.mp hi')
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (col t ∩ safe (D ∪ J)).card by omega)
  exact mem_union_left _ (mem_inter.mpr ⟨hl a (mem_inter.mp ha).2 (mem_col.mp (mem_inter.mp ha).1),ht'⟩)

theorem another (D : Finset T) (hd : D ⊆ pairs) (i : P)
    (hm : (D ∩ star i).card ≤ 3) (a : 5 ≤ D.card) (b : D.card ≤ 6) :
    ∃ k, k ≠ i ∧ D.card ≤ 4 + (D ∩ star k).card := by
  by_contra! hn
  have g := inc D univ pts star (fun _ _ => mem_star.symm)
  simp only [inter_univ, inter_comm _ D] at g
  rw [sum_congr (s₂ := D) (g := fun _ => 2) rfl (fun t ht => pt_len t (hd ht)),
    sum_const, smul_eq_mul, ← add_sum_erase _ _ (mem_univ i)] at g
  have h := sum_le_sum (s := univ.erase i) (g := fun _ => D.card-5)
    (f := fun j => (D ∩ star j).card) (by
      intro j hj; have := hn j (mem_erase.mp hj).1; omega)
  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  omega

theorem dichotomy (C L : Finset T) (hc : C.card ≤ 8)
    (hl : ∀ a ∈ safe C, word a ⊆ L)
    (bad : (safe C).card = 0 ∨ 91*11*8 > 88*(expand L).card+91*11*C.card) :
    ∃ i, C = star i := by
  let D := C ∩ pairs
  let J := C ∩ priv
  have hd : D ⊆ pairs := inter_subset_right
  have hj : J ⊆ priv := inter_subset_right
  have e : C = D ∪ J := splitT C
  have c : C.card = D.card + J.card := cardT C
  rw [c] at hc
  rw [cardE, c, e] at bad
  rw [e] at hl
  let S := safe (D ∪ J)
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset P) (fun i => (D ∩ star i).card) univ_nonempty
  have hs := survive D J hd hj
  have hq := deg_overlap D hd _ (fun k => hi k (mem_univ _))
  have hp := shadow S pairs L 3 30 hl (fun x => (word_ok x).1) (fun t ht =>
    (card_le_card inter_subset_left).trans_eq (col_p t ht))
  have hb := shadow S priv L 1 15 hl (fun x => (word_ok x).2.1) (fun t ht =>
    (card_le_card inter_subset_left).trans_eq (col_j t ht))
  rw [mul_one] at hb
  rw [mul_comm S.card] at hp
  have l (k : P) (h : D.card ≤ 4 + (D ∩ star k).card) := starLive D J L hd hj hl k h
  have hlow (h : D.card ≤ 4) : 14 ≤ (L ∩ priv).card + J.card := by
    have g : priv ⊆ (L ∩ priv) ∪ J := by
      intro t ht
      obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (pts t).card by rw [pr_len t ht]; decide)
      exact l k (by omega) (mem_inter.mpr ⟨mem_star.mpr hk,ht⟩)
    exact le_trans (show 14 ≤ priv.card by decide) ((card_le_card g).trans (card_union_le _ _))
  have he (h : J.card ≤ 1) :
      15 + 3*(D ∩ star i).card ≤ (L ∩ pairs).card + 3*D.card ∧
      15 + 3*(D ∩ star i).card ≤ S.card + 3*D.card := by
    have g : ¬star i ∩ priv ⊆ J := fun a => by have := card_le_card a; rw [st_pr] at this; omega
    obtain ⟨t,ht,hn⟩ := not_subset.mp g
    have tpr := (mem_inter.mp ht).2
    have z := expose D J hd hj t tpr hn i (mem_star.mp (mem_inter.mp ht).1)
    have f := shadow (col t ∩ S) pairs L 3 3
      (fun a ha => hl a (mem_inter.mp ha).2) (fun x => (word_ok x).1) (by
        intro u hu
        have sub : col u ∩ (col t ∩ S) ⊆ col t ∩ col u := by
          intro x hx; exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).2).1,(mem_inter.mp hx).1⟩
        apply (card_le_card sub).trans
        rw [local_count t tpr u hu]; split <;> decide)
    have r : (col t ∩ S).card ≤ S.card := card_le_card inter_subset_right
    change _ ≤ (col t ∩ S).card + _ at z
    omega
  have hr (h : J.card = 0) (a : 5 ≤ D.card) (b : D.card ≤ 6) (m : (D ∩ star i).card ≤ 3) :
      4 ≤ (L ∩ priv).card := by
    obtain ⟨k,hk,g⟩ := another D hd i m a b
    have f := l i (by have := hi k (mem_univ _); omega)
    have z := (card_le_card (union_subset f (l k g))).trans (card_union_le _ _)
    have dis : ∀ i k : P, k ≠ i → Disjoint (star i ∩ priv) (star k ∩ priv) := by decide +kernel
    rw [card_union_of_disjoint (dis i k hk), st_pr, st_pr] at z
    omega
  have ht (h : J.card = 0) (a : D.card = 7) (m : (D ∩ star i).card ≥ 3) :
      2 ≤ (L ∩ priv).card := by
    have z := (card_le_card (l i (by omega))).trans (card_union_le _ _)
    rw [st_pr] at z
    omega
  obtain ⟨d,j,m,q,s⟩ := num _ _ _ _ _ _ _ hc hs hp hb hlow hq
    (fun h => (he h).1) hr ht (fun h => (he h).2) bad
  have sub := zero_overlap D hd q i m
  have g : (D ∩ star i).card = 6 := by rw [inter_eq_left.mpr sub,d]
  have r : star i ∩ priv ⊆ J := by
    intro t ht
    by_contra hn
    have z := expose D J hd hj t (mem_inter.mp ht).2 hn i (mem_star.mp (mem_inter.mp ht).1)
    have f : (col t ∩ safe (D ∪ J)).card ≤ (safe (D ∪ J)).card := card_le_card inter_subset_right
    omega
  refine ⟨i,eq_of_subset_of_card_le ?_ (by rw [st_size,c,d,j])⟩
  rw [e]
  apply union_subset sub
  rw [← eq_of_subset_of_card_le r (by rw [st_pr,j])]
  exact inter_subset_left
end Biclique.Seed
