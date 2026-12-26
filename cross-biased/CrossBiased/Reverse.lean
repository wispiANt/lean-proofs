module

public import CrossBiased.Formula

@[expose] public section
/- Generalization of LST/Reverse.lean to two distinct boundary ranks. -/
open Finset
namespace CrossBiased.Reverse
variable {n t r k l : ℕ} {A B : Family n} {i j : Fin n} {a b I J : Point n}

def threshold (r : ℕ) (I : Point n) : Family n := univ.filter fun a => r ≤ (a ∩ I).card

theorem mem_block : a ∈ threshold r I ↔ r ≤ (a ∩ I).card := by simp [threshold]

theorem as_row (h : I.card = r+k) : threshold r I = row I k := by
  ext x
  rw [mem_block]
  simp only [row,mem_filter,mem_univ,true_and,card_sdiff,h]
  omega

theorem swap_reflect (ha : a ∈ shift i j A) (hb : swapPt i j a ∈ shift i j A) : a ∈ A := by
  by_contra hn
  obtain ⟨_,hj,_⟩ := new_mem ha hn
  rw [shift_mem, if_neg (by simp [hj]),swap_swap] at hb
  exact hn hb.2

theorem shift_block_eq (hr : r ≤ I.card) (hs : I.card = J.card)
    (he : shift i j A = threshold r I) (hsub : threshold r J ⊆ A) : A = threshold r J := by
  have hm := shift_measure (1/2) A i j
  have eq (X : Point n) (hx : r ≤ X.card) : threshold r X = row X (X.card-r) := by
    exact as_row (by omega)
  rw [he,eq I hr,row_mass,hs,← row_mass,← eq J (hr.trans hs.le)] at hm
  by_contra hn
  have hlt : mu (1/2) (threshold r J) < mu (1/2) A := by
    obtain ⟨x,hx,hnx⟩ := not_subset.mp (show ¬ A ⊆ threshold r J from fun h => hn (Subset.antisymm h hsub))
    unfold mu
    apply lt_of_lt_of_le _ (sum_le_sum_of_subset_of_nonneg (insert_subset hx hsub) (fun _ _ _ => by unfold atom; positivity))
    rw [sum_insert hnx]
    exact lt_add_of_pos_left _ (by unfold atom; positivity)
  exact hlt.ne hm

theorem shift_block_fixed (hr : r ≤ I.card) (he : shift i j A = threshold r I)
    (h : ¬(i ∈ I ∧ j ∉ I)) : A = threshold r I := by
  apply shift_block_eq hr rfl he
  intro a ha
  by_contra hn
  have hh : a ∈ shift i j A := he.symm ▸ ha
  obtain ⟨hi,hj,_⟩ := new_mem hh hn
  apply hn (swap_reflect hh _)
  rw [he,mem_block]
  by_cases ei : i ∈ I
  · have ej : j ∈ I := by by_contra e; exact h ⟨ei,e⟩
    have ef : swapPt i j I = I := swap_fixed (by simp [ei,ej])
    have e := swap_inter i j a I
    rw [ef] at e
    rw [e]
    exact mem_block.mp ha
  refine (mem_block.mp ha).trans (card_le_card ?_)
  intro x hx
  obtain ⟨hxa,hxI⟩ := mem_inter.mp hx
  have e : x ≠ i := fun e => ei (e ▸ hxI)
  have f : x ≠ j := fun e => hj (e ▸ hxa)
  simp [Equiv.swap_apply_of_ne_of_ne e f,hxa,hxI]

def Seed (J : Point n) (k : ℕ) (a : Point n) : Prop := a ⊆ J ∧ a.card = k

theorem seed_exists (hk : k ≤ J.card) : ∃ a, Seed J k a := by
  obtain ⟨a,_,h₁,h₂⟩ := exists_subsuperset_card_eq (empty_subset J)
    (by simp) hk
  exact ⟨a,h₁,h₂⟩

theorem common_neighbor (hlk : l ≤ J.card) (hj : J.card + 1 ≤ k+l) (ha : Seed J k a) (hb : Seed J k b)
    (hd : (a \ b).card ≤ 1) :
    ∃ c, Seed J l c ∧ a ∪ c = J ∧ b ∪ c = J := by
  have hi : a ∩ b ⊆ J := inter_subset_left.trans ha.1
  have hl : (J \ (a ∩ b)).card ≤ l := by
    rw [card_sdiff_of_subset hi]
    have := card_sdiff_add_card_inter a b
    have := ha.2
    omega
  obtain ⟨c,hc,hcJ,ec⟩ := exists_subsuperset_card_eq sdiff_subset hl hlk
  refine ⟨c,⟨hcJ,ec⟩,?_,?_⟩
  · refine Subset.antisymm (union_subset ha.1 hcJ) ?_
    intro x hx
    by_cases e : x ∈ a
    · exact mem_union_left _ e
    exact mem_union_right _ (hc (mem_sdiff.mpr ⟨hx,fun g => e (mem_inter.mp g).1⟩))
  · refine Subset.antisymm (union_subset hb.1 hcJ) ?_
    intro x hx
    by_cases e : x ∈ b
    · exact mem_union_left _ e
    exact mem_union_right _ (hc (mem_sdiff.mpr ⟨hx,fun g => e (mem_inter.mp g).2⟩))

theorem seed_connected (P : Point n → Prop)
    (step : ∀ a b, Seed J k a → Seed J k b → (a \ b).card ≤ 1 → P a → P b)
    (ha : Seed J k a) (hb : Seed J k b) (h : P a) : P b := by
  suffices ∀ d : ℕ, ∀ c, Seed J k c → (c \ b).card ≤ d → P c → P b from
    this _ a ha le_rfl h
  intro d
  induction d with
  | zero =>
    intro c hc hd hp
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show (c \ b).card = 0 by omega))
    rwa [← eq_of_subset_of_card_le sub (hc.2.trans hb.2.symm).ge]
  | succ d ih =>
    intro c hc hd hp
    by_cases sub : c ⊆ b
    · rwa [← eq_of_subset_of_card_le sub (hc.2.trans hb.2.symm).ge]
    obtain ⟨i,hi,hib⟩ := not_subset.mp sub
    have hns : ¬ b ⊆ c := fun h => sub (eq_of_subset_of_card_le h
      (hc.2.trans hb.2.symm).le).symm.subset
    obtain ⟨j,hj,hjc⟩ := not_subset.mp hns
    let u := (insert j c).erase i
    have hu : Seed J k u := by
      refine ⟨(erase_subset _ _).trans (insert_subset (hb.1 hj) hc.1),?_⟩
      unfold u
      rw [card_erase_of_mem (mem_insert_of_mem hi),card_insert_of_notMem hjc,hc.2]
      omega
    apply ih u hu
    · have eq : u \ b = (c \ b).erase i := by
        ext x
        by_cases e : x = j
        · subst x; simp [u,hj]
        · simp [u,e,and_assoc]
      rw [eq,card_erase_of_mem (mem_sdiff.mpr ⟨hi,hib⟩)]
      omega
    · apply step c u hc hu _ hp
      have sub' : c \ u ⊆ {i} := by
        intro x hx
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        exact mem_singleton.mpr (by by_contra e; exact hn (mem_erase.mpr ⟨e,mem_insert_of_mem hx⟩))
      simpa using card_le_card sub'

theorem seed_choice (hi : i ∉ J) (hj : j ∉ J) (ha : Seed J k a)
    (hk : k+1 = r) (he : shift i j A = threshold r (insert i J)) :
    insert i a ∈ A ∨ insert j a ∈ A := by
  have hia : i ∉ a := fun h => hi (ha.1 h)
  have hja : j ∉ a := fun h => hj (ha.1 h)
  have m : insert i a ∈ shift i j A := by
    rw [he,mem_block,← insert_inter_distrib,inter_eq_left.mpr ha.1,
      card_insert_of_notMem hia,ha.2,hk]
  have e : swapPt i j (insert i a) = insert j a := by
    rw [swapPt,map_insert]
    have ef : swapPt i j a = a := swap_fixed (by simp [hia,hja])
    simp only [Equiv.coe_toEmbedding,Equiv.swap_apply_left]
    exact congrArg (fun s => insert j s) ef
  rwa [shift_mem,if_pos (mem_insert_self _ _),e] at m

theorem seed_agree {u v : Fin n} (hu : u ∉ J) (hv : v ∉ J) (hne : u ≠ v)
    (h : Cross t (A,B)) (hc : J.card + t = k+l + 1)
    (ha : Seed J k a) (hb : Seed J l b) (he : a ∪ b = J)
    (hma : insert u a ∈ A) (hmb : insert v b ∈ B) : False := by
  have hh := h _ hma _ hmb
  have hub : u ∉ b := fun e => hu (hb.1 e)
  have hva : v ∉ a := fun e => hv (ha.1 e)
  rw [insert_inter_of_notMem (by simp [hne,hub]),inter_insert_of_notMem hva] at hh
  have hd := card_union_add_card_inter a b
  rw [he,ha.2,hb.2] at hd
  omega

theorem seeds_force {u v : Fin n} (hu : u ∉ J) (hv : v ∉ J) (hne : u ≠ v)
    (h : Cross t (A,B)) (hc : J.card + t = k+l + 1) (ht : 2 ≤ t)
    (ca : ∀ a, Seed J k a → insert u a ∈ A ∨ insert v a ∈ A)
    (hl : l ≤ J.card) (cb : ∀ b, Seed J l b → insert u b ∈ B ∨ insert v b ∈ B)
    (ha : Seed J k a) (hm : insert u a ∈ A) :
    (∀ b, Seed J k b → insert u b ∈ A) ∧ (∀ b, Seed J l b → insert u b ∈ B) := by
  have all (b : Point n) (hb : Seed J k b) : insert u b ∈ A := by
    refine seed_connected (fun c => insert u c ∈ A) ?_ ha hb hm
    intro x y hx hy hd mx
    obtain ⟨c,hc',ex,ey⟩ := common_neighbor hl (by omega) hx hy hd
    have mc := (cb c hc').resolve_right (seed_agree hu hv hne h hc hx hc' ex mx)
    exact (ca y hy).resolve_right
      (seed_agree hu hv hne h.symm (by omega) hc' hy (by rwa [union_comm]) mc)
  refine ⟨all, fun b hb => ?_⟩
  obtain ⟨c,hc',e,_⟩ := common_neighbor (show k ≤ J.card by rw [← ha.2]; exact card_le_card ha.1) (by omega) hb hb (by simp)
  exact (cb b hb).resolve_right (seed_agree hu hv hne h hc hc' hb
    (by rwa [union_comm]) (all _ hc'))

theorem seed_block {u : Fin n} (hi : i ∉ J) (hj : j ∉ J) (hu : u ∉ J)
     (hk : k+1 = r) (hr : r ≤ J.card+1) (ha : Increasing A)
    (he : shift i j A = threshold r (insert i J))
    (hall : ∀ a, Seed J k a → insert u a ∈ A) :
    A = threshold r (insert u J) := by
  apply shift_block_eq (by rwa [card_insert_of_notMem hi]) (by rw [card_insert_of_notMem hi,card_insert_of_notMem hu]) he
  intro a h
  rw [mem_block,← hk] at h
  by_cases e : k+1 ≤ (a ∩ J).card
  · have m : a ∩ J ∈ shift i j A := by
      rw [he,mem_block,← hk,inter_eq_left.mpr (inter_subset_right.trans (subset_insert _ _))]
      exact e
    have ef : swapPt i j (a ∩ J) = a ∩ J := swap_fixed (by simp [hi,hj])
    exact ha _ (swap_reflect m (by rwa [ef])) _ inter_subset_left
  have hua : u ∈ a := by
    by_contra hn
    rw [inter_insert_of_notMem hn] at h
    exact e h
  rw [inter_insert_of_mem hua,card_insert_of_notMem (by simp [hu])] at h
  have seed : Seed J k (a ∩ J) := ⟨inter_subset_right,by omega⟩
  exact ha _ (hall _ seed) _ (insert_subset hua inter_subset_left)

theorem reverse_shift (ht : 2 ≤ t) (hij : i < j) (ha : Increasing A) (hb : Increasing B)
    (h : Cross t (A,B)) (hc : Block t (shift i j A,shift i j B)) : Block t (A,B) := by
  obtain ⟨I,r,s,hI,he⟩ := hc
  have ea : shift i j A = threshold (t+s) I :=
    (congrArg Prod.fst he).trans (as_row (by omega)).symm
  have eb : shift i j B = threshold (t+r) I :=
    (congrArg Prod.snd he).trans (as_row (by omega)).symm
  have done (U : Point n) (hu : U.card = t+r+s)
      (h₁ : A = threshold (t+s) U) (h₂ : B = threshold (t+r) U) : Block t (A,B) :=
    ⟨U,r,s,hu,Prod.ext (h₁.trans (as_row (by omega))) (h₂.trans (as_row hu))⟩
  by_cases e : i ∈ I ∧ j ∉ I
  · let J := I.erase i
    have hi : i ∉ J := notMem_erase _ _
    have hj : j ∉ J := by simp [J,e.2]
    have ei : insert i J = I := insert_erase e.1
    rw [← ei] at ea eb hI
    rw [card_insert_of_notMem hi] at hI
    let k := t+s-1
    let l := t+r-1
    have hk : k+1 = t+s := by unfold k; omega
    have hl : l+1 = t+r := by unfold l; omega
    have hc : J.card + t = k+l + 1 := by omega
    obtain ⟨a,ha'⟩ := seed_exists (show k ≤ J.card by omega)
    have ca := fun a (h : Seed J k a) => seed_choice hi hj h hk ea
    have cb := fun a (h : Seed J l a) => seed_choice hi hj h hl eb
    rcases ca a ha' with m | m
    · obtain ⟨ma,mb⟩ := seeds_force hi hj hij.ne h hc ht ca (by omega) cb ha' m
      exact done (insert i J) (by rwa [card_insert_of_notMem hi])
        (seed_block hi hj hi hk (by omega) ha ea ma) (seed_block hi hj hi hl (by omega) hb eb mb)
    · obtain ⟨ma,mb⟩ := seeds_force hj hi hij.ne' h hc ht (fun a ha => (ca a ha).symm)
        (by omega) (fun a ha => (cb a ha).symm) ha' m
      exact done (insert j J) (by rwa [card_insert_of_notMem hj])
        (seed_block hi hj hj hk (by omega) ha ea ma) (seed_block hi hj hj hl (by omega) hb eb mb)
  · exact done I hI (shift_block_fixed (by omega) ea e) (shift_block_fixed (by omega) eb e)
end CrossBiased.Reverse

namespace CrossBiased
variable {n t : ℕ} {p q : ℝ}

theorem block_chain (hd : Domain n t p q) (ht : 2 ≤ t) {R U : Rows n}
    (hw : Wins t p q R) (hb : Block t R) (hi : Relation.ReflTransGen (Inverse t) R U) :
    Block t U := by
  induction hi with
  | refl => exact hb
  | @tail V W h step ih =>
    have hv := inverse_chain hw h
    have hW := inverse_chain hv (.single step)
    have hs : Domain n t q p := by
      obtain ⟨a,b,c,d,e,f⟩ := hd
      exact ⟨a,b,e,f,c,d⟩
    obtain ⟨_,i,j,hij,e⟩ := (inverse_iff hd.1 hv.1).mp step
    exact Reverse.reverse_shift ht hij (wins_increasing hd hW)
      (wins_increasing hs (wins_symm hW)) hW.1 (e ▸ ih)

theorem block_of_shifted (hd : Domain n t p q) (ht : 2 ≤ t)
    (classify : ∀ R : Rows n, Shifted R.1 → Shifted R.2 → Wins t p q R → Block t R) :
    ∃ w, IsGreatest (blocks n t p q) w ∧ IsGreatest (products n t p q) w ∧
      ∀ R : Rows n, Wins t p q R ↔ Block t R ∧ score p q R = w := by
  have all (T : Rows n) (hw : Wins t p q T) : Block t T := by
    obtain ⟨R,ha,hb,hr,hi⟩ := (shifted_reduction hd).mp hw
    exact block_chain hd ht hr (classify R ha hb hr) hi
  obtain ⟨w,h⟩ := products_max n t p q
  obtain ⟨R,hR,rfl⟩ := h.1
  refine ⟨_,⟨block_score (all R ⟨hR,h⟩),fun _ hx => h.2 (table_lower (.inl hx))⟩,h,?_⟩
  exact fun T => ⟨fun hw => ⟨all _ hw,hw.2.unique h⟩,
    fun ⟨hb,he⟩ => ⟨block_cross hb,by rwa [he]⟩⟩
end CrossBiased
