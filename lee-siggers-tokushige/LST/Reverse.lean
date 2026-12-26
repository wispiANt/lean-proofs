module

public import LST.Shift
public import LST.Blocks
public import LST.Endpoint

@[expose] public section

open Finset
namespace LST
variable {n t r k : ℕ} {A B : Family n} {i j : Fin n} {a b I J : Point n}

theorem swap_reflect (ha : a ∈ shift i j A) (hb : swapPt i j a ∈ shift i j A) : a ∈ A := by
  by_contra hn
  obtain ⟨_,hj,_⟩ := new_mem ha hn
  rw [shift_mem, ite_eq_right (by simp [hj]),swap_swap] at hb
  exact hn hb.2

theorem shift_block_eq (hI : I.card = t+2*r) (hJ : J.card = t+2*r)
    (he : shift i j A = block t r I) (hsub : block t r J ⊆ A) : A = block t r J := by
  have hm := shift_measure (1/2) A i j
  rw [he,block_measure _ hI,← block_measure _ hJ,half_measure,half_measure] at hm
  have hc : ((block t r J).card : ℝ) = A.card := mul_right_cancel₀ (by positivity) hm
  exact (eq_of_subset_of_card_le hsub (by exact_mod_cast hc.ge)).symm

theorem shift_block_fixed (hI : I.card = t+2*r) (he : shift i j A = block t r I)
    (h : ¬(i ∈ I ∧ j ∉ I)) : A = block t r I := by
  apply shift_block_eq hI hI he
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

theorem common_neighbor (hj : J.card + 1 ≤ 2*k) (ha : Seed J k a) (hb : Seed J k b)
    (hd : (a \ b).card ≤ 1) :
    ∃ c, Seed J k c ∧ a ∪ c = J ∧ b ∪ c = J := by
  have hi : a ∩ b ⊆ J := inter_subset_left.trans ha.1
  have hl : (J \ (a ∩ b)).card ≤ k := by
    rw [card_sdiff_of_subset hi]
    have := card_sdiff_add_card_inter a b
    have := ha.2
    omega
  obtain ⟨c,hc,hcJ,ec⟩ := exists_subsuperset_card_eq sdiff_subset hl (ha.2 ▸ card_le_card ha.1)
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
    (hk : k+1 = t+r) (he : shift i j A = block t r (insert i J)) :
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
  rwa [shift_mem,ite_eq_left (mem_insert_self _ _),e] at m

theorem seed_agree {u v : Fin n} (hu : u ∉ J) (hv : v ∉ J) (hne : u ≠ v)
    (h : Cross t A B) (hc : J.card + t = 2*k + 1)
    (ha : Seed J k a) (hb : Seed J k b) (he : a ∪ b = J)
    (hma : insert u a ∈ A) (hmb : insert v b ∈ B) : False := by
  have hh := h _ hma _ hmb
  have hub : u ∉ b := fun e => hu (hb.1 e)
  have hva : v ∉ a := fun e => hv (ha.1 e)
  rw [insert_inter_of_notMem (by simp [hne,hub]),inter_insert_of_notMem hva] at hh
  have hd := card_union_add_card_inter a b
  rw [he,ha.2,hb.2] at hd
  omega

theorem seeds_force {u v : Fin n} (hu : u ∉ J) (hv : v ∉ J) (hne : u ≠ v)
    (h : Cross t A B) (hc : J.card + t = 2*k + 1) (ht : 2 ≤ t)
    (ca : ∀ a, Seed J k a → insert u a ∈ A ∨ insert v a ∈ A)
    (cb : ∀ b, Seed J k b → insert u b ∈ B ∨ insert v b ∈ B)
    (ha : Seed J k a) (hm : insert u a ∈ A) :
    (∀ b, Seed J k b → insert u b ∈ A) ∧ (∀ b, Seed J k b → insert u b ∈ B) := by
  have all (b : Point n) (hb : Seed J k b) : insert u b ∈ A := by
    refine seed_connected (fun c => insert u c ∈ A) ?_ ha hb hm
    intro x y hx hy hd mx
    obtain ⟨c,hc',ex,ey⟩ := common_neighbor (by omega) hx hy hd
    have mc := (cb c hc').resolve_right (seed_agree hu hv hne h hc hx hc' ex mx)
    exact (ca y hy).resolve_right
      (seed_agree hu hv hne h.symm hc hc' hy (by rwa [union_comm]) mc)
  refine ⟨all, fun b hb => ?_⟩
  obtain ⟨c,hc',e,_⟩ := common_neighbor (by omega) hb hb (by simp)
  exact (cb b hb).resolve_right (seed_agree hu hv hne h hc hc' hb
    (by rwa [union_comm]) (all _ hc'))

theorem seed_block {u : Fin n} (hi : i ∉ J) (hj : j ∉ J) (hu : u ∉ J)
    (hc : J.card+1 = t+2*r) (hk : k+1 = t+r) (ha : Increasing A)
    (he : shift i j A = block t r (insert i J))
    (hall : ∀ a, Seed J k a → insert u a ∈ A) :
    A = block t r (insert u J) := by
  apply shift_block_eq (by rwa [card_insert_of_notMem hi]) (by rwa [card_insert_of_notMem hu]) he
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
    (h : Cross t A B) (hc : Common t r (shift i j A) (shift i j B)) : Common t r A B := by
  obtain ⟨I,hI,ea,eb⟩ := hc
  by_cases e : i ∈ I ∧ j ∉ I
  · let J := I.erase i
    have hi : i ∉ J := notMem_erase _ _
    have hj : j ∉ J := by simp [J,e.2]
    have ei : insert i J = I := insert_erase e.1
    rw [← ei] at ea eb hI
    rw [card_insert_of_notMem hi] at hI
    let k := t+r-1
    have hk : k+1 = t+r := by unfold k; omega
    have hc : J.card + t = 2*k + 1 := by omega
    obtain ⟨a,ha'⟩ := seed_exists (show k ≤ J.card by omega)
    have ca := fun a (h : Seed J k a) => seed_choice hi hj h hk ea
    have cb := fun a (h : Seed J k a) => seed_choice hi hj h hk eb
    rcases ca a ha' with m | m
    · obtain ⟨ma,mb⟩ := seeds_force hi hj hij.ne h hc ht ca cb ha' m
      exact ⟨insert i J,by rwa [card_insert_of_notMem hi],
        seed_block hi hj hi hI hk ha ea ma,seed_block hi hj hi hI hk hb eb mb⟩
    · obtain ⟨ma,mb⟩ := seeds_force hj hi hij.ne' h hc ht (fun a ha => (ca a ha).symm)
        (fun a ha => (cb a ha).symm) ha' m
      exact ⟨insert j J,by rwa [card_insert_of_notMem hj],
        seed_block hi hj hj hI hk ha ea ma,seed_block hi hj hj hI hk hb eb mb⟩
  · exact ⟨I,hI,shift_block_fixed hI ea e,shift_block_fixed hI eb e⟩
end LST
