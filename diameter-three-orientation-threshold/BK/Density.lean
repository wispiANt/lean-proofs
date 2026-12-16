module

public import BK.Paths

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n t : ℕ} {G : Graph n} {a b x y : V n} {H A B : Finset (V n)}

lemma adjNe (h : G.adj a b) : a ≠ b := by rintro rfl; exact G.loop _ h

lemma crossCost (ha : A ⊆ H) (hb : B ⊆ H) (hd : Disjoint A B)
    (h : ∀ i ∈ A, ∀ j ∈ B, ¬G.adj i j) :
    2 * (A.card * B.card) ≤ cost G H := by
  have aux (X Y : Finset (V n)) (hy : Y ⊆ H) (d : Disjoint X Y)
      (k : ∀ i ∈ X, ∀ j ∈ Y, ¬ G.adj i j) :
      X.card * Y.card ≤ ∑ i ∈ X, (miss G H i).card := by
    rw [show X.card * Y.card = ∑ _i ∈ X, Y.card by simp [nsmul_eq_mul]]
    apply sum_le_sum
    intro i hi
    apply card_le_card
    intro j hj
    exact mem_miss.mpr ⟨hy hj,fun e => disjoint_left.mp d hi (e ▸ hj),k i hi j hj⟩
  have h₁ := aux A B hb hd h
  have h₂ := aux B A ha hd.symm (fun i hi j hj e => h j hj i hi (G.sym e))
  rw [Nat.mul_comm B.card] at h₂
  have h₃ : (∑ i ∈ A ∪ B, (miss G H i).card) ≤ cost G H :=
    sum_le_sum_of_subset (union_subset ha hb)
  rw [sum_union hd] at h₃
  omega

/-- The remaining neighborhoods give more ordered nonloop pairs than the entire
missing incidence budget. Discarding two vertices per trial ensures disjointness. -/
lemma dense (hn : RangeOK n t) (h : cost G univ + 14 ≤ 4*n)
    (hd : ∀ a, n ≤ 16*(nb G univ a).card) : Wins G := by
  let R : Reln n := fun _ _ => False
  obtain ⟨f,hf⟩ := simultaneous hn (fun a b f => Three (orient G R f) a b) (by
    intro a b
    by_cases e : a = b
    · exact .inl fun _ => .inl (.inl e)
    right
    intro S hs aa bb
    let A := nb G univ a \ insert b S
    let B := nb G univ b \ insert a S
    have ha : n ≤ 33*A.card := by
      have := card_le_card_sdiff_add_card (s := nb G univ a) (t := insert b S)
      have := cap b S
      have := hn.large
      have := hn.trials
      have := hd a
      unfold A
      omega
    have hb : n ≤ 33*B.card := by
      have := card_le_card_sdiff_add_card (s := nb G univ b) (t := insert a S)
      have := cap a S
      have := hn.large
      have := hn.trials
      have := hd b
      unfold B
      omega
    have ex : ∃ c ∈ A, ∃ d ∈ B, G.adj c d := by
      by_contra! no
      have l : A.card * (B.card - 1) ≤ cost G univ := by
        have sub : (∑ c ∈ A, (miss G univ c).card) ≤ cost G univ :=
          sum_le_sum_of_subset (subset_univ _)
        apply le_trans _ sub
        rw [show A.card * (B.card - 1) = ∑ _i ∈ A, (B.card - 1) by simp [nsmul_eq_mul]]
        apply sum_le_sum
        intro c hc
        have sb : B.erase c ⊆ miss G univ c := by
          intro d hd'
          obtain ⟨i,j⟩ := mem_erase.mp hd'
          exact mem_miss.mpr ⟨mem_univ _,i,no c hc d j⟩
        have := card_le_card sb
        rw [card_erase_eq_ite] at this
        split at this <;> omega
      have := hn.large
      have he : 140 ≤ B.card - 1 := by omega
      have := Nat.mul_le_mul_left A.card he
      omega
    obtain ⟨c,hc,d,hd',cd⟩ := ex
    simp [A] at hc
    simp [B] at hd'
    apply trial3 aa bb hc.2.2 hd'.2.2 (adjNe hc.1) (Ne.symm hd'.2.1)
      (Ne.symm hc.2.1) (adjNe hd'.1) e
    exact fun f i j k => .inr ⟨c,⟨hc.1,.inr ⟨id,i⟩⟩,
      .inr (.inr ⟨d,⟨cd,.inr ⟨id,j (adjNe cd)⟩⟩,⟨G.sym hd'.1,.inr ⟨id,k⟩⟩⟩)⟩)
  exact ⟨_,oriented G (R := R) (fun _ _ h => h.elim) f,hf⟩

def common (G : Graph n) (H : Finset (V n)) (a b : V n) :=
  nb G H a ∩ nb G H b

lemma comBound (ha : a ∈ H) (hb : b ∈ H) (hne : a ≠ b) :
    H.card + (if G.adj a b then 0 else 2) ≤
    (common G H a b).card + (miss G H a).card + (miss G H b).card + 2 := by
  have h := card_union_add_card_inter (nb G H a) (nb G H b)
  have := deg (G := G) ha
  have := deg (G := G) hb
  unfold common
  split
  · have s : nb G H a ∪ nb G H b ⊆ H := by simp [subset_iff]; grind
    have := card_le_card s
    omega
  · next no =>
    have s : nb G H a ∪ nb G H b ⊆ (H.erase a).erase b := by
      intro z hz
      simp at *
      grind [Graph.loop,Graph.sym]
    have := card_le_card s
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hb⟩),card_erase_of_mem ha] at this
    have := card_pos.mpr (show (H.erase a).Nonempty from ⟨b,mem_erase.mpr ⟨hne.symm,hb⟩⟩)
    rw [card_erase_of_mem ha] at this
    omega

def Good (G : Graph n) (H : Finset (V n)) (a b : V n) :=
  a = b ∨ n ≤ 16*(common G H a b).card

lemma goodSym (h : Good G H a b) : Good G H b a := by
  simpa [Good,common,inter_comm,eq_comm] using h

/-- Prescriptions inside H involve only vertices of B. Avoid all of B when
choosing a common neighbor for a good pair. -/
lemma core (hn : RangeOK n t) (G : Graph n) (H : Finset (V n))
    {R : Reln n} (hr : Anti R) (B : Finset (V n)) (small : B.card ≤ 4)
    (supp : ∀ a ∈ H, ∀ b ∈ H, R a b → a ∈ B ∧ b ∈ B) :
    ∃ D, Orients G D ∧ (∀ a b, G.adj a b → R a b → D a b) ∧
      ∀ a ∈ H, ∀ b ∈ H, Good G H a b → Two D a b := by
  obtain ⟨D,o,r,k⟩ := extend hn G hr (fun a b => a ∈ H ∧ b ∈ H ∧ Good G H a b) (by
    rintro a b ⟨ha,hb,hg⟩ ne S hs
    have := hg.resolve_left ne
    obtain ⟨c,hc,cs⟩ := pick (A := common G H a b) (B := S ∪ B) (by
      have := card_union_le S B
      have := hn.large
      have := hn.trials
      omega)
    simp [common] at hc
    simp at cs
    exact ⟨c,cs.1,hc.1.2,hc.2.2,fun e => cs.2 (supp c hc.1.1 a ha e).1,
      fun e => cs.2 (supp b hb c hc.1.1 e).2⟩)
  exact ⟨D,o,r,fun a ha b hb g => k a b ⟨ha,hb,g⟩⟩
