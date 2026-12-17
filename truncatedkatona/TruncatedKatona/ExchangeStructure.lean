module
public import TruncatedKatona.Shift
public import Mathlib.Tactic.Ring
public import TruncatedKatona.Endpoint
public import TruncatedKatona.Exchange

@[expose] public section

open Finset
namespace TruncatedKatona
namespace Structural
variable {n t k : ℕ} {F : Family n} {S A B : Finset (Fin n)} {b : Fin n}

structure Maximal (F : Family n) (t k : ℕ) : Prop where
  adm : Admissible t k F
  max : ∀ G : Family n, Admissible t k G → G.card ≤ F.card
  shift : ∀ A ∈ F, ∀ a b : Fin n, a < b → b ∈ A → a ∉ A → insert a (A.erase b) ∈ F

theorem Maximal.add (m : Maximal F t k) (hk : A.card ≤ k) (ht : t ≤ A.card)
    (hm : ∀ B ∈ F, t ≤ (A ∩ B).card) : A ∈ F := by
  by_contra hn
  have h := m.max (insert A F) (by
    constructor
    · intro C hc
      rcases mem_insert.mp hc with rfl|h
      · exact hk
      exact m.adm.1 _ h
    intro C hc D hd
    rcases mem_insert.mp hc with rfl|hC <;> rcases mem_insert.mp hd with rfl|hD
    · simpa using ht
    · exact hm _ hD
    · rw [inter_comm]; exact hm _ hC
    · exact m.adm.2 _ hC _ hD)
  rw [card_insert_of_notMem hn] at h
  omega

def Good (F : Family n) (t : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ ((A ∩ S).card + (B ∩ S).card - S.card) + ((A ∩ B) \ S).card

lemma lower (A B S : Finset (Fin n)) :
    ((A ∩ S).card + (B ∩ S).card - S.card) + ((A ∩ B) \ S).card ≤ (A ∩ B).card := by
  have hu := card_le_card (show (A ∩ S) ∪ (B ∩ S) ⊆ S by grind)
  have hi := card_union_add_card_inter (A ∩ S) (B ∩ S)
  rw [show (A ∩ S) ∩ (B ∩ S) = (A ∩ B) ∩ S by ext; grind] at hi
  have := card_sdiff_add_card_inter (A ∩ B) S
  omega

lemma good_closed (m : Maximal F t k) (g : Good F t S) (ha : A ∈ F)
    (h₁ : (A ∩ S).card ≤ (B ∩ S).card) (h₂ : A \ S ⊆ B \ S) (h₃ : B.card ≤ k) :
    B ∈ F := by
  have hh := card_le_card h₂
  have he := card_sdiff_add_card_inter A S
  have hf := card_sdiff_add_card_inter B S
  have ht : t ≤ A.card := by simpa using m.adm.2 _ ha _ ha
  refine m.add h₃ (by omega) ?_
  intro C hc
  apply le_trans _ (lower _ _ S)
  have hl := g _ ha _ hc
  have hle := card_le_card (show (A ∩ C) \ S ⊆ (B ∩ C) \ S by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp (h₂ (mem_sdiff.mpr
      ⟨(mem_inter.mp hx).1,hn⟩))).1,(mem_inter.mp hx).2⟩,hn⟩)
  omega

def pref (n i : ℕ) := (univ : Finset (Fin n)).filter (fun x => x.val < i)

lemma firstFailure (m : Maximal F t k) (hn : t ≤ n) (ht : 2 ≤ t)
    (h : ¬ F ⊆ katona n t k) :
    ∃ b : Fin n, Good F t (Iio b) ∧ ¬ Good F t (insert b (Iio b)) := by
  classical
  have hg : ¬ Good F t (pref n n) := by
    intro g
    rw [show pref n n = univ by ext; simp [pref]] at g
    apply h
    intro A ha
    have hb := g _ ha _ ha
    simp [sdiff_eq_empty_iff_subset.mpr (subset_univ A)] at hb
    rcases parity hn with he|ho
    · exact mem_katona.mpr ⟨m.adm.1 _ ha, by rw [even_core he, inter_univ]; omega⟩
    · exact large hn (by omega) (m.adm.1 _ ha)
  have ex : ∃ i, ¬ Good F t (pref n i) := ⟨n,hg⟩
  let l := Nat.find ex
  have hbad : ¬ Good F t (pref n l) := Nat.find_spec ex
  have hln : l ≤ n := Nat.find_min' ex hg
  have hl : 0 < l := by
    by_contra! e
    apply hbad
    intro A ha B hb
    simpa [pref, show l = 0 by omega] using m.adm.2 _ ha _ hb
  let b : Fin n := ⟨l-1,by omega⟩
  have he : pref n l = insert b (Iio b) := by
    ext i
    simp only [pref, mem_filter, mem_univ, true_and, mem_insert, mem_Iio, Fin.ext_iff, Fin.lt_def,b]
    omega
  rw [he] at hbad
  refine ⟨b,?_,hbad⟩
  rw [show Iio b = pref n (l-1) by ext; simp [pref, Fin.lt_def,b]]
  exact not_not.mp (Nat.find_min ex (show l-1 < l by omega))

lemma inter_ins (A S : Finset (Fin n)) (b : Fin n) (hb : b ∉ S) :
    (A ∩ insert b S).card = (A ∩ S).card + if b ∈ A then 1 else 0 := by
  split
  · rw [show A ∩ insert b S = insert b (A ∩ S) by ext; grind, card_insert_of_notMem (by grind)]
  · rw [show A ∩ insert b S = A ∩ S by ext; grind, add_zero]

lemma stronger (m : Maximal F t k) (g : Good F t (Iio b))
    (ha : A ∈ F) (hb : B ∈ F) (hba : b ∉ A) (hbb : b ∉ B)
    (h : 0 < ((A ∩ B) \ Iio b).card) :
    t + 1 ≤ ((A ∩ Iio b).card + (B ∩ Iio b).card - (Iio b).card) +
      ((A ∩ B) \ Iio b).card := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  have hbx : b < x := by
    have hn := (mem_sdiff.mp hx).2
    rw [mem_Iio] at hn
    have hne : b ≠ x := by rintro rfl; exact hba (mem_inter.mp (mem_sdiff.mp hx).1).1
    exact lt_of_le_of_ne (le_of_not_gt hn) hne
  have hx' : x ∉ Iio b := (mem_sdiff.mp hx).2
  have hbi : b ∉ Iio b := by simp
  have hc := g _ (m.shift A ha b x hbx (mem_inter.mp (mem_sdiff.mp hx).1).1 hba) _ hb
  rw [show insert b (A.erase x) ∩ Iio b = A ∩ Iio b by ext; grind,
    show (insert b (A.erase x) ∩ B) \ Iio b = ((A ∩ B) \ Iio b).erase x by ext; grind,
    card_erase_of_mem hx] at hc
  omega

lemma badPair (m : Maximal F t k) (g : Good F t (Iio b))
    (h : ¬ Good F t (insert b (Iio b))) :
    ∃ A ∈ F, ∃ B ∈ F, b ∉ A ∧ b ∉ B ∧ (A ∩ Iio b).card + (B ∩ Iio b).card =
      (Iio b).card + t ∧ ((A ∩ B) \ Iio b) = ∅ := by
  unfold Good at h
  push Not at h
  obtain ⟨A,ha,B,hb,h⟩ := h
  have hi : b ∉ Iio b := by simp
  have h₀ := g A ha B hb
  rw [inter_ins _ _ _ hi, inter_ins _ _ _ hi, card_insert_of_notMem hi, sdiff_insert] at h
  by_cases hba : b ∈ A
  · by_cases hbb : b ∈ B
    · rw [ite_eq_left hba,ite_eq_left hbb,card_erase_of_mem (by grind)] at h
      have hs : (A ∩ Iio b).card < (Iio b).card := by omega
      obtain ⟨a,hax,hna⟩ := exists_mem_notMem_of_card_lt_card hs
      have hna' : a ∉ A := fun hn => hna (mem_inter.mpr ⟨hn,hax⟩)
      have hg := g _ (m.shift _ ha a b (mem_Iio.mp hax) hba hna') _ hb
      rw [show insert a (A.erase b) ∩ Iio b = insert a (A ∩ Iio b) by ext; grind,
        card_insert_of_notMem hna,
        show (insert a (A.erase b) ∩ B) \ Iio b = ((A ∩ B) \ Iio b).erase b by ext; grind,
        card_erase_of_mem (by grind)] at hg
      omega
    · rw [ite_eq_left hba,ite_eq_right hbb,erase_eq_of_notMem (by grind)] at h
      omega
  by_cases hbb : b ∈ B
  · rw [ite_eq_right hba,ite_eq_left hbb,erase_eq_of_notMem (by grind)] at h
    omega
  rw [ite_eq_right hba,ite_eq_right hbb,erase_eq_of_notMem (by grind)] at h
  have he : ((A ∩ B) \ Iio b).card = 0 := by
    by_contra! e
    have := stronger m g ha hb hba hbb (Nat.pos_of_ne_zero e)
    omega
  exact ⟨A,ha,B,hb,hba,hbb,by omega,card_eq_zero.mp he⟩

abbrev s (b : Fin n) := (Iio b).card
def T (b : Fin n) := (insert b (Iio b))ᶜ

def W (F : Family n) (b : Fin n) (t i : ℕ) : Family n :=
  univ.filter fun X => ∃ A ∈ F, b ∉ A ∧ (A ∩ Iio b).card = i ∧ A \ Iio b = X ∧
    ∃ B ∈ F, b ∉ B ∧ i + (B ∩ Iio b).card = s b + t ∧ ((A ∩ B) \ Iio b) = ∅

variable {i j : ℕ} {X Y : Finset (Fin n)} {H D : Family n}

lemma mem_W : X ∈ W F b t i ↔
    ∃ A ∈ F, b ∉ A ∧ (A ∩ Iio b).card = i ∧ A \ Iio b = X ∧
    ∃ B ∈ F, b ∉ B ∧ i + (B ∩ Iio b).card = s b + t ∧ ((A ∩ B) \ Iio b) = ∅ := by
  simp [W]

lemma W_sub (hx : X ∈ W F b t i) : X ⊆ T b := by
  obtain ⟨A,_,ha,_,rfl,_⟩ := mem_W.mp hx
  unfold T
  intro z hz
  rw [mem_compl]
  grind

lemma W_rank (hx : X ∈ W F b t i) : t ≤ i ∧ i ≤ s b := by
  obtain ⟨A,_,_,hA,_,B,_,_,hB,_⟩ := mem_W.mp hx
  have h₁ := card_le_card (show A ∩ Iio b ⊆ Iio b by grind)
  have h₂ := card_le_card (show B ∩ Iio b ⊆ Iio b by grind)
  unfold s at *
  omega

def block (b : Fin n) (i : ℕ) (H : Family n) :=
  (univ : Family n).filter fun A => (A ∩ Iio b).card = i ∧ A \ Iio b ∈ H

lemma mem_block : A ∈ block b i H ↔ (A ∩ Iio b).card = i ∧ A \ Iio b ∈ H := by
  simp [block]

lemma card_block (hd : ∀ X ∈ H, Disjoint X (Iio b)) :
    (block b i H).card = (s b).choose i * H.card := by
  unfold s
  rw [← card_powersetCard, ← card_product]
  refine card_bij (fun A _ => (A ∩ Iio b,A \ Iio b)) ?_ ?_ ?_
  · intro A ha
    obtain ⟨hi,hx⟩ := mem_block.mp ha
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hi⟩,hx⟩
  · intro A _ B _ e
    simp only [Prod.mk.injEq] at e
    ext x
    have ha := Finset.ext_iff.mp e.1 x
    have hb := Finset.ext_iff.mp e.2 x
    grind
  · rintro ⟨P,X⟩ hp
    obtain ⟨hp,hx⟩ := mem_product.mp hp
    obtain ⟨hs,hi⟩ := mem_powersetCard.mp hp
    have h := disjoint_left.mp (hd _ hx)
    change P ⊆ Iio b at hs
    have h₁ : (P ∪ X) ∩ Iio b = P := by ext; grind
    have h₂ : (P ∪ X) \ Iio b = X := by ext; grind
    exact ⟨P ∪ X,mem_block.mpr (by rw [h₁,h₂]; exact ⟨hi,hx⟩), Prod.ext h₁ h₂⟩

def swaps (b : Fin n) (i : ℕ) (H : Family n) :=
  block b (i-1) (H.image (insert b))

lemma card_old (hd : D ⊆ W F b t j) :
    (block b j D).card = (s b).choose j * D.card := by
  apply card_block
  intro X hx
  have h := W_sub (hd hx)
  exact disjoint_left.mpr fun z hz h' => mem_compl.mp (h hz) (mem_insert_of_mem h')

lemma card_new (hh : H ⊆ W F b t i) :
    (swaps b i H).card = (s b).choose (i-1) * H.card := by
  have ht (X : Finset (Fin n)) (hx : X ∈ H) : b ∉ X :=
    fun he => mem_compl.mp (W_sub (hh hx) he) (mem_insert_self _ _)
  unfold swaps
  rw [card_block,card_image_of_injOn]
  · intro X hx Y hy e
    have ha := ht X hx
    have hb := ht Y hy
    simpa [erase_insert ha,erase_insert hb] using congrArg (fun Z : Finset (Fin n) => Z.erase b) e
  · intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    have h := W_sub (hh hy)
    apply disjoint_left.mpr
    intro z hz hz'
    rcases mem_insert.mp hz with rfl|hY
    · simp at hz'
    exact mem_compl.mp (h hY) (mem_insert_of_mem hz')

lemma swap_data (m : Maximal F t k) (g : Good F t (Iio b)) (ht : 2 ≤ t)
    (hh : H ⊆ W F b t i) (ha : A ∈ swaps b i H) :
    A.card ≤ k ∧ A ∉ F ∧ ∃ C ∈ F, b ∉ C ∧ (C ∩ Iio b).card = i ∧
      C \ Iio b ∈ H ∧ A \ Iio b = insert b (C \ Iio b) := by
  obtain ⟨hi,hx⟩ := mem_block.mp ha
  obtain ⟨X,hX,e⟩ := mem_image.mp hx
  have hti := (W_rank (hh hX)).1
  obtain ⟨C,hc,hn,hci,rfl,B,hb,hbn,hbi,he⟩ := mem_W.mp (hh hX)
  refine ⟨?_,?_,C,hc,hn,hci,hX,e.symm⟩
  · have h₁ := card_sdiff_add_card_inter A (Iio b)
    rw [← e,card_insert_of_notMem (by grind)] at h₁
    have h₂ := card_sdiff_add_card_inter C (Iio b)
    have h₃ := m.adm.1 _ hc
    omega
  · intro haf
    have h := g _ haf _ hb
    have ez : (A ∩ B) \ Iio b = (C ∩ B) \ Iio b := by
      ext z
      have := Finset.ext_iff.mp e z
      grind
    rw [ez,he,card_empty] at h
    unfold s at hbi
    omega

lemma tight (m : Maximal F t k) (g : Good F t (Iio b)) (ht : 2 ≤ t)
    (ha : A ∈ F) (hb : B ∈ F) (hba : b ∉ A) (hbb : b ∉ B)
    (h : ((A ∩ Iio b).card + (B ∩ Iio b).card - (Iio b).card) +
      ((A ∩ B) \ Iio b).card ≤ t) :
    (A ∩ Iio b).card + (B ∩ Iio b).card = (Iio b).card + t ∧
      ((A ∩ B) \ Iio b) = ∅ ∧ Disjoint (A \ Iio b) (B \ Iio b) := by
  have h₀ := g _ ha _ hb
  have he : ((A ∩ B) \ Iio b).card = 0 := by
    by_contra! e
    have := stronger m g ha hb hba hbb (Nat.pos_of_ne_zero e)
    omega
  refine ⟨by omega,card_eq_zero.mp he,disjoint_iff_inter_eq_empty.mpr ?_⟩
  rw [← card_eq_zero.mp he]
  ext
  grind

lemma swap_old (m : Maximal F t k) (g : Good F t (Iio b)) (ht : 2 ≤ t)
    (hh : H ⊆ W F b t i) (hij : i + j = s b + t)
    (hd : ∀ X ∈ H, ∀ Y ∈ W F b t j, Disjoint X Y → Y ∈ D)
    (ha : A ∈ swaps b i H) (hb : B ∈ F \ block b j D) : t ≤ (A ∩ B).card := by
  obtain ⟨_,_,C,hc,hn,hi,hx,e⟩ := swap_data m g ht hh ha
  obtain ⟨hf,hno⟩ := mem_sdiff.mp hb
  have hg := g _ hc _ hf
  have hr := (mem_block.mp ha).1
  apply le_trans _ (lower _ _ (Iio b))
  by_contra! h
  by_cases hbb : b ∈ B
  · have he : (A ∩ B) \ Iio b = insert b ((C ∩ B) \ Iio b) := by
      ext z
      have h₀ := Finset.ext_iff.mp e z
      have : b ∉ Iio b := by simp
      grind
    rw [he,card_insert_of_notMem (by grind)] at h
    omega
  have he : (A ∩ B) \ Iio b = (C ∩ B) \ Iio b := by
    ext z
    have := Finset.ext_iff.mp e z
    grind
  rw [he] at h
  obtain ⟨h₁,h₂,h₃⟩ := tight m g ht hc hf hn hbb (by omega)
  unfold s at hij
  have hj : (B ∩ Iio b).card = j := by omega
  exact hno (mem_block.mpr ⟨hj, hd _ hx _ (mem_W.mpr ⟨B,hf,hbb,hj,rfl,C,hc,hn,
    by unfold s; omega, by rw [inter_comm,h₂]⟩) h₃⟩)

lemma swap_swap (m : Maximal F t k) (g : Good F t (Iio b)) (ht : 2 ≤ t)
    (hh : H ⊆ W F b t i) (hij : i + j = s b + t)
    (hmt : i = j → Exchange.Meets H)
    (ha : A ∈ swaps b i H) (hb : B ∈ swaps b i H) : t ≤ (A ∩ B).card := by
  obtain ⟨_,_,C,hc,hn,hi,hx,e⟩ := swap_data m g ht hh ha
  obtain ⟨_,_,D,hd,hn',hi',hy,e'⟩ := swap_data m g ht hh hb
  have hr := (mem_block.mp ha).1
  have hr' := (mem_block.mp hb).1
  apply le_trans _ (lower _ _ (Iio b))
  have he : (A ∩ B) \ Iio b = insert b ((C ∩ D) \ Iio b) := by
    ext z
    have h₁ := Finset.ext_iff.mp e z
    have h₂ := Finset.ext_iff.mp e' z
    grind
  rw [he,card_insert_of_notMem (by grind)]
  by_contra! h
  obtain ⟨h₁,_,h₃⟩ := tight m g ht hc hd hn hn' (by omega)
  unfold s at hij
  exact hmt (by omega) _ hx _ hy h₃

lemma compare (m : Maximal F t k) (g : Good F t (Iio b)) (ht : 2 ≤ t)
    (hh : H ⊆ W F b t i) (hij : i + j = s b + t) (hD : D ⊆ W F b t j)
    (hd : ∀ X ∈ H, ∀ Y ∈ W F b t j, Disjoint X Y → Y ∈ D)
    (hmt : i = j → Exchange.Meets H) :
    (s b).choose (i-1) * H.card ≤ (s b).choose j * D.card := by
  let U := F \ block b j D
  let V := swaps b i H
  have hdj : Disjoint U V := disjoint_left.mpr fun _ hu hv =>
    (swap_data m g ht hh hv).2.1 (mem_sdiff.mp hu).1
  have hc := m.max (U ∪ V) (by
    constructor
    · intro A ha
      rcases mem_union.mp ha with h|h
      · exact m.adm.1 _ (mem_sdiff.mp h).1
      exact (swap_data m g ht hh h).1
    intro A ha B hb
    rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with h'|h'
    · exact m.adm.2 _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp h').1
    · rw [inter_comm]; exact swap_old m g ht hh hij hd h' h
    · exact swap_old m g ht hh hij hd h h'
    · exact swap_swap m g ht hh hij hmt h h')
  rw [card_union_of_disjoint hdj] at hc
  have hu : F ⊆ U ∪ block b j D := by unfold U; grind
  have hle := (card_le_card hu).trans (card_union_le _ _)
  rw [← card_new hh, ← card_old hD]
  change V.card ≤ _
  omega

def TailGain (n t k : ℕ) : Prop :=
  ∀ (T : Finset (Fin n)) (W : Family n) (s p L : ℕ),
    W.Nonempty → W ⊆ T.powerset → T.Nonempty → T.card + s + 1 = n →
    t ≤ p → p ≤ s → 2*p = s+t → L + p = k →
    (∀ X ∈ W, X.card ≤ L) → (∀ X ∈ W, ∃ Y ∈ W, Disjoint X Y) →
    (∀ X ∈ W, ∀ Y ∈ W, ∀ Z : Finset (Fin n), X ⊆ Z → Z ⊆ T \ Y → Z.card ≤ L → Z ∈ W) →
    ∃ H ⊆ W, Exchange.Meets H ∧ s.choose p * W.card < (s.choose p + s.choose (p-1)) * H.card

lemma rank_lt (m : Maximal F t k) (g : Good F t (Iio b)) (ht : 2 ≤ t)
    (hx : X ∈ W F b t i) (hij : i + j = s b + t) (hne : i ≠ j) :
    i * ((s b).choose i * (W F b t i).card) <
    j * ((s b).choose j * (W F b t j).card) := by
  obtain ⟨hti,his⟩ := W_rank hx
  have hc := compare m g ht (Subset.refl (W F b t i)) hij
    (Subset.refl (W F b t j)) (fun _ _ _ hy _ => hy) (fun h => (hne h).elim)
  have hpos := (Nat.mul_pos (Nat.choose_pos (show i-1 ≤ s b by omega))
    (card_pos.mpr ⟨X,hx⟩)).trans_le hc
  have he : (s b).choose i * i = (s b).choose (i-1) * (s b + 1 - i) := by
    cases i with
    | zero => omega
    | succ i => simpa using Nat.choose_succ_right_eq (s b) i
  calc
    _ = ((s b).choose i * i) * (W F b t i).card := by ring
    _ = (s b + 1 - i) * ((s b).choose (i-1) * (W F b t i).card) := by rw [he]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hpos

lemma balanced (m : Maximal F t k) (g : Good F t (Iio b)) (ht : 2 ≤ t)
    (hx : X ∈ W F b t i) : 2*i = s b + t := by
  obtain ⟨A,ha,hba,hi,_,B,hb,hbb,hj,he⟩ := mem_W.mp hx
  have hy : B \ Iio b ∈ W F b t (B ∩ Iio b).card :=
    mem_W.mpr ⟨B,hb,hbb,rfl,rfl,A,ha,hba,by rw [hi,add_comm,hj],by rw [inter_comm,he]⟩
  by_contra h
  exact (rank_lt m g ht hx hj (by omega)).not_ge
    (rank_lt m g ht hy (j := i) (by omega) (by omega)).le

lemma partner (hp : 2*i = s b + t) (hx : X ∈ W F b t i) :
    ∃ Y ∈ W F b t i, Disjoint X Y := by
  obtain ⟨A,ha,hba,hi,rfl,B,hb,hbb,hj,he⟩ := mem_W.mp hx
  refine ⟨B \ Iio b,mem_W.mpr ⟨B,hb,hbb,by omega,rfl,A,ha,hba,
    by omega,by rw [inter_comm,he]⟩,disjoint_iff_inter_eq_empty.mpr ?_⟩
  rw [← he]
  ext
  grind

lemma W_size (m : Maximal F t k) (hx : X ∈ W F b t i) : X.card + i ≤ k := by
  obtain ⟨A,ha,_,hi,rfl,_⟩ := mem_W.mp hx
  rw [← hi,card_sdiff_add_card_inter]
  exact m.adm.1 _ ha

lemma interval (m : Maximal F t k) (g : Good F t (Iio b)) (hp : 2*i = s b + t)
    (hx : X ∈ W F b t i) (hy : Y ∈ W F b t i)
    (Z : Finset (Fin n)) (hxz : X ⊆ Z) (hzy : Z ⊆ T b \ Y) (hz : Z.card + i ≤ k) :
    Z ∈ W F b t i := by
  obtain ⟨A,ha,_,hi,rfl,_⟩ := mem_W.mp hx
  obtain ⟨B,hb,hbb,hj,rfl,_⟩ := mem_W.mp hy
  let C := (A ∩ Iio b) ∪ Z
  have hn (z : Fin n) (hz : z ∈ Z) : z ∉ insert b (Iio b) :=
    mem_compl.mp (mem_sdiff.mp (hzy hz)).1
  have hi' : C ∩ Iio b = A ∩ Iio b := by unfold C; ext; grind
  have ht' : C \ Iio b = Z := by unfold C; ext; grind
  have hc : C ∈ F := by
    apply good_closed m g ha (by rw [hi']) (by rw [ht']; exact hxz)
    rw [← card_sdiff_add_card_inter C (Iio b),hi',ht',hi]
    exact hz
  refine mem_W.mpr ⟨C,hc,by unfold C; grind,by rw [hi',hi],ht',B,hb,hbb,by omega,?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro z hm
  have hzc : z ∈ C \ Iio b := by grind
  rw [ht'] at hzc
  exact (mem_sdiff.mp (hzy hzc)).2 (by grind)

lemma T_card (b : Fin n) : (T b).card + s b + 1 = n := by
  have h := card_add_card_compl (insert b (Iio b))
  rw [Fintype.card_fin,card_insert_of_notMem (by simp)] at h
  unfold T s
  omega

lemma last (m : Maximal F t k) (g : Good F t (Iio b)) (ht : 2 ≤ t)
    (hx : X ∈ W F b t i) (hp : 2*i = s b + t) (he : ¬ (T b).Nonempty) :
    F ⊆ katona n t k := by
  have hT := T_card b
  have hs : (T b).card = 0 := by simpa [card_pos] using he
  have hsn : s b + 1 = n := by omega
  obtain ⟨hti,his⟩ := W_rank hx
  have hc : coreSize n t = s b := by unfold coreSize; omega
  have hc' : core n t = Iio b := by
    ext z
    simp [core,hc,s,Fin.card_Iio]
  have hxe := card_le_card (W_sub hx)
  obtain ⟨A,ha,_,hi,rfl,_⟩ := mem_W.mp hx
  intro B hb
  have g' := g _ ha _ hb
  have hle := card_le_card (show (A ∩ B) \ Iio b ⊆ A \ Iio b by grind)
  apply mem_katona.mpr
  refine ⟨m.adm.1 _ hb,?_⟩
  rw [hc,hc']
  unfold s at *
  omega

/-- A tail gain at every nonempty tail cube rules out any first failure of
prefix symmetry in a shifted maximum. -/
theorem upper (ht : 2 ≤ t) (hk : t ≤ k) (hn : k ≤ n) (tail : TailGain n t k) :
    Wins n t k := by
  obtain ⟨F,hf,hmax,hshift⟩ := shifted_max n t k
  have m : Maximal F t k := ⟨hf,hmax,hshift⟩
  refine ⟨hk,hn,admissible (hk.trans hn),fun G hg => (hmax G hg).trans (card_le_card ?_)⟩
  by_contra hbad
  obtain ⟨b,g,hb⟩ := firstFailure m (hk.trans hn) ht hbad
  obtain ⟨A,ha,B,hB,hba,hbb,hij,he⟩ := badPair m g hb
  let p := (A ∩ Iio b).card
  have hx : A \ Iio b ∈ W F b t p :=
    mem_W.mpr ⟨A,ha,hba,rfl,rfl,B,hB,hbb,hij,he⟩
  have hp := balanced m g ht hx
  obtain ⟨htp,hps⟩ := W_rank hx
  have hpk := W_size m hx
  have hT : (T b).Nonempty := by
    by_contra e
    exact hbad (last m g ht hx hp e)
  obtain ⟨H,hh,hm,hgain⟩ := tail (T b) (W F b t p) (s b) p (k-p)
    ⟨_,hx⟩ (fun _ hy => mem_powerset.mpr (W_sub hy)) hT (T_card b) htp hps hp
    (by omega) (fun X hX => by have := W_size m hX; omega)
    (fun _ hX => partner hp hX)
    (fun _ hX _ hY Z hxz hzy hz => interval m g hp hX hY Z hxz hzy (by omega))
  have hc := compare m g ht hh (j := p) (by omega)
    (show W F b t p \ H ⊆ W F b t p from sdiff_subset)
    (fun X hX Y hY hd => mem_sdiff.mpr ⟨hY, fun h => hm X hX Y h hd⟩)
    (fun _ => hm)
  rw [← card_sdiff_add_card_eq_card hh, Nat.mul_add, Nat.add_mul] at hgain
  omega

end Structural
end TruncatedKatona
