module

public import EK.TripleData
public import EK.ThreeCap
public import EK.Sharp

@[expose] public section


/-! The pair-free branch at k = 3. Nodes ask about a single triple.
A yes answer forces its entire lower ideal. A no answer deletes an upper
ideal from the possible triples. Each leaf exhibits distinct missing
four-sets by giving partitions of their complements into forced triples. -/

namespace EK.TripleTree
open Finset Three
abbrev Fam := Family 3
def fam (l : List T) : Fam := (l.map T.set).toFinset
lemma sep_iff (x y : T) : x.sep y ↔ Disjoint x.set y.set := by
  simp [T.sep, T.away, T.set, disjoint_insert_right, Fin.val_inj, ne_comm, and_assoc]

lemma lower {F : Fam} (hs : Shifted F) (x y : T) (h : x.le y) (hy : y.set ∈ F) :
    x.set ∈ F := by
  obtain ⟨a,b,c,ab,bc⟩ := y
  obtain ⟨i,j,k,ij,jk⟩ := x
  simp only [T.le, Bool.and_eq_true, decide_eq_true_eq, ← Fin.le_def] at h
  simp only [T.set] at hy ⊢
  obtain ⟨⟨ia,jb⟩,kc⟩ := h
  have ib := ia.trans_lt ab
  have ic := ib.trans bc
  have jc := jb.trans_lt bc
  have h1 : {i,b,c} ∈ F := by
    rcases ia.eq_or_lt with rfl|lt
    · exact hy
    have t := hs _ hy i a lt (by simp) (by simp [lt.ne,ib.ne,ic.ne])
    rwa [erase_insert (by simp [ab.ne,(ab.trans bc).ne])] at t
  have h2 : {i,j,c} ∈ F := by
    rcases jb.eq_or_lt with rfl|lt
    · exact h1
    have t := hs _ h1 j b lt (by simp) (by simp [lt.ne,ij.ne',jc.ne])
    rw [erase_insert_of_ne ib.ne, erase_insert (by simp [bc.ne]), insert_comm] at t
    exact t
  rcases kc.eq_or_lt with rfl|lt
  · exact h2
  have t := hs _ h2 k c lt (by simp) (by simp [lt.ne,jk.ne',(ij.trans jk).ne'])
  rw [erase_insert_of_ne ic.ne, erase_insert_of_ne jc.ne, erase_singleton,
    insert_comm k i, insert_comm k j] at t
  exact t

set_option maxRecDepth 10000 in
lemma all_eq : fam allT = powersetCard 3 univ := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      simp [T.set, x.ab.ne, x.bc.ne, (x.ab.trans x.bc).ne]⟩
  · rw [fam, List.toFinset_card_of_nodup nodup, List.length_map, card_powersetCard,
      card_univ, Fintype.card_fin]
    decide

lemma card_set (x : T) : x.set.card = 3 := by
  simp [T.set, x.ab.ne, x.bc.ne, (x.ab.trans x.bc).ne]

lemma missing_of_valid {F : Family 3} (hf : NoFour F) (hs : Shifted F)
    (L : List T) (hl : ∀ x ∈ L, x.set ∈ F) (w : Witness) (hw : valid L w) :
    Witness.rest w ∈ missing F := by
  obtain ⟨a,b,c⟩ := w
  simp only [valid, Bool.and_eq_true, sep_iff] at hw
  obtain ⟨⟨⟨⟨⟨ab,ac⟩,bc⟩,ha⟩,hb⟩,hc⟩ := hw
  have mem (x : T) (hx : L.any x.le) : x.set ∈ F := by
    obtain ⟨z,hz,hxz⟩ := List.any_eq_true.mp hx
    exact lower hs x z hxz (hl z hz)
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
    Counting.bad_rem hf (mem a ha) (mem b hb) (mem c hc)
      (by rw [card_set]; decide) (by rw [card_set]; decide) (by rw [card_set]; decide) ab ac bc⟩
  have abc := disjoint_union_left.mpr ⟨ac,bc⟩
  simp only [Witness.rest, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint abc,
    card_union_of_disjoint ab, card_set, card_univ, Fintype.card_fin]

theorem sound {F : Family 3} (hf : NoFour F) (hs : Shifted F)
    (cap : (missing F).card ≤ 35) (big : 122 + (missing F).card ≤ (level F 3).card)
    (t : Tree) (L U : List T) (hl : ∀ x ∈ L, x.set ∈ F) (hu : level F 3 ⊆ fam U)
    (hc : verify t L U) : False := by
  induction t generalizing L U with
  | leaf W =>
    simp only [verify, check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨hsize,hw⟩,hd⟩ := hc
    have sub : (W.map Witness.rest).toFinset ⊆ missing F := by
      intro X hX
      obtain ⟨w,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hX)
      exact missing_of_valid hf hs L hl w (hw _ h)
    have lo := card_le_card sub
    rw [List.toFinset_card_of_nodup hd, List.length_map] at lo
    have up := (card_le_card hu).trans (List.toFinset_card_le (U.map T.set))
    rw [List.length_map] at up
    omega
  | node x p q ih ip =>
    rw [verify, Bool.and_eq_true] at hc
    by_cases hx : x.set ∈ F
    · exact ih _ _ (by simpa only [List.forall_mem_cons] using And.intro hx hl) hu hc.1
    apply ip _ _ hl _ hc.2
    intro A ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hu ha))
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, ?_⟩, rfl⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    exact fun e => hx (lower hs x y e (mem_filter.mp ha).1)

end EK.TripleTree

namespace EK
open Three TripleTree

theorem sharp_three : Sharp 3 := by
  apply sharp_of_shifted (by decide)
  intro F hf _ hu hs hb
  obtain ⟨cap,h⟩ := Three.reduce hf hu hb
  rcases h with h|⟨_,_,big⟩
  · exact h
  have sub : level F 3 ⊆ fam allT := by
    rw [all_eq]
    exact fun X hX => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hX).2⟩
  exact (sound hf hs cap (by omega) cert [] allT (by simp) sub checked).elim

end EK
