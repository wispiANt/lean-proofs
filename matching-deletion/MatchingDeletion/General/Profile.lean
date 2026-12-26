module

public import MatchingDeletion.General.Graph
public import MatchingDeletion.General.Cycle

@[expose] public section
namespace MatchingDeletion.General
open Hypergraph Finset
variable {r n C : ℕ} (L : Layout r n C)

/-- The ceiling of C/(r-1) for the ranks under consideration. -/
def threshold (r C : ℕ) := (C + (r - 1) - 1) / (r - 1)

lemma cut (hr : 3 ≤ r) (hc : 1 ≤ C) :
    1 ≤ threshold r C ∧ C ≤ (r-1) * threshold r C := by
  unfold threshold
  have pos : 0 < r-1 := by omega
  constructor
  · rw [Nat.le_div_iff_mul_le pos,one_mul]
    omega
  · have lt := (Nat.div_lt_iff_lt_mul pos).mp
      (Nat.lt_succ_self ((C + (r-1) - 1) / (r-1)))
    rw [Nat.succ_mul,mul_comm] at lt
    omega

def Enough (r n C : ℕ) := r * (C-1) + 1 + C + threshold r C - 1 ≤ n

lemma initial (hr : 3 ≤ r) (hc : 1 ≤ C) (hn : Enough r n C) :
    r * (C-1) + 1 + C ≤ n := by
  unfold Enough at hn
  have := (cut hr hc).1
  omega

/-- Up to the crossing use Hall directly. Beyond it remove a vertex
from the deletion and then discard at most one row. -/
theorem survive (hr : 3 ≤ r) (hc : 1 ≤ C) (hn : Enough r n C)
    (t : ℕ) (ht : C + t < n) (S : Set (Fin (r*n)))
    (hd : S.ncard ≤ C + t) (hd' : S.ncard < r * (t+1)) :
    Survives L S (n - (C + t)) := by
  have small (u : ℕ) (hu : u < threshold r C) (T : Set (Fin (r*n)))
      (h : T.ncard ≤ C + u) (h' : T.ncard < r * (u+1)) :
      Survives L T (n - (C + u)) := by
    have eq : ∑ p, #(del T p) = T.ncard := by
      have e := encard_eq T
      rw [← (Set.toFinite T).cast_ncard_eq] at e
      exact_mod_cast e.symm
    unfold Enough at hn
    apply rows L _ (C+u) (by omega) (by omega) _ (by omega) (by omega)
    rw [eq, Nat.mul_add r C, Nat.mul_sub, mul_one]
    rw [Nat.mul_succ] at h'
    have := Nat.mul_le_mul_left r hc
    rw [mul_one] at this
    omega
  induction t generalizing S with
  | zero => exact small 0 (cut hr hc).1 S hd hd'
  | succ t ih =>
    by_cases early : t+1 < threshold r C
    · exact small _ early S hd hd'
    have cross := (cut hr hc).2.trans (Nat.mul_le_mul_left (r-1)
      (show threshold r C ≤ t+1 by omega))
    rw [Nat.sub_mul,one_mul] at cross
    have bound : C + t < r * (t+1) := by omega
    have eq : n - (C+t) = n - (C+(t+1)) + 1 := by omega
    by_cases ne : S.Nonempty
    · obtain ⟨v,hv⟩ := ne
      have e := Set.ncard_sdiff_singleton_add_one hv
      have prev := ih (by omega) (S \ {v}) (by omega) (by omega)
      rw [eq] at prev
      simpa [Set.insert_sdiff_singleton, hv] using remove_one L v prev
    · rw [Set.not_nonempty_iff_eq_empty.mp ne]
      have prev := ih (by omega) ∅ (by simp) (by simp; omega)
      rw [eq] at prev
      obtain ⟨F,g,a,i⟩ := prev
      exact ⟨fun j ↦ F j.succ,fun _ ↦ g _,fun _ ↦ a _,fun p ↦ (i p).comp (Fin.succ_injective _)⟩

lemma base (hr : 3 ≤ r) (hc : 1 ≤ C) (hn : Enough r n C) :
    Survives L ∅ (n-C) :=
  survive L hr hc hn 0 (by have := initial hr hc hn; omega) ∅ (by simp) (by simp; omega)

lemma matching (hr : 3 ≤ r) (hc : 1 ≤ C) (hn : Enough r n C) :
    (Ex L).matchingNum = ↑(n-C) := by
  rw [← delete_empty L]
  obtain ⟨F,g,a,i⟩ := base L hr hc hn
  exact le_antisymm (matchingNum_le L fun _ G h _ j ↦ by
    have := rows_le L hr hc G h j
    omega) (le_matchingNum L hr F g a i)

lemma lower (hr : 3 ≤ r) (hc : 1 ≤ C) (hn : Enough r n C)
    {k : ℕ} (hk : 1 ≤ k) (ku : k ≤ n-C) :
    ∀ d ∈ (Ex L).deletionSizes k, (↑(min (r*k) (C+k)) : ℕ∞) ≤ d := by
  rintro _ ⟨S, -, rfl, drop⟩
  rw [← (Set.toFinite S).cast_ncard_eq, Nat.cast_le]
  by_contra! small
  have a := (lt_min_iff.mp small).1
  have b := (lt_min_iff.mp small).2
  obtain ⟨F,g,av,i⟩ := survive L hr hc hn (k-1) (by omega) S (by omega)
    (by rwa [Nat.sub_add_cancel hk])
  rw [matching L hr hc hn] at drop
  have le := (add_le_add_left (le_matchingNum L hr F g av i) (k : ℕ∞)).trans drop
  rw [← Nat.cast_add,Nat.cast_le] at le
  omega

lemma of_rows (hr : 3 ≤ r) (hc : 1 ≤ C) (hn : Enough r n C)
    {k : ℕ} (ku : k ≤ n-C) : (↑(r*k) : ℕ∞) ∈ (Ex L).deletionSizes k := by
  obtain ⟨F,g,_,inj⟩ := base L hr hc hn
  let A (j : Fin k) := F (Fin.castLE ku j)
  have ai (p) : Function.Injective fun j ↦ A j p := (inj p).comp (Fin.castLEEmb ku).injective
  let v (x : Fin r × Fin k) := vtx x.1 (A x.2 x.1)
  have vi : Function.Injective v := by
    rintro ⟨p,j⟩ ⟨q,l⟩ h
    obtain ⟨rfl,e⟩ := vtx_inj.mp h
    exact Prod.ext rfl (ai p e)
  refine ⟨Set.range v, Set.subset_univ _, ?_, ?_⟩
  · rw [← Set.image_univ,vi.encard_image,Set.encard_univ]
    simp
  rw [matching L hr hc hn]
  suffices h : ((Ex L).deleteVertices (Set.range v)).matchingNum ≤ ↑(n-C-k) by
    apply (add_le_add_left h (k : ℕ∞)).trans
    rw [← Nat.cast_add,Nat.sub_add_cancel ku]
  apply matchingNum_le
  intro m G good av gi
  have cross (p) (j : Fin k) (l : Fin m) : A j p ≠ G l p := by
    intro eq
    apply av l p
    exact mem_del.mpr ⟨(p,j),congrArg (vtx p) eq⟩
  have good' : ∀ j, Good L (Fin.append A G j) := by
    intro j
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact g _
    | right j => rw [Fin.append_right]; exact good _
  have inj' (p) : Function.Injective fun j ↦ Fin.append A G j p := by
    intro j l
    cases j using Fin.addCases <;> cases l using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact fun h ↦ congrArg _ (ai p h)
    · exact fun h ↦ (cross p _ _ h).elim
    · exact fun h ↦ (cross p _ _ h.symm).elim
    · exact fun h ↦ congrArg _ (gi p h)
  have := rows_le L hr hc _ good' inj'
  omega

lemma of_part (hr : 3 ≤ r) (hc : 1 ≤ C) (hn : Enough r n C)
    {k : ℕ} (ku : k ≤ n-C) : (↑(C+k) : ℕ∞) ∈ (Ex L).deletionSizes k := by
  have := initial hr hc hn
  let p : Fin r := ⟨0,by omega⟩
  let a := Fin.castLEEmb (show C+k ≤ n by omega)
  let v (j : Fin (C+k)) := vtx p (a j)
  have vi : Function.Injective v := fun _ _ h ↦ a.injective (vtx_inj.mp h).2
  refine ⟨Set.range v, Set.subset_univ _, ?_, ?_⟩
  · rw [← Set.image_univ,vi.encard_image,Set.encard_univ]
    simp
  rw [matching L hr hc hn]
  suffices h : ((Ex L).deleteVertices (Set.range v)).matchingNum ≤ ↑(n-C-k) by
    apply (add_le_add_left h (k : ℕ∞)).trans
    rw [← Nat.cast_add,Nat.sub_add_cancel ku]
  apply matchingNum_le
  intro m G _ av inj
  have sub : univ.map a ⊆ del (Set.range v) p := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact mem_del.mpr ⟨j,rfl⟩
  have le := card_le_card sub
  rw [card_map,card_univ,Fintype.card_fin] at le
  have h := card_le_card_of_injOn (s := univ) (t := (del (Set.range v) p)ᶜ) (fun j ↦ G j p)
    (fun j _ ↦ mem_compl.mpr (av j p)) (inj p).injOn
  have h' := card_compl_add_card (del (Set.range v) p)
  simp only [card_univ,Fintype.card_fin] at h h'
  omega

end MatchingDeletion.General
