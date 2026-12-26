module

public import CrossUniform.Chains

@[expose] public section

open Finset
namespace CrossUniform.Orders
variable {α : Type} [DecidableEq α] {m : ℕ} {L : ℕ → α} {D : Finset α → Prop}

open Classical in
noncomputable def rank (m : ℕ) (L : ℕ → α) (D : Finset α → Prop) (o : Code m) :=
  (range (m+1)).sup fun j => if D (pref m L o j) then j+1 else 0

theorem rank_le (m : ℕ) (L : ℕ → α) (D : Finset α → Prop) (o : Code m) :
    rank m L D o ≤ m+1 := by
  unfold rank
  refine Finset.sup_le_iff.mpr fun j hj => ?_
  rw [mem_range] at hj
  split <;> omega

theorem pref_mono (o : Code m) (ho : o ∈ space m) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    pref m L o i ⊆ pref m L o j := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih =>
    obtain ⟨a,_,he⟩ := grow (L := L) o ho j hj
    rw [he]
    exact (ih (by omega)).trans (subset_insert _ _)

theorem rank_spec (hd : Down D) (o : Code m) (ho : o ∈ space m) (i : ℕ) (hi : i ≤ m) :
    D (pref m L o i) ↔ i < rank m L D o := by
  classical
  unfold rank
  constructor
  · intro hh
    apply Nat.lt_of_succ_le
    apply le_sup_of_le (mem_range.mpr (show i < m+1 by omega))
    simp [hh]
  · intro hh
    by_contra hf
    apply hh.not_ge
    refine Finset.sup_le_iff.mpr fun j hj => ?_
    rw [mem_range] at hj
    split
    · rename_i h
      by_contra! hle
      exact hf (hd _ _ (pref_mono o ho (by omega) (by omega)) h)
    · omega

theorem rank_unique (hd : Down D) (o : Code m) (ho : o ∈ space m) {x : ℕ}
    (hx : x ≤ m+1) (test : ∀ i ≤ m, D (pref m L o i) ↔ i < x) :
    rank m L D o = x := by
  have he (i : ℕ) (hi : i ≤ m) := (rank_spec hd o ho i hi (L := L)).symm.trans (test i hi)
  have := rank_le m L D o
  rcases lt_trichotomy (rank m L D o) x with h|h|h
  · exact ((he _ (by omega)).mpr h |>.false).elim
  · exact h
  · exact ((he x (by omega)).mp h |>.false).elim

theorem Down.incl' (hd : Down D) (L : ℕ → α) : Down (incl L D) :=
  fun _ _ h => hd _ _ (insert_subset_insert _ h)

theorem section_ranks (hl : Distinct (m+1) L) (hd : Down D) (hf : Favors (m+1) L D)
    (o : Code m) (ho : o ∈ space m) :
    let x := rank m (rest L) D o
    let y := rank m (rest L) (incl L D) o
    y ≤ x ∧ x ≤ y+1 := by
  dsimp only
  constructor
  · by_contra! h
    have hi := rank_le m (rest L) (incl L D) o
    have he := (rank_spec (hd.incl' L) o ho _ (by omega) (L := rest L)).mpr h
    exact (lt_irrefl _) ((rank_spec hd o ho _ (by omega) (L := rest L)).mp
      (hd _ _ (subset_insert (L 0) _) he))
  · by_contra! h
    have hi := rank_le m (rest L) D o
    have he := (rank_spec hd o ho _ (by omega) (L := rest L)).mpr h
    exact (lt_irrefl _) ((rank_spec (hd.incl' L) o ho _ (by omega) (L := rest L)).mp
      (hf.prefix hl o ho _ (by omega) he))

theorem rank_trunc (hl : Distinct (m+1) L) (hd : Down D) (o : Code m) (ho : o ∈ space m)
    (b : ℕ) :
    rank m (rest L) (trunc L D b) o =
      max (rank m (rest L) (incl L D) o) (min (rank m (rest L) D o) b) := by
  apply rank_unique (hd.trunc' L b) o ho
  · exact max_le (rank_le ..) ((min_le_left _ _).trans (rank_le ..))
  intro i hi
  rw [trunc,rank_spec (hd.incl' L) o ho i hi,rank_spec hd o ho i hi,pref_card hl.rest' o ho i hi]
  omega

theorem rank_insert (hl : Distinct (m+1) L) (hd : Down D) (hf : Favors (m+1) L D)
    (o : Code m) (ho : o ∈ space m) (p : ℕ) (hp : p < m+1) :
    rank (m+1) L D (o,p) =
      cutoff (rank m (rest L) D o) (rank m (rest L) (incl L D) o) (p+1) := by
  obtain ⟨h1,h2⟩ := section_ranks hl hd hf o ho
  apply rank_unique hd
  · change (o,p) ∈ (space m ×ˢ range (m+1) : Finset (Code m × ℕ))
    exact mem_product.mpr ⟨ho,mem_range.mpr hp⟩
  · have := rank_le m (rest L) D o
    unfold cutoff; split <;> omega
  intro i hi
  rw [← insertion (by omega : 1 ≤ p+1) h1 h2,pref]
  by_cases e : p < i
  · rw [ite_eq_left e,ite_eq_right (by omega : ¬ i < p+1)]
    exact rank_spec (hd.incl' L) o ho _ (by omega)
  · rw [ite_eq_right e,ite_eq_left (by omega : i < p+1)]
    exact rank_spec hd o ho _ (by omega)

end CrossUniform.Orders
