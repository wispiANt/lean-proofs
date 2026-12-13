module

public import Alspach.B14Enum
public import Alspach.B14Even

@[expose] public section

namespace Alspach.B14

/-- The target edge set: all edges at odd order, and all but the fixed matching at even order. -/
def target (n : ℕ) : Finset (Sym2 (Fin n)) :=
  if n % 2 = 0 then evenEdges n else completeEdges (Fin n)

abbrev Table (n : ℕ) := List (List (List (Fin n)))

def lengths {n : ℕ} (t : Table n) : List (List ℕ) := t.map (List.map List.length)

def Checked {n : ℕ} (t : Table n) : Prop := ∀ cs ∈ t, IsDecomp (target n) cs

theorem checked_of_all {n : ℕ} {t : Table n}
    (h : t.all (check n (target n)) = true) : Checked t :=
  fun cs hc => isDecomp_of_check (List.all_eq_true.1 h cs hc)

theorem checked_nil {n : ℕ} : Checked ([] : Table n) := by
  intro cs h
  simp at h

theorem checked_append {n : ℕ} {s t : Table n} (hs : Checked s) (ht : Checked t) :
    Checked (s ++ t) := by
  intro cs h
  rcases List.mem_append.1 h with h | h
  · exact hs cs h
  · exact ht cs h

theorem representative {n : ℕ} {t : Table n} (ht : ancestorLists n = lengths t)
    {M : List ℕ} (h : IsAncestor n M) : ∃ L ∈ lengths t, L.Perm M := by
  rw [← ht]
  exact mem_ancestorLists h

theorem decomposition {n : ℕ} {t : Table n} (ht : ancestorLists n = lengths t)
    (hc : Checked t) {M : List ℕ} (h : IsAncestor n M) :
    ∃ cs, IsDecomp (target n) cs ∧ (cs.map List.length).Perm M := by
  obtain ⟨L, hL, p⟩ := representative ht h
  obtain ⟨cs, hs, rfl⟩ := List.mem_map.1 hL
  exact ⟨cs, hc cs hs, p⟩

end Alspach.B14
