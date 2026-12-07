module

public import Diamond6.Definitions
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace Diamond6

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Construct an edge from its two endpoints. -/
def edge (h : G.Adj a b) : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr h⟩

@[simp] theorem coe_edge (h : G.Adj a b) : (edge h : Sym2 V) = s(a, b) := rfl

theorem edge_surj (e : G.edgeSet) : ∃ a b, ∃ h : G.Adj a b, e = edge h := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨a, b, G.mem_edgeSet.mp he, rfl⟩

theorem edge_swap (h : G.Adj a b) : edge h.symm = edge h :=
  Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))

theorem cross_swap_left : Cross G a b c d ↔ Cross G b a c d := by
  unfold Cross
  tauto

theorem cross_swap_right : Cross G a b c d ↔ Cross G a b d c := by
  unfold Cross
  tauto

theorem cross_symm : Cross G a b c d ↔ Cross G c d a b := by
  unfold Cross
  rw [G.adj_comm c a, G.adj_comm c b, G.adj_comm d a, G.adj_comm d b]
  tauto

@[simp] theorem incident_edge (hab : G.Adj a b) (hcd : G.Adj c d) :
    Incident G (edge hab) (edge hcd) ↔ a = c ∨ a = d ∨ b = c ∨ b = d := by
  simp only [Incident, coe_edge, Sym2.mem_iff]
  constructor
  · rintro ⟨x, rfl | rfl, h | h⟩ <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨a, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨b, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨b, Or.inr rfl, Or.inr rfl⟩

theorem incident_symm {e f : G.edgeSet} (h : Incident G e f) : Incident G f e := by
  obtain ⟨v, he, hf⟩ := h
  exact ⟨v, hf, he⟩

theorem sees_edge (hab : G.Adj a b) (hcd : G.Adj c d) :
    Sees G (edge hab) (edge hcd) ↔
      s(a, b) ≠ s(c, d) ∧ (a = c ∨ a = d ∨ b = c ∨ b = d ∨ Cross G a b c d) := by
  unfold Sees
  simp only [Ne, Subtype.ext_iff, coe_edge, incident_edge]
  constructor
  · rintro ⟨hne, hi | ⟨w, x, y, z, h₁, h₂, hc⟩⟩
    · exact ⟨hne, by tauto⟩
    · rcases Sym2.eq_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
      · exact hc
      · exact cross_swap_right.mp hc
      · exact cross_swap_left.mp hc
      · exact cross_swap_left.mp (cross_swap_right.mp hc)
  · rintro ⟨hne, hh⟩
    refine ⟨hne, ?_⟩
    rcases hh with h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr ⟨a, b, c, d, rfl, rfl, h⟩

theorem sees_symm {e f : G.edgeSet} (h : Sees G e f) : Sees G f e := by
  obtain ⟨hne, hi | ⟨a,b,c,d,he,hf,hc⟩⟩ := h
  · exact ⟨hne.symm, Or.inl (incident_symm hi)⟩
  · exact ⟨hne.symm, Or.inr ⟨c,d,a,b,hf,he,cross_symm.mp hc⟩⟩

theorem cross_diamond (hab : G.Adj a b) (hcd : G.Adj c d)
    (hdis : ¬Incident G (edge hab) (edge hcd)) (hx : Cross G a b c d) :
    ∃ w x y z, IsDiamond G w x y z ∧ InDiamond w x y z s(a, b) ∧
      InDiamond w x y z s(c, d) := by
  rw [incident_edge] at hdis
  have swap (i j : V) : s(i, j) = s(j, i) := Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)
  rcases hx with ⟨⟨hac,hbc⟩,had | hbd⟩ | ⟨⟨had,hbd⟩,hac | hbc⟩
  · refine ⟨a,c,b,d,⟨hac,hab,had,hbc.symm,hcd,by tauto⟩,?_,?_⟩ <;>
      simp [InDiamond]
  · refine ⟨b,c,a,d,⟨hbc,hab.symm,hbd,hac.symm,hcd,by tauto⟩,?_,?_⟩
    · exact Or.inr (Or.inl (swap _ _))
    · simp [InDiamond]
  · refine ⟨a,d,b,c,⟨had,hab,hac,hbd.symm,hcd.symm,by tauto⟩,?_,?_⟩
    · simp [InDiamond]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (swap _ _))))
  · refine ⟨b,d,a,c,⟨hbd,hab.symm,hbc,had.symm,hcd.symm,by tauto⟩,?_,?_⟩
    · exact Or.inr (Or.inl (swap _ _))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (swap _ _))))

theorem sees_of_diamond {a b c d : V} (hd : IsDiamond G a b c d)
    {e f : G.edgeSet} (he : InDiamond a b c d e) (hf : InDiamond a b c d f)
    (hne : e ≠ f) : Sees G e f := by
  obtain ⟨hab,hac,had,hbc,hbd,_⟩ := hd
  have aux (i j : V) (h : G.Adj i j) (g : G.edgeSet) (hg : (g : Sym2 V) = s(i,j)) :
      g = edge h := Subtype.ext hg
  rcases he with h | h | h | h | h
  all_goals first | rw [aux _ _ hab _ h] at hne ⊢ | rw [aux _ _ hac _ h] at hne ⊢ |
    rw [aux _ _ had _ h] at hne ⊢ | rw [aux _ _ hbc _ h] at hne ⊢ | rw [aux _ _ hbd _ h] at hne ⊢
  all_goals rcases hf with h | h | h | h | h
  all_goals first | rw [aux _ _ hab _ h] at hne ⊢ | rw [aux _ _ hac _ h] at hne ⊢ |
    rw [aux _ _ had _ h] at hne ⊢ | rw [aux _ _ hbc _ h] at hne ⊢ | rw [aux _ _ hbd _ h] at hne ⊢
  all_goals first | exact (hne rfl).elim | skip
  all_goals rw [sees_edge]; refine ⟨fun h => hne (Subtype.ext h), ?_⟩
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) |
    (refine Or.inr (Or.inr (Or.inr (Or.inr ?_))); unfold Cross;
     have h₁ := hab.symm; have h₂ := hac.symm; have h₃ := had.symm;
     have h₄ := hbc.symm; have h₅ := hbd.symm; tauto)

/-- On disjoint edges, seeing is exactly co-occurrence in a non-induced diamond.
For arbitrary edges, the incident case must be kept as a separate disjunct. -/
theorem sees_iff_incident_or_diamond (e f : G.edgeSet) :
    Sees G e f ↔ e ≠ f ∧ (Incident G e f ∨ ∃ a b c d, IsDiamond G a b c d ∧
      InDiamond a b c d e ∧ InDiamond a b c d f) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    by_cases hi : Incident G e f
    · exact Or.inl hi
    · obtain ⟨a,b,c,d,he,hf,hx⟩ := h.2.resolve_left hi
      have hab := G.mem_edgeSet.mp (he ▸ e.property)
      have hcd := G.mem_edgeSet.mp (hf ▸ f.property)
      obtain rfl : e = edge hab := Subtype.ext he
      obtain rfl : f = edge hcd := Subtype.ext hf
      exact Or.inr (cross_diamond hab hcd hi hx)
  · rintro ⟨hne, hi | ⟨a,b,c,d,hd,he,hf⟩⟩
    · exact ⟨hne, Or.inl hi⟩
    · exact sees_of_diamond hd he hf hne

theorem sees_iff_diamond_of_not_incident (e f : G.edgeSet) (h : ¬Incident G e f) :
    Sees G e f ↔ e ≠ f ∧ ∃ a b c d, IsDiamond G a b c d ∧
      InDiamond a b c d e ∧ InDiamond a b c d f := by
  rw [sees_iff_incident_or_diamond, or_iff_right h]

theorem dColouring_iff (c : G.edgeSet → Fin 21) :
    DColouring G c ↔ Proper G c ∧ RainbowDiamonds G c := by
  constructor
  · intro h
    exact ⟨fun e f hne hi => h e f ⟨hne, Or.inl hi⟩,
      fun _ _ _ _ hd e f he hf hne => h e f (sees_of_diamond hd he hf hne)⟩
  · rintro ⟨hp, hd⟩ e f hs
    rcases (sees_iff_incident_or_diamond e f).mp hs with ⟨hne, hi | ⟨a,b,c,d,hD,he,hf⟩⟩
    · exact hp e f hne hi
    · exact hd a b c d hD e f he hf hne

end Diamond6
