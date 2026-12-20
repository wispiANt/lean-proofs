module

public import Iso335

@[expose] public section

noncomputable section
open SimpleGraph Classical Finset
namespace Trees335.Odd

variable {s m : ℕ}

/-- A nested pair of high hub classes can be placed on initial segments
simultaneously. The direct class goes first. -/
theorem sort_classes (D A : Fin s → Prop) [DecidablePred D] [DecidablePred A]
    (sub : ∀ i, D i → A i) :
    ∃ e : Equiv.Perm (Fin s), ∀ i,
      (D (e i) ↔ i.val < #{j | D j}) ∧ (A (e i) ↔ i.val < #{j | A j}) := by
  let p (i : Fin s) : Set Bool := {t | if t then i.val < #{j | A j} else i.val < #{j | D j}}
  let q (i : Fin s) : Set Bool := {t | if t then A i else D i}
  have mono : #{j | D j} ≤ #{j | A j} :=
    Finset.card_le_card (Finset.monotone_filter_right _ fun j _ => sub j)
  have bd (P : Fin s → Prop) [DecidablePred P] : #{j | P j} ≤ s := by
    simpa using Finset.card_filter_le (s := Finset.univ) P
  have allS (S : Set Bool) : #{i | S ⊆ p i} = #{i | S ⊆ q i} := by
    by_cases hf : false ∈ S
    · have left (i : Fin s) : S ⊆ p i ↔ i.val < #{j | D j} := by
        refine ⟨fun h => by simpa [p] using h hf, fun lt j _ => ?_⟩
        cases j <;> simp [p,lt,lt_of_lt_of_le lt mono]
      have right (i : Fin s) : S ⊆ q i ↔ D i := by
        refine ⟨fun h => by simpa [q] using h hf, fun d j _ => ?_⟩
        cases j <;> simp [q,d,sub i d]
      simp only [left,right,prefix_card (bd D)]
    by_cases ht : true ∈ S
    · have left (i : Fin s) : S ⊆ p i ↔ i.val < #{j | A j} := by
        refine ⟨fun h => by simpa [p] using h ht, fun lt j hj => ?_⟩
        cases j
        · contradiction
        simpa [p] using lt
      have right (i : Fin s) : S ⊆ q i ↔ A i := by
        refine ⟨fun h => by simpa [q] using h ht, fun a j hj => ?_⟩
        cases j
        · contradiction
        simpa [q] using a
      simp only [left,right,prefix_card (bd A)]
    have empty : S = ∅ := by ext j; cases j <;> simp [hf,ht]
    simp [empty]
  obtain ⟨e,he⟩ := pattern_equiv p q allS
  refine ⟨e,fun i => ?_⟩
  have mem (b : Bool) : b ∈ q (e i) ↔ b ∈ p i := by rw [he]
  exact ⟨by simpa [p,q] using mem false,by simpa [p,q] using mem true⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V} {C : Set V}
  (x : Option (Fin s) ≃ C)

theorem internal_count
    (high : ∀ i j, ¬G.Adj (x (some i)) (x (some j))) :
    (G.induce C).edgeFinset.card = #{i | G.Adj (x none) (x (some i))} := by
  have point (i : Option (Fin s)) : (G.induce C).degree (x i) =
      ∑ j : Option (Fin s), if G.Adj (x i) (x j) then (1 : ℕ) else 0 := by
    rw [← card_neighborFinset_eq_degree]
    have eq : (G.induce C).neighborFinset (x i) =
        Finset.univ.filter fun j : C => G.Adj (x i) j := by ext; simp
    rw [eq,← Nat.cast_id (Finset.card _),← Finset.sum_boole, ← Equiv.sum_comp x]
  have total := (G.induce C).sum_degrees_eq_twice_card_edges
  rw [← Equiv.sum_comp x, Fintype.sum_option] at total
  have single (i : Fin s) : (G.induce C).degree (x (some i)) =
      if G.Adj (x none) (x (some i)) then 1 else 0 := by
    rw [point, Fintype.sum_option, G.adj_comm _ (x none)]
    simp [high]
  simp_rw [single] at total
  rw [point, Fintype.sum_option] at total
  simp at total
  omega

theorem outside_total (ht : G.IsTree) (cover : G.IsVertexCover C)
    (size : Fintype.card V = m+1)
    (high : ∀ i j, ¬G.Adj (x (some i)) (x (some j))) :
    #{i | G.Adj (x none) (x (some i))} + outside C G (x none) +
      (∑ i, outside C G (x (some i))) = m := by
  have h := cover_edge_count C cover
  rw [internal_count x high, ← Equiv.sum_comp x, Fintype.sum_option] at h
  have z := ht.card_edgeFinset
  omega

/-- Equality in the discrete comparison determines the classes but their
labels are arbitrary. Edge counting forces the size of the upper class. -/
theorem from_classes (ok : feasible s m) (size : Fintype.card V = m + 1)
    (ht : G.IsTree) (cover : G.IsVertexCover C)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j)))
    (separate : ∀ i j, ¬ (hubGraph C G).Adj (x (some i)) (x (some j)))
    (direct : #{i | G.Adj (x none) (x (some i))} = b s m)
    (center : outside C G (x none) = a s m + b s m)
    (values : ∀ i, if G.Adj (x none) (x (some i)) then
      outside C G (x (some i)) + 1 = q s m else
      outside C G (x (some i)) = q s m ∨ outside C G (x (some i)) = q s m + 1) :
    Nonempty (G ≃g graph s m) := by
  let d (i : Fin s) := outside C G (x (some i))
  let D (i : Fin s) := G.Adj (x none) (x (some i))
  let A (i : Fin s) := D i ∨ d i = q s m + 1
  have total := outside_total x ht cover size noHigh
  rw [direct,center] at total
  change b s m + (a s m + b s m) + ∑ i, d i = m at total
  have per (i) : d i + 2 * (if D i then 1 else 0) =
      q s m + (if A i then 1 else 0) := by
    have hi := values i
    change (if D i then d i + 1 = q s m else d i = q s m ∨ d i = q s m + 1) at hi
    unfold A
    by_cases dd : D i
    · simp only [dd, ite_true, true_or] at hi ⊢
      omega
    · simp only [dd, ite_false, false_or] at hi ⊢
      rcases hi with eq|eq <;> simp [eq]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => per i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at sum
  simp only [Finset.sum_boole, Nat.cast_id, Finset.sum_const,card_univ,
    Fintype.card_fin, smul_eq_mul] at sum
  have countD : #{i | D i} = b s m := direct
  have countA : #{i | A i} = c s m := by
    have := ok.2.2.2.2.1
    omega
  obtain ⟨e,he⟩ := sort_classes D A (fun i h => Or.inl h)
  have ordered (i : Fin s) : (D (e i) ↔ i.val < b s m) ∧ (A (e i) ↔ i.val < c s m) :=
    ⟨(he i).1.trans (by rw [countD]), (he i).2.trans (by rw [countA])⟩
  let y := (Equiv.optionCongr e).trans x
  refine reconstruct s m ok size ht cover y (fun i => (ordered i).1)
    (fun i j => noHigh _ _) (fun i j => separate _ _) ?_
  rintro (_|i)
  · exact center
  change d (e i) = _
  have hi := values (e i)
  change (if D (e i) then d (e i) + 1 = q s m else
    d (e i) = q s m ∨ d (e i) = q s m + 1) at hi
  obtain ⟨hd,ha⟩ := ordered i
  unfold A at ha
  by_cases dd : D (e i)
  · have lt := hd.mp dd
    simp only [dd, ite_true] at hi
    simp only [target,lt,ite_true]
    omega
  · have le := mt hd.mpr dd
    simp only [dd, ite_false,false_or] at hi ha
    simp only [target,le,ite_false]
    split <;> omega

def objective (G : SimpleGraph V) (m : ℕ) : ℤ :=
  score (ell s m) ((outside C G (x none) : ℤ) - a s m)
    (fun i => (outside C G (x (some i)) : ℤ) - q s m)
    (fun i => if G.Adj (x none) (x (some i)) then 1 else 0)
    (fun i j => if (hubGraph C G).Adj (x (some i)) (x (some j)) then 1 else 0)

theorem best_eq : best (ell s m) = (b s m : ℤ) := by
  unfold best b
  split_ifs <;> omega

theorem from_score (ok : feasible s m) (size : Fintype.card V = m + 1)
    (ht : G.IsTree) (cover : G.IsVertexCover C)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j)))
    (win : objective x G m ≤ envelope (ell s m) (best (ell s m)) (best (ell s m))) :
    Nonempty (G ≃g graph s m) := by
  unfold objective at win
  obtain ⟨count,center,deg,empty⟩ := select (by omega : 0 ≤ (ell s m : ℤ))
    (by have := ok.2.2.2.1; omega) _ _ _ (by intro i; split <;> simp)
    (by intro i j; split <;> simp) win
  simp only [best_eq] at count center
  refine from_classes x ok size ht cover noHigh ?_ ?_ (by omega) ?_
  · intro i j edge
    have ne : i ≠ j := by intro e; subst j; exact edge.ne rfl
    simpa [edge] using empty i j ne
  · simpa using count
  · intro i
    have := deg i
    split_ifs at * <;> omega
end Trees335.Odd
open Filter
namespace Trees335

/-- A finite set of patterns suffices even when the witness type (for example,
a graph on Fin n together with a chosen cover) depends on the order n. -/
theorem fixed_pattern {X : ℕ → Type*} {P : Type*} {S : Set P} (finite : S.Finite)
    (bad : ∀ n, X n → Prop) (tag : ∀ n, X n → P)
    (bounded : ∀ᶠ n in atTop, ∀ x, bad n x → tag n x ∈ S)
    (often : ∃ᶠ n in atTop, ∃ x, bad n x) :
    ∃ p ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ w : ∀ i, X (φ i), ∀ i, bad (φ i) (w i) ∧ tag (φ i) (w i) = p := by
  have freq : ∃ᶠ n in atTop, ∃ p ∈ S, ∃ x, bad n x ∧ tag n x = p := by
    refine (often.and_eventually bounded).mono ?_
    rintro n ⟨⟨x,h⟩,b⟩
    exact ⟨_,b x h,x,h,rfl⟩
  obtain ⟨p,mem,hp⟩ := (frequently_exists_finite finite).mp freq
  obtain ⟨φ,hφ,w⟩ := extraction_of_frequently_atTop hp
  choose x hx using w
  exact ⟨p,mem,φ,hφ,x,hx⟩

end Trees335
