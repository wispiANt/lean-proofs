module
public import Critical.Closed

@[expose] public section
noncomputable section
open EF Finset CrossMany
namespace Critical.Tree
variable {r n k l t : ℕ} {p : Fin r → ℝ} {P : Data r}

theorem front_mem (i : Fin n) (X : PointSet (n+1)) :
    i ∈ front 1 X ↔ i.castSucc ∈ X := by simp [front]; rfl

theorem free_iff (X : PointSet (n+1)) (U : Family n) :
    X ∈ free U ↔ front 1 X ∈ U := by rw [free,mem_filter]; simp; rfl

theorem dual_free (U : Family n) : dual (free U) = free (dual U) := by
  ext X
  rw [mem_dual,free_iff,free_iff,mem_dual,show front 1 Xᶜ = (front 1 X)ᶜ by ext; simp [front_mem]]

theorem free_canonical {D : Fin r → Family n} (h : Canonical t D) :
    Canonical t (fun i => free (D i)) := by
  refine ⟨by simp only [dual_free]; exact free_cross h.1,?_,?_⟩
  · intro i X hx Y hy
    rw [free_iff] at hx ⊢
    exact h.2.1 i _ hx _ (fun j hj => (front_mem j _).mpr (hy ((front_mem j _).mp hj)))
  intro i X hx a ha b lt hb
  rw [free_iff] at hx ⊢
  obtain ⟨x,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (lt.trans_le (Fin.le_last b)))
  by_cases e : b = Fin.last n
  · subst b
    apply h.2.1 i _ hx
    intro j hj
    rw [front_mem,mem_insert,mem_erase] at hj
    exact (front_mem j _).mpr (hj.resolve_left (Fin.castSucc_ne_last j)).2
  obtain ⟨y,rfl⟩ := Fin.eq_castSucc_of_ne_last e
  have a : front 1 (insert y.castSucc (X.erase x.castSucc)) = move x y (front 1 X) := by
    ext; simp [front_mem,move]
  rw [a]
  exact h.2.2 i _ hx x ((front_mem _ _).mpr ha) y (Fin.castSucc_lt_castSucc_iff.mp lt)
    (fun g => hb ((front_mem _ _).mp g))

theorem extend_actual {D : Fin r → Family n} (h : Canonical t D) (p : Fin r → ℝ) (m : ℕ)
    (hm : n ≤ m) : ∃ E : Fin r → Family m, Canonical t E ∧
      fromLevel p (indicator D) m = indicator E := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨D,h,at_level _ _⟩
  | succ m hm ih =>
    obtain ⟨E,g,e⟩ := ih
    refine ⟨_,free_canonical g,?_⟩
    funext i A
    rw [after_level _ _ hm,e]
    simp only [indicator,free_iff]

theorem Actual.admissible (hp : Parameters p) (a : Actual p t P) : Admissible p t P := by
  obtain ⟨n,D,h,rfl⟩ := a
  let P := fromLevel p (indicator D)
  have l := from_consistent p (indicator D)
  have e (k : ℕ) : ∃ E : Fin r → Family (k+(n+r+t)), Canonical t E ∧
      P k = sections (k := k) p E := by
    obtain ⟨E,g,f⟩ := extend_actual h p (k+(n+r+t)) (by omega)
    exact ⟨E,g,indicator_cond l f⟩
  have b (k : ℕ) (i) (A) : P k i A ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨E,_,f⟩ := e k
    rw [f]; exact sections_mem hp E _ _
  refine ⟨⟨fun k i A => (b k i A).1,fun k i A => (b k i A).2⟩,?_,l,?_⟩
  · intro k
    obtain ⟨E,g,f⟩ := e k
    change Ordered (P k)
    rw [f]; exact section_ordered hp g
  intro k A u v
  obtain ⟨E,g,f⟩ := e k
  have ht : t ≤ k+(n+r+t) := by omega
  have hu := (cross_iff ht _).mp g.1
  simp only [dual_dual] at hu
  change Cone p (fun i => P k i (A i))
  rw [f]
  exact spare hp hu g.2.2 ht (by omega) A u v

theorem of_canonical {D : Fin r → Family n} (h : Canonical t D) (p : Fin r → ℝ) :
    Actual p t (fromLevel p (indicator D)) := ⟨n,D,h,rfl⟩

theorem canonical_root (p : Fin r → ℝ) (D : Fin r → Family n) :
    root (fromLevel p (indicator D)) = ∏ i, μ (1-p i) (D i) := by
  apply prod_congr rfl
  intro i _
  exact indicator_base (from_consistent _ _) (at_level p (indicator D)) i

theorem Actual.le_M (hp : Parameters p) (a : Actual p t P) : root P ≤ M p t := by
  obtain ⟨n,D,h,rfl⟩ := a
  have e (i) : μ (p i) (dual (D i)) = μ (1-p i) (D i) := by rw [← mass_dual,dual_dual]
  rw [canonical_root]
  simpa only [score,e] using (score_le_Mn hp h.1).trans (Mn_le_M hp t n)
end Critical.Tree
