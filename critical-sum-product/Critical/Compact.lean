module
public import Critical.Boolean

@[expose] public section
noncomputable section
open EF CrossMany Finset Filter Topology
namespace Critical.Tree
variable {r n k t : ℕ} {p : Fin r → ℝ} {P : Data r}

theorem Admissible.le_M (hp : Parameters p) (h : Admissible p t P) : root P ≤ M p t := by
  obtain ⟨X,a,g⟩ := (limits hp t P).mp h
  exact le_of_tendsto (((root_cont r).tendsto _).comp g)
    (Eventually.of_forall fun i => (a i).le_M hp)

theorem canonical_opt (hp : Parameters p) (hn : t ≤ n) :
    ∃ D : Fin r → Family n, Canonical t D ∧ ∏ i, μ (1-p i) (D i) = Mn p t n := by
  obtain ⟨U,h,e⟩ := Mn_realized hp t n
  obtain ⟨D,a,b⟩ := shift_exists (fun i => down (dual (U i)))
  have w := a.invariants ((cross_iff hn U).mp h).downward (fun i => down_closed _) (1:ℝ)
  have g : Cross t (fun i => dual (D i)) := by
    rw [cross_iff hn]
    simpa only [dual_dual] using w.1
  refine ⟨D,⟨g,w.2.1,b⟩,le_antisymm ?_ ?_⟩
  · have u := score_le_Mn hp g
    unfold score at u
    simpa only [← mass_dual (p _),dual_dual] using u
  rw [← e]
  apply prod_le_prod₀ (fun i _ => (mass_mem (hp.valid i) _).1)
  intro i _
  rw [← mass_dual,reach_mass a]
  exact mass_mono (hp.omit i) (down_contains _)

theorem finite_level (hp : Parameters p) (hn : t ≤ n) :
    ∃ P, Admissible p t P ∧ Binary P n ∧ root P = Mn p t n := by
  obtain ⟨D,h,e⟩ := canonical_opt hp hn
  refine ⟨_,(of_canonical h p).admissible hp,?_,(canonical_root p D).trans e⟩
  intro i A
  rw [at_level,indicator]
  split <;> simp

theorem compact_max (hp : Parameters p) (t : ℕ) :
    ∃ P, Admissible p t P ∧ root P = M p t ∧
      ∀ Q, Admissible p t Q → root Q ≤ root P := by
  choose X h _ e using fun n => finite_level hp (Nat.le_add_left t n)
  obtain ⟨P,g,f,m,u⟩ := (admissible_compact p t).tendsto_subseq (x := X) h
  have a := ((Mn_limit hp t).comp (tendsto_add_atTop_nat t)).comp m.tendsto_atTop
  have b : root P = M p t := tendsto_nhds_unique (((root_cont r).tendsto _).comp u)
    (a.congr' (Eventually.of_forall fun j => (e (f j)).symm))
  exact ⟨P,g,b,fun Q q => (q.le_M hp).trans b.ge⟩

theorem optimizer_limit (hp : Parameters p) (h : Admissible p t P) (e : root P = M p t) :
    ∃ X : ℕ → Data r, (∀ n, Actual p t (X n)) ∧ Tendsto X atTop (𝓝 P) ∧
      Tendsto (fun n => root (X n)) atTop (𝓝 (M p t)) := by
  obtain ⟨X,a,b⟩ := (limits hp t P).mp h
  exact ⟨X,a,b,e ▸ ((root_cont r).tendsto P).comp b⟩

theorem finite_iff (hp : Parameters p) (t k : ℕ) :
    Mn p t k = M p t ↔ ∃ P, Admissible p t P ∧ Binary P k ∧ root P = M p t := by
  constructor
  · intro e
    have hk : t ≤ k := by
      obtain ⟨U,h,g⟩ := Mn_realized hp t k
      have pos := (G_pos p).trans_le (G_le_M hp t)
      rw [← e,← g] at pos
      have u (i) : (U i).Nonempty := by
        by_contra a
        have z : μ (p i) (U i) = 0 := by simp [not_nonempty_iff_eq_empty.mp a,μ]
        exact pos.ne' (prod_eq_zero (mem_univ i) z)
      choose A a using u
      exact (h A a).trans (card_finset_fin_le _)
    obtain ⟨Q,h,b,g⟩ := finite_level hp hk
    exact ⟨Q,h,b,g.trans e⟩
  rintro ⟨Q,h,b,e⟩
  exact le_antisymm (Mn_le_M hp t k) ((e.symm.trans (binary_score h.law b).symm).le.trans
    (score_le_Mn hp (winners_valid hp h k).1))

theorem approaching_iff {X : ℕ → Data r} (h : ∀ n, Admissible p t (X n)) :
    Tendsto (fun n => root (X n)) atTop (𝓝 (M p t)) ↔
      ∀ (f : ℕ → ℕ), Tendsto f atTop atTop → ∀ Q, Tendsto (X ∘ f) atTop (𝓝 Q) →
        Admissible p t Q ∧ root Q = M p t := by
  constructor
  · intro a f m Q g
    exact ⟨(admissible_compact p t).isClosed.mem_of_tendsto g (Eventually.of_forall fun j => h (f j)),
      tendsto_nhds_unique (((root_cont r).tendsto _).comp g) (a.comp m)⟩
  intro a
  apply tendsto_of_subseq_tendsto
  intro f m
  obtain ⟨Q,_,u,g,b⟩ := (admissible_compact p t).tendsto_subseq (x := X ∘ f) (fun j => h (f j))
  have e := (a (f ∘ u) (m.comp g.tendsto_atTop) Q b).2
  exact ⟨u,e ▸ ((root_cont r).tendsto _).comp b⟩
end Critical.Tree
