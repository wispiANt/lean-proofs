module

public import PendantWheel.Rim

@[expose] public section

noncomputable section
open Function
namespace PendantWheel
variable {V : Type} {G : SimpleGraph V} {x y a b : V}

/-- A round in which every genuinely new edge has only universal witnessing hubs. -/
def Quiet (G : SimpleGraph V) :=
  ∀ ⦃x y f⦄, Copy F G x y f → ¬ G.Adj x y → Universal G (f hub)

/-- Swap the two universal vertices. Neither endpoint of a missing edge moves. -/
theorem avoidHub (q : Quiet G) (u : Universal G a)
    (e : (step F G).Adj x y) (miss : ¬ G.Adj x y) :
    ∃ r, Chain G x y r ∧ ∀ i, a ≠ r i := by
  classical
  obtain ⟨f,w⟩ := Or.resolve_left e miss
  have v := q w miss
  obtain ⟨r,h,hr⟩ := extract w miss v
  let σ := Equiv.swap a (f hub)
  have fixes (z : V) (hz : ¬ Universal G z) : σ z = z :=
    Equiv.swap_apply_of_ne_of_ne (fun t => hz (t.symm ▸ u)) (fun t => hz (t.symm ▸ v))
  have changeEdge {z : V} (hz : f hub ≠ z) : σ z = z ∨ σ z = f hub := by
    by_cases ha : z = a
    · right; rw [ha]; exact Equiv.swap_apply_left _ _
    · exact .inl (Equiv.swap_apply_of_ne_of_ne ha hz.symm)
  refine ⟨σ ∘ r, ⟨σ.injective.comp h.inj, ?_, ?_, ?_⟩, ?_⟩
  · simp only [comp_apply,h.first]; exact fixes x (fun hx => miss (hx y e.ne))
  · simp only [comp_apply,h.last]; exact fixes y (fun hy => miss (hy x e.ne.symm).symm)
  · intro i j ij
    have ne := σ.injective.ne (h.edge i j ij).ne
    simp only [comp_apply]
    rcases changeEdge (hr i) with hi|hi
    · rcases changeEdge (hr j) with hj|hj
      · rw [hi,hj]; exact h.edge _ _ ij
      · rw [hj] at ne ⊢; exact (v _ ne.symm).symm
    · rw [hi] at ne ⊢; exact v _ ne
  · intro i hi
    exact hr i (σ.injective ((Equiv.swap_apply_right a (f hub)).trans hi))

variable {n : ℕ} {K : SimpleGraph (Fin (n+1))} {p : Fin (n+1)}

def base (p : Fin (n+1)) (K : SimpleGraph (Fin (n+1))) := K.comap p.succAbove

theorem project (size : 7 ≤ n) (u : Universal K p) (q : Quiet K) :
    base p (step F K) = step C (base p K) := by
  ext i j
  constructor
  · intro e
    by_cases old : K.Adj (p.succAbove i) (p.succAbove j)
    · exact .inl old
    obtain ⟨r,h,hr⟩ := avoidHub q u (show (step F K).Adj _ _ from e) old
    choose s hs using fun k => Fin.exists_succAbove_eq (hr k).symm
    have c : Chain (base p K) i j s := by
      refine ⟨?_, Fin.succAbove_right_injective ((hs 0).trans h.first),
        Fin.succAbove_right_injective ((hs 5).trans h.last), ?_⟩
      · intro k l eq; apply h.inj; rw [← hs,← hs,eq]
      · intro k l kl
        change K.Adj (p.succAbove (s k)) (p.succAbove (s l))
        rw [hs,hs]; exact h.edge k l kl
    exact .inr ⟨s,c.copy⟩
  · rintro (old|⟨r,w⟩)
    · exact grows F K old
    obtain ⟨s,h,_⟩ := w.chain
    exact liftRim (by simp; omega) u (r := p.succAbove ∘ s)
      ⟨Fin.succAbove_right_injective.comp h.inj, congrArg _ h.first, congrArg _ h.last,
       fun k l kl => h.edge k l kl⟩ (fun k => (p.succAbove_ne _).symm)

theorem quietBlock (size : 7 ≤ n) (t : ℕ)
    (q : ∀ i ≤ M C n, Quiet (run F K (t+i))) :
    Fixed F K (t + M C n) := by
  by_cases has : ∃ a, Universal (run F K t) a
  · obtain ⟨a,u⟩ := has
    have allU (i : ℕ) := u.mono (increasing F K (Nat.le_add_right t i))
    have proj (i : ℕ) (hi : i ≤ M C n + 1) :
        base a (run F K (t+i)) = run C (base a (run F K t)) i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← Nat.add_assoc, run, project size (allU i) (q i (by omega)), ih (by omega)]
        rfl
    have eq := (tau_le C _).mp (le_M C (base a (run F K t)))
    unfold Fixed at eq
    rw [← proj _ le_rfl, ← proj _ (by omega), ← Nat.add_assoc] at eq
    apply le_antisymm _ (grows _ _)
    intro x y e
    by_cases xa : x = a
    · subst x; exact allU _ y e.ne
    by_cases ya : y = a
    · subst y; exact (allU _ x e.ne.symm).symm
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq xa
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ya
    change (base a (run F K (t+M C n))).Adj i j
    rw [← eq]; exact e
  · apply later F K _ (Nat.le_add_right _ _)
    apply le_antisymm _ (grows _ _)
    intro x y e
    by_contra miss
    obtain ⟨f,w⟩ := Or.resolve_left (show (step F (run F K t)).Adj x y from e) miss
    exact has ⟨_,q 0 (Nat.zero_le _) w miss⟩

end PendantWheel
