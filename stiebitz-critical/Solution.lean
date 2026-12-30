module
public import Join
@[expose] public section
namespace Stiebitz

theorem finish {n m r : ℕ} (hr : 2 ≤ r) (hn : 0 < n) (H : SimpleGraph (Fin n))
    (G : SimpleGraph (Fin m)) (crit : IsChromaticCritical G (r+2))
    (f : Fin n ↪ Fin m) (sub : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) :
    ∃ l ≤ (5*(r+1)+18)*n, ∃ K : SimpleGraph (Fin l), IsChromaticCritical K (r+2) ∧
      ∃ g : Fin n ↪ Fin l, ∀ u v, H.Adj u v ↔ K.Adj (g u) (g v) := by
  have pull {x y} (h : G.Adj (f x) (f y)) :
      ∃ c : Fin n → I r, c x = c y ∧
        ∀ ⦃i j⦄, H.Adj i j → c i = c j → PairOf x y i j := by
    obtain ⟨d,hd⟩ := crit.2.2.2 _ _ h
    refine ⟨d ∘ f,?_,fun {i j} he eq => ?_⟩
    · by_contra ne
      apply crit.2.1
      refine ⟨d,fun {u v} huv eq => ?_⟩
      rcases hd huv eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ne eq
      · exact ne eq.symm
    · simpa [PairOf,f.injective.eq_iff] using hd (sub i j he) eq
  by_cases h : Paint H (r+1)
  · exact small (⟨1,by omega⟩ : I r) ⟨2,by omega⟩ (by intro he; cases he)
      (by intro he; cases he) (by intro he; cases he) H hn h
      (fun i j he => pull (sub i j he))
  have onto : Function.Surjective f := by
    intro x
    by_contra hx
    obtain ⟨d,hd⟩ := crit.2.2.1 x
    apply h
    refine ⟨d ∘ f,fun {i j} he eq => ?_⟩
    exact (hd (sub i j he) eq).elim (fun hi => hx ⟨i,hi⟩) (fun hj => hx ⟨j,hj⟩)
  have le : m ≤ n := by simpa using Fintype.card_le_of_surjective f onto
  refine ⟨m,le.trans (Nat.le_mul_of_pos_left _ (by omega)),G,crit,f,fun i j =>
    ⟨sub i j,fun he => ?_⟩⟩
  by_contra hn'
  obtain ⟨d,_,hd⟩ := pull he
  apply h
  refine ⟨d,fun {x y} hxy eq => ?_⟩
  rcases hd hxy eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hn' hxy
  · exact hn' hxy.symm

theorem linear_host :
    ∀ k : ℕ, 4 ≤ k → ∀ n : ℕ, 0 < n → ∀ H : SimpleGraph (Fin n),
      (∃ m : ℕ, ∃ G : SimpleGraph (Fin m), IsChromaticCritical G k ∧
        ∃ f : Fin n ↪ Fin m, ∀ u v, H.Adj u v → G.Adj (f u) (f v)) →
      ∃ m : ℕ, m ≤ (5 * (k - 1) + 18) * n ∧
        ∃ G : SimpleGraph (Fin m), IsChromaticCritical G k ∧
          ∃ f : Fin n ↪ Fin m, ∀ u v, H.Adj u v ↔ G.Adj (f u) (f v) := by
  rintro (_|_|k) hk n hn H ⟨m,G,crit,f,sub⟩
  · omega
  · omega
  exact finish (r := k) (by omega) hn H G crit f sub

end Stiebitz
#print axioms Stiebitz.linear_host
