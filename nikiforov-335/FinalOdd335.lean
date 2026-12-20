module

public import High335
public import OddPattern335
public import Reference335

@[expose] public section

noncomputable section
open Classical Filter SimpleGraph
namespace Trees335.Odd

variable {s : ℕ}

def bad (s : ℕ) (K : ℝ) (n : ℕ) (w : Candidate s n) : Prop :=
  1 ≤ n ∧ feasible s (n-1) ∧ w.G.IsTree ∧ Maximum n (2*s+1) (ky (2*s+1) w.G) ∧
  (positives w.G).length = s+1 ∧ w.G.IsVertexCover w.C ∧
  (∀ i j, ¬w.G.Adj (w.x (some i)) (w.x (some j))) ∧
  (∀ i, |(outside w.C w.G (w.x (some i)) : ℝ) - 4*(((n-1:ℕ):ℝ)/(4*s+1))| ≤ K) ∧
  ¬Nonempty (w.G ≃g graph s (n-1))

theorem subsequence (hs : 1 ≤ s)
    (fail : ¬ ∀ᶠ n : ℕ in atTop, structureAt (2*s+1) n) :
    ∃ K : ℝ, ∃ P Q : Pattern s, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ w : ∀ i, Candidate s (φ i), ∀ i, bad s K (φ i) (w i) ∧
        pattern (w i).x (w i).G (φ i - 1) = P ∧ reference s (φ i - 1) = Q := by
  obtain ⟨K,bounds⟩ := eventual_bounds s hs
  refine ⟨K, fixed_patterns (M := ((s:ℤ)+1)*(|⌈K⌉|+3)) hs (bad s K) ?_ ?_⟩
  · apply Eventually.of_forall
    rintro n w ⟨hn,ok,tree,_,_,cover,nh,close,_⟩
    exact ⟨tree,full_bounds w.x tree (by rw [Fintype.card_fin]; omega) cover ok nh close⟩
  · intro never
    apply fail
    filter_upwards [bounds,never,eventually_ge_atTop ((s+1)*(4*s+1)+1)] with n h no hn
    unfold structureAt
    rw [show (2*s+1)/2 = s by omega]
    dsimp only
    intro G t max
    simp only [show (2*s+1)%2 ≠ 0 by omega,ite_false]
    by_contra miss
    obtain ⟨len,C,cov,x,nh,close⟩ := h G t max
    exact no ⟨⟨G,C,x⟩,by omega,feasible_of_large s (n-1) hs (by omega),
      t,max,len,cov,nh,close,miss⟩

theorem model_compare {n : ℕ} {K : ℝ} {w : Candidate s n} (hw : bad s K n w)
    (b : ℝ) (hb : 0 ≤ b) :
    16*b^2 * sqLoss (positives w.G) s (2*b) b ≤
    16*b^2 * sqLoss (positives (graph s (n-1))) s (2*b) b := by
  obtain ⟨hn,ok,ht,max,_⟩ := hw
  have card := (graph_size ok).trans (show n-1+1 = n by omega)
  have comp := compare_model ht max (tree s (n-1)) card
  rw [Nat.card_eq_fintype_card] at card
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply odd_transfer ht (tree s (n-1)) _ hb comp
  rw [Fintype.card_fin]
  exact card.symm

/-- Strict loss excludes every recurring pattern other than the prescribed one. -/
theorem odd_phase (s : ℕ) (hs : 1 ≤ s) :
    ∀ᶠ n : ℕ in atTop, structureAt (2*s+1) n := by
  by_contra fail
  obtain ⟨K,P,Q,φ,mono,w,seq⟩ := subsequence hs fail
  let m (i : ℕ) := φ i - 1
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [mono.tendsto_atTop.eventually (eventually_ge_atTop (a+1))] with i hi
    unfold m
    omega
  have left := fixed_loss (V := fun i => Fin (φ i)) (fun i => (w i).G) (fun i => (w i).C)
    (fun i => (w i).x) P hm (Eventually.of_forall fun i => by
      obtain ⟨⟨hn,_,t,_,_,c,no,_,_⟩,tag,_⟩ := seq i
      exact ⟨by rw [Fintype.card_fin]; unfold m; omega,t,c,no,tag⟩)
  have right := reference_loss Q hm hs (Eventually.of_forall fun i => (seq i).2.2)
  have win : P.cost ≤ Q.cost := le_of_tendsto_of_tendsto left right
    (Eventually.of_forall fun i => model_compare (seq i).1 (scale s (m i)) (Real.sqrt_nonneg _))
  obtain ⟨⟨hn,ok,t,_,_,c,no,_,miss⟩,tag,ref⟩ := seq 0
  exact miss (from_cost (w 0).x ok (by rw [Fintype.card_fin];omega) t c no tag ref win)
end Trees335.Odd
