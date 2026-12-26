module

public import KSAssembly

@[expose] public section

/-!
Definitions for the exact matching prediction in Glasgow, Kwan, Sah and
Sawhney, The Exact Rank of Sparse Random Graphs, arXiv:2303.05435v1 §13.1.
The two copies of Fin n index the two sides. The weight of a labelled edge
set s is p^|s| (1-p)^(n²-|s|). There is no conditioning on the core.
-/
namespace KarpSipser
open KS KSRandom KSAssembly KSAttachment Finset Filter Topology
noncomputable section

/-- Equality for every legal order of the degree-one removals. The k
removed endpoints per side are excluded from the isolate counts. -/
def Attains {n : ℕ} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ (H : Fin n → Fin n → Prop) (k : ℕ), Peels E H k → Terminal H →
    nu E + max (isolates H k) (isolates (rev H) k) = n

theorem attains_iff {n : ℕ} (E : Fin n → Fin n → Prop) :
    Attains E ↔ Exact n E := by
  constructor
  · intro h
    have a := h (core E) (steps E) (run E).1 (run E).2
    rw [← iso_rev] at a
    change nu E + max (iso E) (iso (rev E)) = n at a
    unfold Exact
    omega
  · intro h H k p done
    have b := bound E rfl
    rw [Fintype.card_fin] at b
    obtain ⟨rfl,rfl⟩ := canonical p done
    unfold Exact at h
    rw [iso_rev] at b h
    change nu E + max (iso E) (isolates (rev (core E)) (steps E)) = n
    omega

open scoped Classical in
/-- Probability of a graph property for independent bipartite edges. -/
def probability (n : ℕ) (p : ℝ) (A : (Fin n → Fin n → Prop) → Prop) : ℝ :=
  ∑ s : Finset (Fin n × Fin n), if A (fun i j => (i,j) ∈ s) then
    p^s.card * (1-p)^(n*n-s.card) else 0

theorem probability_eq (n : ℕ) (p : ℝ) (A : Rel n → Prop) :
    probability n p A = mass p (fun s => A (net s)) := by
  classical
  unfold probability mass
  rw [powerset_univ]
  apply sum_congr rfl
  intro s _
  have eq : weight p s = p^s.card * (1-p)^(n*n-s.card) := by
    rw [weight,prod_const,prod_const,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_prod,Fintype.card_fin]
  rw [eq]

theorem normalized (n : ℕ) (p : ℝ) : probability n p (fun _ => True) = 1 := by
  rw [probability_eq,← avg_ind]
  simp [ind]

theorem prescribed_edges {n : ℕ} (p : ℝ) (S T : Board n) (h : Disjoint S T) :
    probability n p (fun E => cylinder S T (sample E)) =
      p^S.card * (1-p)^T.card := by
  have eq (s : Board n) : sample (net s) = s := by ext; simp [sample,net]
  rw [probability_eq]
  simp_rw [eq]
  exact cyl S T h

theorem eventually_equal (c : ℝ) :
    (fun n : ℕ => probability n (min 1 (c/n)) Attains) =ᶠ[atTop]
    (fun n : ℕ => mass (c/n) (fun s : Board n => Exact n (net s))) := by
  filter_upwards [KSApprox.eventually_valid c] with n h
  have pos : 0 < (n:ℝ) := by exact_mod_cast h.1
  rw [min_eq_right ((div_le_one pos).mpr h.2),probability_eq]
  simp_rw [attains_iff]

end
end KarpSipser
