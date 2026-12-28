module

public import Joined.Long.MeanBound
public import Joined.NodeDesignAvailable
public import Joined.NodeRecoveryWindow

@[expose] public section

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise

namespace WindowMean

/-- A choice of the designated labels and of the weights at one index. `M` and `T` are the
marked holes and repeats, `w` and `v` the weights of the two parts. -/
structure Design {a : Parameters} (b : Split a) where
  slots : ℕ
  A : Row b.m
  M : Row b.m
  label : Fin slots ↪ Fin b.N
  T : Row b.N
  w : Fin b.m → ℝ
  v : Fin b.N → ℝ

/-- The conditions of (31.1) on a design. `z` is the number of rows' worth of slots kept
for the root. -/
structure Design.Fits {a : Parameters} {b : Split a} (D : Design b) (z : ℕ) (S β : ℝ)
    (c : Fin a.n → ℝ) (φ : Fin b.m ↪ Fin a.n) (ψ : Fin b.N ↪ Fin a.n) : Prop where
  holes_sub : D.M ⊆ D.A
  repeats_sub : D.T ⊆ univ.map D.label
  prefix_eq : D.T = (univ.filter fun j : Fin D.slots => j.val < D.T.card).map D.label
  holes_card : D.A.card + z = a.t
  repeats_card : b.N + D.slots + z = a.r * b.g
  inside : NodeWeights a.r b.K D.M.card S β D.w fun x => c (φ x)
  outside : NodeWeights a.r b.g D.T.card S β D.v fun x => c (ψ x)

/-- Two increasing labelings of the parts. -/
structure Parts {a : Parameters} (b : Split a) where
  φ : Fin b.m ↪ Fin a.n
  ψ : Fin b.N ↪ Fin a.n
  map_φ : univ.map φ = initialSegment a.n b.m
  map_ψ : univ.map ψ = (initialSegment a.n b.m)ᶜ
  mono_φ : StrictMono φ
  mono_ψ : StrictMono ψ

abbrev Design.Outcome {a : Parameters} {b : Split a} (_ : Design b) :=
  Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N)

/-- The law of the two random placements of the designated labels. -/
noncomputable def Design.mass {a : Parameters} {b : Split a} (D : Design b) (x : D.Outcome) : ℝ :=
  nodeDesignMass (fun π : Equiv.Perm (Fin b.m) => ∏ x ∈ π • D.M, D.w x)
    (fun ρ : Equiv.Perm (Fin b.N) => ∏ y ∈ ρ • D.T, D.v y) x

/-- The numbers fixed along the sequence in (31.1). -/
structure Constants where
  Q : ℕ
  J : ℕ
  δ : ℝ
  C : ℝ
  H₁ : ℝ
  d : ℝ

noncomputable def lowClip {a : Parameters} (b : Split a) : ℕ := ⌊b.P^(11/10:ℝ)⌋₊

/-- The tree, its leaves and the data of the leaves for one design. -/
structure Tree {a : Parameters} {b : Split a} (D : Design b) (X : Parts b) (B : Family a.n)
    (p : PrecisionScore a.n) (k : Constants) where
  internal : Finset RowVertex
  leaves : Finset RowVertex
  left : RowVertex → RowVertex
  right : RowVertex → RowVertex
  σ : Equiv.Perm (Fin b.m) → Fin (D.Aᶜ.card) ↪ Fin a.n
  τ : Equiv.Perm (Fin b.N) → Fin ((univ.map D.label)ᶜ.card) ↪ Fin a.n

namespace Tree

variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants}

def root (_ : Tree D X B p k) : RowVertex := (range a.r, a.r / k.Q)

noncomputable def recipients (t : Tree D X B p k) (V : Finset ℕ) : Row b.N :=
  nodeRecipients D.label (t.left t.root).1 (t.right t.root).1 V

/-- The repeats which the rows `V` receive. -/
noncomputable def slots (t : Tree D X B p k) (V : Finset ℕ) (x : D.Outcome) : Row a.n :=
  (x.2 • t.recipients V).map X.ψ

noncomputable def width (_ : Tree D X B p k) : ℝ := 4*3*b.P^(1/100:ℝ)*b.g/b.P^2

noncomputable def rows (_ : Tree D X B p k) : Family a.n :=
  modifiedRows (initialSegment a.n b.m) p.coeff b.K p.intercept k.δ (k.δ/(100*k.Q)) b.P B

noncomputable def order (t : Tree D X B p k) (x : D.Outcome) :
    ArtificialOrder (D.Aᶜ.card) ((univ.map D.label)ᶜ.card) a.n :=
  nodeOrder (t.σ x.1) (t.τ x.2) (initialSegment a.n b.m) p.coeff b.K b.g (lowClip b)
    (10*k.Q*lowClip b) k.Q k.J p.intercept k.δ (k.δ/(100*k.Q)) b.P B

/-- Everything known about the leaves of the tree. -/
structure Good (t : Tree D X B p k) : Prop where
  scales : NodeLeafScales (D.Aᶜ.card) ((univ.map D.label)ᶜ.card) a.r b.K b.g (lowClip b)
    (10*k.Q*lowClip b) b.P p.scale t.width (4*b.P^(1/100:ℝ)) (2*3) k.d
  layout : NodeLayout k.Q (a.r%2) t.root t.internal t.leaves t.left t.right
  sum_leaves : ∀ f : ℕ → ℝ, (∑ j ∈ t.leaves, ∑ x ∈ j.1, f x) = ∑ x ∈ range a.r, f x
  mono_σ : ∀ π, StrictMono (t.σ π)
  map_σ : ∀ π, univ.map (t.σ π) = (π • D.Aᶜ).map X.φ
  mono_τ : ∀ ρ, StrictMono (t.τ ρ)
  map_τ : ∀ ρ, univ.map (t.τ ρ) = (ρ • (univ.map D.label)ᶜ).map X.ψ
  mass_nonneg : ∀ x, 0 ≤ D.mass x
  mass_one : ∑ x, D.mass x = 1
  pools : ∀ i ∈ t.leaves, NodeLeafPools (fun x : D.Outcome => t.σ x.1) (fun x => t.τ x.2)
    (initialSegment a.n b.m) t.slots i.1 (fun j => (t.recipients {j}).card) b.g a.r t.width
  bias : ∀ i ∈ t.leaves, NodeLeafBias D.mass (fun x : D.Outcome => t.σ x.1) (fun x => t.τ x.2)
    t.slots i.1 p.coeff b.K b.g (lowClip b) (10*k.Q*lowClip b) p.intercept (k.δ/(100*k.Q)) b.P
    (2*Real.exp 6*(Real.exp 1+Real.exp (576*Real.exp (12*k.C))))
  moments : ∀ i ∈ t.leaves, NodeLeafMoments D.mass (fun x : D.Outcome => t.σ x.1)
    (fun x => t.τ x.2) t.slots i.1 (fun j => (t.recipients {j}).card) b.K b.g (lowClip b)
    (10*k.Q*lowClip b) t.rows (2*k.H₁+1) p.scale

/-- The exponent and the scale of the moment condition on a leaf. -/
noncomputable def exponent (i : RowVertex) : ℝ := if i.1.card = 3 then 16 else 3

/-- A goal which some cap law reaches on every leaf, with the moment bound `T₀`. -/
def Certified (t : Tree D X B p k) (T₀ : ℝ) (goal : RowVertex → ℝ) : Prop :=
  ∀ i ∈ t.leaves, ∃ cap : D.Outcome → AdjacentRankCap,
    goal i ≤ ∑ x, D.mass x * nodeEval (t.order x) (t.slots i.1 x) i.1.card (cap x)
      (fun z => (z:ℝ)) ∧
    (∑ x, D.mass x * nodeEval (t.order x) (t.slots i.1 x) i.1.card (cap x)
      (fun z => |(z:ℝ)|^(exponent i))) ≤ T₀*(if i.1.card = 3 then b.P else p.scale)^(exponent i)

end Tree

/-- What is known about the score and the family at one index. -/
structure ScoreFacts {a : Parameters} (b : Split a) (B : Family a.n) (p : PrecisionScore a.n)
    (C : ℝ) : Prop where
  score : NodeScore (initialSegment a.n b.m) p.coeff
  shifted : Shifted B
  inside : ∑ i ∈ initialSegment a.n b.m, p.coeff i = 0
  outside : ∑ i ∈ (initialSegment a.n b.m)ᶜ, p.coeff i = 0
  bound : ∀ x, |p.coeff x| ≤ C
  energy : (∑ x, p.coeff x^2) ≤ a.r*p.scale^2

/-- (31.1) in the form used for (33.2). The constants `A₁, H₁, C` come before all others. -/
theorem tree_bound {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (hp : PrecisionBound s K p)
    (hS : LongScale s K p) :
    ∃ A₁ H₁ C : ℝ, 0 < A₁ ∧ 0 ≤ H₁ ∧ 1 ≤ C ∧
    ∀ (Q : ℕ) (β δ d T₀ : ℝ), 128 ≤ Q → Even Q → 0 < β → β ≤ 1 → 0 < δ → δ < 1/20 → 1 ≤ T₀ →
    ∀ ξ : ℝ, 0 < ξ → ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    ∃ X : Parts b, ScoreFacts b (s.family i) (p i) C ∧
    ∀ D : Design b, D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ →
    ∃ t : Tree D X (s.family i) (p i) ⟨Q,12,δ,C,H₁,d⟩, t.Good ∧
    ∀ goal : RowVertex → ℝ, t.Certified T₀ goal →
      (∑ i ∈ t.leaves, goal i)/(s.params i).r ≤
        12/Q + (A₁/(δ^2*(Q:ℝ)^9) + ξ)*(p i).budget b := by
  obtain ⟨A₀,H₁,C,hA,hH,hC,h⟩ := node_recovery_window hs hCase hLoc hp hS
  refine ⟨480*A₀*Real.exp ((6:ℝ)+1),H₁,C,by positivity,hH,hC,?_⟩
  intro Q β δ d T₀ hQ he hβ hβ' hδ hδ' hT ξ hξ
  filter_upwards [h Q 12 β δ d T₀ hQ (by norm_num) (Nat.even_iff.mp he) hβ hβ' hδ hδ' hT ξ hξ]
    with i hi b
  obtain ⟨φ,ψ,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hi⟩ := hi
  refine ⟨⟨φ,ψ,h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇,h₈,h₉,h₁₀⟩,?_⟩
  intro D hD
  obtain ⟨hsc,U,V,l,r,hl,hsum,σ,τ,hσ,hτ,hm,hm',hleaf,hgoal⟩ := hi D.A D.M D.label D.T hD.holes_sub
    hD.repeats_sub hD.prefix_eq hD.holes_card hD.repeats_card rfl rfl D.w D.v hD.inside hD.outside
  refine ⟨⟨U,V,l,r,σ,τ⟩,⟨hsc,hl,hsum,fun π => (hσ π).1,fun π => (hσ π).2,fun π => (hτ π).1,
    fun π => (hτ π).2,hm,hm',fun i hi => (hleaf i hi).1,fun i hi => (hleaf i hi).2.1,
    fun i hi => (hleaf i hi).2.2⟩,?_⟩
  intro goal hg
  refine (hgoal goal hg).trans (le_of_eq ?_)
  norm_num
  ring

end WindowMean
