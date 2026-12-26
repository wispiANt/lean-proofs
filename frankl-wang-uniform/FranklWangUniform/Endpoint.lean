module

public import FranklWangUniform.Lifting

@[expose] public section

namespace FranklWangUniform

open Finset

/-- Parameters of the endpoint argument, after choosing the largest dimension at fixed `d`. -/
structure EndpointParameters where
  d : ℕ
  l : ℕ
  two_le_d : 2 ≤ d
  one_le_l : 1 ≤ l
  l_lt_d : l < d
  d_le_two_l : d ≤ 2 * l
  comparison : -2 * (d : ℤ)^2 + d * (l : ℤ) + 2 * (l : ℤ)^2 + 3 * d - 3 * l - 1 ≤ 0
  lower_gap : 7 * l + 4 ≤ 25 * (d - l)
  lower_l : 7 * d ≤ 9 * l + 10

namespace EndpointParameters

def q (p : EndpointParameters) : ℕ := p.d + p.l

def n (p : EndpointParameters) : ℕ := p.q + p.d + 1

def P (p : EndpointParameters) : ℤ :=
  -2 * (p.d : ℤ)^2 + p.d * (p.l : ℤ) + 2 * (p.l : ℤ)^2 + 3 * p.d - 3 * p.l - 1

end EndpointParameters

variable {n : ℕ}

def LeftShifted (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ i j : Fin n, i < j → j ∈ A → i ∉ A → insert i (A.erase j) ∈ F

def RightShifted (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ i j : Fin n, i < j → i ∈ A → j ∉ A → insert j (A.erase i) ∈ F

def PairwiseIntersecting (t : ℕ) (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

noncomputable section

def density (Q : Finset (Fin n)) (j : ℕ) (F : Family n) : ℚ :=
  (F ∩ Q.powersetCard j).card / (Q.card.choose j : ℚ)

def cliqueLayer (Q : Finset (Fin n)) (j : ℕ) (F : Family n) : Family n :=
  (Q.powersetCard (j + 1)).filter fun A => ∀ v ∈ A, A.erase v ∈ F

def penalty (p : EndpointParameters) (j : ℕ) : ℚ :=
  (p.d - 1 : ℕ) / ((j : ℚ) * (j - 1 : ℕ))

def penaltyRanks (p : EndpointParameters) : Finset ℕ :=
  Ico (p.l + 1) p.d

def localScore (p : EndpointParameters) (Q : Finset (Fin n)) (F : Family n) : ℚ :=
  (1 + (p.d - 1 : ℕ) / (p.l : ℚ)) * density Q p.l F +
    density Q (p.l + 1) (cliqueLayer Q p.l F) -
    ∑ j ∈ penaltyRanks p, penalty p j * density Q j F

def InitialIn (W Q : Finset (Fin n)) : Prop :=
  W ⊆ Q ∧ ∀ i ∈ W, ∀ j ∈ Q \ W, i < j

def ShiftedIn (Q : Finset (Fin n)) (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ i ∈ Q, ∀ j ∈ A, i < j → i ∉ A → insert i (A.erase j) ∈ F

/-- The local score bound, with the equality information on the target layer. -/
def LocalScoreBound : Prop :=
  ∀ (p : EndpointParameters) {n} (Q : Finset (Fin n)) (F : Family n),
    Q.card = p.q → F ⊆ Q.powerset → PairwiseIntersecting 1 F →
    (∀ A ∈ F, ∀ B ⊆ Q, A ⊆ B → B ∈ F) →
    localScore p Q F ≤ 2 * p.l / (p.q : ℚ) ∧
      (ShiftedIn Q F → localScore p Q F = 2 * p.l / (p.q : ℚ) →
        ((p.d - p.l = 1 ∧ ∃ W, W.card = 1 ∧ InitialIn W Q ∧
          F ∩ Q.powersetCard p.l = (Q.powersetCard p.l).filter (W ⊆ ·)) ∨
        (p.P = 0 ∧ ∃ W, W.card = 3 ∧ InitialIn W Q ∧
          F ∩ Q.powersetCard p.l = (Q.powersetCard p.l).filter
            fun A => 2 ≤ (A ∩ W).card)))

/-- Separate the first two points. The remaining sets keep their original labels. -/
structure TailData (p : EndpointParameters) where
  H : Family p.n
  uniform : Uniform p.d H
  unionBound : ThreeUnion H
  shifted : RightShifted H

namespace TailData

variable {p : EndpointParameters} (T : TailData p)

def first (_ : TailData p) : Fin p.n := ⟨0, by unfold EndpointParameters.n; omega⟩

def second (_ : TailData p) : Fin p.n := ⟨1, by have := p.two_le_d; unfold EndpointParameters.n EndpointParameters.q; omega⟩

def tail : Finset (Fin p.n) := univ \ {T.first, T.second}

def legal : Family p.n :=
  ((T.H ∩ T.tail.powersetCard p.d).biUnion Finset.powerset)

def forbidden (j : ℕ) : Family p.n := T.tail.powersetCard j \ T.legal

def single : Family p.n :=
  (T.tail.powersetCard (p.d - 1)).filter fun x => insert T.second x ∈ T.H

def double : Family p.n :=
  (T.tail.powersetCard (p.d - 2)).filter fun c => insert T.first (insert T.second c) ∈ T.H

def legalComplements (Q : Finset (Fin p.n)) : Family p.n :=
  Q.powerset.filter fun A => Q \ A ∈ T.legal

def phi (Q : Finset (Fin p.n)) : ℚ :=
  let F := T.legalComplements Q
  let alpha := density Q p.l F
  let beta := density Q (p.l + 1) (cliqueLayer Q p.l F)
  2 * (1 - alpha) - beta + ∑ j ∈ penaltyRanks p, penalty p j * (density Q j F - alpha)

def BasePartition : Prop :=
  ∀ R ∈ T.forbidden (p.l + 1), ∀ x S : Finset (Fin p.n),
    x.card = p.d - 1 → S.card = p.d - 1 → Disjoint x S → x ∪ S = T.tail \ R →
    x ∈ T.single ∨ S ∈ T.single

end TailData

/-- The missing-set count and its equality information. -/
def MissingSetCount : Prop :=
  ∀ {p} (T : TailData p),
    (p.q : ℚ) / p.d * (∑ x ∈ T.single, T.phi (T.tail \ x)) ≤ (T.forbidden p.d).card ∧
    ((p.q : ℚ) / p.d * (∑ x ∈ T.single, T.phi (T.tail \ x)) =
      (T.forbidden p.d).card → T.BasePartition)

/-- The strict average surplus over a double tail, written as a sum to eliminate the common denominator. -/
def DoubleSectionSurplus : Prop :=
  ∀ {p} (T : TailData p), ∀ c ∈ T.double,
    (p.d : ℚ) * (p.d - 1 : ℕ) / p.q <
      ∑ v ∈ T.tail \ c, (T.phi ((T.tail \ c).erase v) - 2 * p.d / (p.q : ℚ))

/-- The complementary forms of the two models, a pair for `i = 0` and a five-set for `i = 1`. -/
def ComplementModel (d : ℕ) (H : Family n) (i : ℕ) : Prop :=
  ∃ W : Finset (Fin n), W.card = 2 + 3 * i ∧
    H = (layer n d).filter fun A => (A ∩ W).card ≤ i

/-- The classification of maximizers in the shifted case. -/
def ShiftedEndpointEquality : Prop :=
  ∀ {p} (T : TailData p), T.H.card = (p.n - 2).choose p.d →
    ComplementModel p.d T.H 0 ∨ (p.P = 0 ∧ ComplementModel p.d T.H 1)

end

end FranklWangUniform
