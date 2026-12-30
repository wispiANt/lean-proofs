module
public import HY.Profile

@[expose] public section
namespace HenningYeo.Prices

def scale : ℤ := 100000000000
def light (b : ℕ) := if freq b 1 = 1 then 1 else 0
def lone (b : ℕ) : ℤ := if degree b = 1 then 1 else 0
def owner (j r : ℕ) := if j = 1 ∧ r = 1 then 1 else 0
def liftProfile (b : ℕ) := (b - 1) * 4 + 1

def edgeCost (j r a : ℕ) : ℤ :=
  (5 - (j : ℤ)) * edgesPrice j r a 0 + (j - (r : ℤ)) * edgesPrice j r a 1 +
    r * edgesPrice j r a 2 + a * sumPrice j r a

def selectedCost (b : ℕ) : ℤ :=
  (42-2*lone b)*criticalPrice - 4 * light b * swapPrice b -
    (if freq b 1 = 2 then twoPrice b else 0) -
    (labels.map fun j => (freq b j : ℤ) * insidePrice b j).sum

def externalCost (b h : ℕ) : ℤ :=
  -2*lone b*criticalPrice + h * (swapPrice (liftProfile b) +
    ((h : ℤ)-1) * reversalPrice (liftProfile b)) -
    h * outsidePrice b h 1 1 -
    (labels.map fun j => ((freq b j : ℤ) - (if j = 1 then h else 0 : ℤ)) *
      outsidePrice b h j 0).sum

def twoCost (b a d R c : ℕ) : ℤ :=
  twoPrice b + privatePrice b a + privatePrice b d +
    R * neighborPrice b + 2 * c * exchangePrice

def rate (s b j n u : ℕ) : ℤ :=
  4 * n * downPrice s b j + u * upPrice s b j +
  n * (labels.map fun k => ((freq b k : ℤ) - if k = j then 1 else 0) * bothPrice s b j k).sum

def insideCost (b j r a : ℕ) : ℤ :=
  insidePrice b j + edgesPrice j r a (1 + light b) - rate 1 b j (r - light b) a -
    (if freq b 1 = 2 ∧ j = 1 then privatePrice b a else 0) -
    (if freq b 1 = 2 ∧ j = 2 ∧ r = 1 then neighborPrice b else 0) -
    (if light b = 1 ∧ j = 1 then (a : ℤ) * (markedPrice b + reversalPrice b) else 0)

def markCost (b a : ℕ) : ℤ :=
  markedPrice b + ((a : ℤ) - 2 * ((freq b 2 : ℤ) - 1)) * thirdPrice a - 3 * exchangePrice

def outsideCost (b h j r a : ℕ) : ℤ :=
  outsidePrice b h j (owner j r) + edgesPrice j r a 0 +
    ((h : ℤ) - owner j r) * sumPrice j r a -
    rate 0 b j (if 1 < j then r else 0) (a + owner j r - h)

def moveCost (s b i k : ℕ) : ℤ :=
  downPrice s b i + upPrice s b k + bothPrice s b i k

def nextProfile (b i k : ℕ) : ℕ :=
  b + unitAt (i-1) + unitAt (if k=0 then 0 else k+1) - unitAt i - unitAt k

abbrev admissible (s b : ℕ) : Prop :=
  0 < degree b ∧ (if s = 1 then 0 < freq b 1 else freq b 5 = 0)

abbrev edgesOK : Prop :=
  ∀ j ∈ labels, ∀ r ∈ List.range (j+1), ∀ a ∈ List.range ((5-j)*(3-owner j r)+1),
    edgeCost j r a + 22*criticalPrice < 735*scale

abbrev selectedOK (b : ℕ) : Prop := admissible 1 b → 2940*scale ≤ selectedCost b

abbrev externalOK (b : ℕ) : Prop := admissible 0 b →
  ∀ h ∈ List.range (freq b 1+1), -580*scale ≤ externalCost b h

abbrev twoOK (b : ℕ) : Prop := freq b 1 = 2 →
  ∀ a ∈ List.range 9, ∀ d ∈ List.range 9, a ≤ d →
  ∀ R ∈ List.range (freq b 2 + 1), ∀ c ∈ List.range (min 3 a + 1),
    (R < a → d ≤ 3+R ∧ (d = 3+R → a ≤ c+R)) → 0 ≤ twoCost b a d R c

abbrev moveOK (s b : ℕ) : Prop := admissible s b →
  ∀ i ∈ 0 :: active b, i ≠ 1 → ∀ k ∈ 0 :: active b, k < 4+s →
    (i = k → 2 ≤ freq b i) →
    (s = 1 → 0 < freq (nextProfile b i k) 1) →
    0 ≤ moveCost s b i k +
      moveCost s (nextProfile b i k) (if k = 0 then 0 else k+1) (i-1)

abbrev insideOK (b : ℕ) : Prop := admissible 1 b →
  ∀ j ∈ active b, ∀ r ∈ List.range (j+1), light b ≤ r → r < j + light b →
  ∀ a ∈ List.range ((5-j)*(3-owner j r)+1),
    (light b = 1 → j = 1 → a ≤ freq b 2) →
    0 ≤ insideCost b j r a ∧
    (light b = 1 → j = 2 → r = 2 → 0 ≤ insideCost b j r a + markCost b a)

abbrev outsideOK (b : ℕ) : Prop := admissible 0 b →
  ∀ h ∈ List.range (freq b 1+1), ∀ j ∈ active b, ∀ r ∈ List.range (j+1),
    (j = 1 → r = 0 → h < freq b 1) → owner j r ≤ h →
    ∀ a ∈ List.range ((5-j)*(3-owner j r)+1),
      h - owner j r ≤ a → a ≤ h - owner j r + (4-j)*(3-owner j r) →
      0 ≤ outsideCost b h j r a

end HenningYeo.Prices
