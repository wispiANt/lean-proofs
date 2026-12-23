module

public import RainbowP5.Raw

@[expose] public section
namespace RainbowP5
variable {V : Type}

structure Graph (V : Type) where
  edge : Color → V → V → Prop
  symm : ∀ {c x y}, edge c x y → edge c y x
  loopless : ∀ {c x y}, edge c x y → x ≠ y

namespace Graph
variable (G : Graph V)

def Free : Prop :=
  ∀ ⦃a b c d : Color⦄ ⦃z y x u v : V⦄, [a,b,c,d].Nodup →
    G.edge a z y → G.edge b y x → G.edge c x u → G.edge d u v →
    [z,y,x,u,v].Nodup → False

-- On a finite vertex set this is equivalent to cardinality at least four.
def many (p : V → Prop) : Prop :=
  ∀ l : List V, l.length ≤ 3 → ∃ y, p y ∧ y ∉ l

def high (x : V) (c : Color) := many (G.edge c x)
def arm (x : V) (c d : Color) := many fun y => G.edge c x y ∧ G.high y d
def forkAt (x : V) (c d : Color) := G.arm x c d ∨ G.arm x d c

theorem incompatible (h : G.Free) (x : V) {a b c d : Color}
    (hd : [a,b,c,d].Nodup) (ha : G.arm x a b) (hc : G.arm x c d) : False := by
  obtain ⟨y, ⟨xy, hy⟩, _⟩ := ha [] (by simp)
  obtain ⟨z, yz, hz⟩ := hy [x] (by simp)
  obtain ⟨u, ⟨xu, hu⟩, hu'⟩ := hc [y,z] (by simp)
  obtain ⟨v, uv, hv⟩ := hu [x,y,z] (by simp)
  refine h (by simp [List.nodup_cons] at *; grind) (G.symm yz) (G.symm xy) xu uv ?_
  have hxy := G.loopless xy
  have hyz := G.loopless yz
  have hxu := G.loopless xu
  have huv := G.loopless uv
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at *
  grind

theorem disjoint (h : G.Free) (x : V) {a b c d : Color}
    (hd : [a,b,c,d].Nodup) (ha : G.forkAt x a b) (hc : G.forkAt x c d) : False := by
  rcases ha with ha|ha <;> rcases hc with hc|hc <;>
    exact G.incompatible h x (by simp [List.nodup_cons] at *; grind) ha hc

set_option synthInstance.maxSize 4096
private theorem extendFamily : ∀ a b c d e f : Bool,
    (a → f → False) → (b → e → False) → (c → d → False) →
    ∃ s : Fin 8, (a → family s 0 1) ∧ (b → family s 0 2) ∧
      (c → family s 0 3) ∧ (d → family s 1 2) ∧
      (e → family s 1 3) ∧ (f → family s 2 3) := by decide +kernel

private theorem encode : ∀ (s : Fin 8) (a b c d : Bool), ∃ x : Raw,
    x.val / 16 = s.val ∧ hasColor x 0 = a ∧ hasColor x 1 = b ∧
    hasColor x 2 = c ∧ hasColor x 3 = d := by decide +kernel

private theorem four : ∀ c : Color, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide

theorem assign (h : G.Free) (x : V) : ∃ t : Raw,
    (∀ c, hasColor t c ↔ G.high x c) ∧
    ∀ c d, c ≠ d → G.arm x c d → family (t.val / 16) c d := by
  classical
  have aux := extendFamily (decide (G.forkAt x 0 1)) (decide (G.forkAt x 0 2))
    (decide (G.forkAt x 0 3)) (decide (G.forkAt x 1 2))
    (decide (G.forkAt x 1 3)) (decide (G.forkAt x 2 3))
  simp only [decide_eq_true_eq] at aux
  obtain ⟨s, h01,h02,h03,h12,h13,h23⟩ := aux (G.disjoint h x (by decide))
    (G.disjoint h x (by decide)) (G.disjoint h x (by decide))
  obtain ⟨t, ht, p,q,r,u⟩ := encode s (decide (G.high x 0)) (decide (G.high x 1))
    (decide (G.high x 2)) (decide (G.high x 3))
  refine ⟨t, ?_, ?_⟩
  · intro c
    rcases four c with rfl|rfl|rfl|rfl <;> simp [p,q,r,u]
  · rw [ht]
    have sym : ∀ (i : Fin 8) (c d : Color), family i c d = family i d c := by decide
    unfold forkAt at *
    intro c d ne arm
    rcases four c with rfl|rfl|rfl|rfl <;> rcases four d with rfl|rfl|rfl|rfl <;>
      first
      | exact (ne rfl).elim
      | (first | apply h01 | apply h02 | apply h03 | apply h12 | apply h13 | apply h23)
        exact Or.inl arm
      | rw [sym]
        (first | apply h01 | apply h02 | apply h03 | apply h12 | apply h13 | apply h23)
        exact Or.inr arm

private theorem exceptions (p : V → Prop) :
    ∃ l : List V, l.length ≤ 3 ∧ ∀ y, p y → y ∉ l → many p := by
  classical
  by_cases h : many p
  · exact ⟨[], by simp, fun _ _ _ => h⟩
  unfold many at h
  obtain ⟨l,hl⟩ := Classical.not_forall.mp h
  have hn := Classical.not_imp.mp hl
  exact ⟨l, hn.1, fun y hy ny => (hn.2 ⟨y,hy,ny⟩).elim⟩

private theorem others : ∀ c : Color, ∃ i j k : Color,
    ∀ d : Color, c ≠ d → d = i ∨ d = j ∨ d = k := by decide +kernel

theorem cleanSide (t : V → Raw)
    (ht : ∀ x, (∀ c, hasColor (t x) c ↔ G.high x c) ∧
      ∀ c d, c ≠ d → G.arm x c d → family ((t x).val / 16) c d)
    (c : Color) (x : V) : ∃ l : List V, l.length ≤ 12 ∧
      ∀ y, G.edge c x y → y ∉ l → side (t x) (t y) c := by
  obtain ⟨i,j,k,cover⟩ := others c
  obtain ⟨l,hl,el⟩ := exceptions (G.edge c x)
  obtain ⟨a,ha,ea⟩ := exceptions (fun y => G.edge c x y ∧ G.high y i)
  obtain ⟨b,hb,eb⟩ := exceptions (fun y => G.edge c x y ∧ G.high y j)
  obtain ⟨r,hr,er⟩ := exceptions (fun y => G.edge c x y ∧ G.high y k)
  refine ⟨l ++ a ++ b ++ r, by simp only [List.length_append]; omega, ?_⟩
  intro y xy ny
  simp only [List.mem_append, not_or] at ny
  rw [side, Bool.and_eq_true]
  refine ⟨((ht x).1 c).mpr (el y xy ny.1.1.1), decide_eq_true ?_⟩
  intro d hd hy
  apply (ht x).2 c d hd
  have highY := ((ht y).1 d).mp hy
  rcases cover d hd with rfl|rfl|rfl
  · exact ea y ⟨xy,highY⟩ ny.1.1.2
  · exact eb y ⟨xy,highY⟩ ny.1.2
  · exact er y ⟨xy,highY⟩ ny.2

end Graph
end RainbowP5
