module

public import EH26.CellsLayer

/-! Every piece is coded by the same number of threshold triples,
regardless of sample size. All coordinates beyond the first n triples
are irrelevant. The pullback along an arbitrary feature map is allowed. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar.Field.Uni Geo.Words.Game.Marker

abbrev Data := Nat → Layer
def zero : Data := fun _ _ _ => 0

def region (n : Nat) (z : Data) (x : Row) := ∀ i < n, layer i (z i) x

def stack (n : Nat) (z : Data) (c : Layer) : Data := fun i => if i = n then c else z i

theorem region_stack (n : Nat) (z : Data) (c : Layer) (x : Row) :
    region (n+1) (stack n z c) x ↔ region n z x ∧ layer n c x := by
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [stack,show i ≠ n by omega] using h i (by omega),
      by simpa [stack] using h n (by omega)⟩
  · intro h i hi
    by_cases e : i = n
    · subst i; simpa [stack] using h.2
    · simpa [stack,e] using h.1 i (by omega)

def cells : Nat → List Row → List Data
  | 0, _ => [zero]
  | n+1, l => pairs (stack n) (cells n (project n l)) (choices l)

theorem cover (n : Nat) (l : List Row) (x : Row) :
    ∃ z ∈ cells n l, region n z x ∧ ∀ y, region n z y → Fixed n l x y := by
  induction n generalizing l with
  | zero => exact ⟨_,List.mem_cons_self,fun i h => False.elim (by omega),fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨z,hz,rz,fz⟩ := ih (project n l)
    obtain ⟨c,hc,lc,fc⟩ := layer_exists n l x
    refine ⟨_,pair_mem.mpr ⟨_,hz,_,hc,rfl⟩,(region_stack ..).mpr ⟨rz,lc⟩,fun y e => ?_⟩
    obtain ⟨r,k⟩ := (region_stack ..).mp e
    exact fc y (fz y r) k

variable {A D : Type}

theorem small_cells (n : Nat) {f : List A → List Row} (h : Small f) :
    Small (fun xs => cells n (f xs)) := by
  induction n generalizing f with
  | zero => exact Small.const _
  | succ n ih =>
    have o : Small (fun xs => options (f xs)) :=
      (Small.const [disabled]).append (h.map enabled)
    exact (ih (h.append (h.prod h (compareRows n)))).prod (o.prod (o.prod o Prod.mk) triple)
      (stack n)

structure Lift (test : A → D → Prop) where
  dim : Nat
  features : D → Row
  forms : List (A → Row)
  reads : ∀ a x y, Fixed dim (forms.map (· a)) (features x) (features y) →
    (test a x ↔ test a y)

def pieces (φ : D → Row) (n : Nat) (z : Data) (x : D) := region n z (φ x)

namespace Lift
variable {test : A → D → Prop} (P : Lift test)

def sample (xs : List A) := pairs (fun f a => f a) P.forms xs

def format (U : D → D → Prop) (encode : Data → D) :=
  ∀ z x, pieces P.features P.dim z x →
    ∀ y, U (encode z) y ↔ pieces P.features P.dim z y

theorem uniform {U : D → D → Prop} {encode : Data → D} (h : P.format U encode) :
    ∃ d, ∃ rs : List (List A → D), ∀ xs, ∀ x : D, ∃ r ∈ rs, ∃ zs : List A,
      zs.Sublist xs ∧ zs.length ≤ d ∧ U (r zs) x ∧
      ∀ a ∈ xs, ∀ y, U (r zs) y → (test a x ↔ test a y) := by
  have p : Small P.sample := (Small.const P.forms).prod Small.draws (fun f a => f a)
  obtain ⟨d,rs,g⟩ := (small_cells P.dim p).rules zero
  refine ⟨d,rs.map (fun f as => encode (f as)),fun xs x => ?_⟩
  obtain ⟨z,hz,rz,fz⟩ := cover P.dim (P.sample xs) (P.features x)
  obtain ⟨r,hr,zs,s,l,e⟩ := g xs z hz
  refine ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,zs,s,l,?_⟩
  rw [e]
  refine ⟨(h z x rz x).mpr rz,fun a ha y hy => P.reads a x y ?_⟩
  intro b hb
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
  exact fz _ ((h z x rz y).mp hy) _ (pair_mem.mpr ⟨_,hf,_,ha,rfl⟩)

variable {S : System D} {s : Nat} {encode : Data → D}

theorem described (h : P.format (S.member s) encode) :
    ∃ d, ∃ rs : List (List A → D), ∀ L : Dist A, ∀ n,
      Described L (fun a z => Varies S s z (test a)) (S.member s) n d rs := by
  obtain ⟨d,rs,t⟩ := P.uniform h
  refine ⟨d,rs,fun _ _ xs _ _ x => ?_⟩
  obtain ⟨r,hr,zs,u,l,m,g⟩ := t xs x
  refine ⟨r,hr,zs,u,l,m,fun a ha v => ?_⟩
  obtain ⟨x',p,y',q,w⟩ := v
  exact w ((g a ha _ p).symm.trans (g a ha _ q))

theorem designs (h : P.format (S.member s) encode) :
    ∃ c d, ∀ a, 4+c+3*d ≤ a → ∀ L : Dist A, ∃ J : Design A S s,
      J.law = L ∧ J.test = test ∧ J.error = precision a ∧ J.size ≤ 2^(digits a c d) := by
  obtain ⟨d,rs,t⟩ := P.described h
  exact ⟨rs.length,d,fun a ha L => design L test rs d a ha (t L _)⟩

end Lift
end EH26.Cells
