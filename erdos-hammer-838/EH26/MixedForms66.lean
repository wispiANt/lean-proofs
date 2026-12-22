module

public import EH26.LeadForms66

/-! Mixed signs with heterogeneous direction lists, on the anchored
order used by the pivot verifier. Each repeated label reads the forward
increment of its interval. Negate its row to use a right-anchored deviation. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.MixedForms66
open Std Lean.Grind Linear Group54 Basis66 Describe60 Trajectory Joint55
open Sweep.Scalar.Field.Uni
open scoped Classical
variable {G J : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G]

def first (js : List J) (a : J → R) :=
  js.foldr (fun j s => (polarity (a j)).or s) none

def Represents (g x : G) (a : R) :=
  polarity a = polarity x ∧ Bounded (magnitude x) g ∧ (x ≠ 0 → Bounded g (magnitude x))

theorem mixed (js : List J) (g x : J → G) (a : J → R)
    (sep : js.Pairwise fun i j => Tiny (g j) (g i))
    (ok : ∀ j ∈ js, Represents (g j) (x j) (a j)) :
    first js a = polarity (aggregate js x) := by
  induction js with
  | nil => simp [first,aggregate,polarity]
  | cons i js ih =>
    obtain ⟨less,tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨eq,_,low⟩ := ok i List.mem_cons_self
    have next := fun j hj => ok j (List.mem_cons_of_mem i hj)
    change (polarity (a i)).or (first js a) = polarity (x i + aggregate js x)
    rw [eq]
    by_cases z : x i = 0
    · rw [z,AddCommMonoid.zero_add,ih tail next]
      simp [polarity]
    have tiny : Tiny (magnitude (aggregate js x)) (magnitude (x i)) :=
      tiny_all (by unfold magnitude; split <;> grind) fun j hj =>
        ((less j hj).left (next j hj).2.1).right (low z)
    rw [leading_sign tiny]
    simp [polarity,z]

def Independent (Z : List R) :=
  ∀ f : Nat → R, (∀ i h, f i = Z[i]'h) → ∀ u,
    R.Enum.combine f u Z.length = 0 → ∀ i, i < Z.length → u i = 0

def Good (Y : List G) (g : G) (Z : List R) :=
  Z.length = Y.length ∧ Independent Z ∧
    ∀ p, Represents g (dot p Y) (dot p Z)

variable {X Y : List G} {g h x y : G} {a : R}

theorem good (div : Divisible G) (hg : 0 < g) {rs : List Row} (s : Step X g rs) :
    ∃ Z, Good (Basis66.values X rs) g Z := by
  obtain ⟨Z,len,_,sign,ind⟩ := LeadForms66.step div hg s
  exact ⟨Z,by simpa [Basis66.values] using len,ind,fun p => ⟨sign p,s.bounds hg p⟩⟩

theorem move (e : cone X = cone Y) (size : Match X Y g h) (val : Match X Y x y)
    (orig : Represents g x a) : Represents h y a := by
  obtain ⟨eq,⟨n,up⟩,lo⟩ := orig
  have same := (val.mag e).alike size e
  have lt := val.lt Group54.zero e
  have gt := Group54.zero.lt val e
  refine ⟨eq.trans ?_,⟨n,(same n).1.mp up⟩,fun nz => ?_⟩
  · unfold polarity
    split <;> split <;> grind
  obtain ⟨m,hm⟩ := lo (by grind)
  exact ⟨m,(same m).2.mp hm⟩

variable {C : List G} {w : Index → List G} {l r i j : Index}
    (hom : Group54.Homogeneous C w)
include hom in
theorem pair (lr : l < r) (ij : i < j) (u : Row) (rs : List Row) (Z : List R)
    (good : Good (Basis66.values (increments w l r) rs) (inc w u l r) Z)
    (p : Row) :
    Represents (inc w u i j) (dot p (Basis66.values (increments w i j) rs)) (dot p Z) := by
  obtain ⟨A,B,e,h,k⟩ := hom.two lr ij
  apply move e (Group54.delta h k u e) _ (good.2.2 p)
  unfold Basis66.values increments
  rw [combination,combination,diff_dot _ (hom.width l r),diff_dot _ (hom.width i j)]
  exact (row k _).add (row h _).neg

variable {A B : Type} {p : B → Row} {q : A → Row}
    (H : Anchors (fun b => inc w (p b))) (P : B → List Row) (Q : A → List Row)

def interval (b : B) (i : Index) :=
  if Distance.Rising (inc w (p b)) then increments w H.l i else increments w i H.r

def generators (C : List G) : A ⊕ B → Index → List G
  | .inl a, _ => Basis66.values (C ++ (w H.l ++ w H.r)) (Q a)
  | .inr b, i => Basis66.values (interval H b i) (P b)

local notation "K" => C ++ (w H.l ++ w H.r)
local notation "g₀" => common C w H.l H.r q
local notation "Y₀" => generators H P Q C

include hom in
theorem directions (div : Divisible G)
    (ps : ∀ b, Step (increments w H.l H.r) (inc w (p b) H.l H.r) (P b))
    (qs : ∀ a, Step K (g₀ a) (Q a)) (pos : ∀ a, 0 < g₀ a) :
    ∃ Z : A ⊕ B → List R, (∀ u, Independent (Z u)) ∧
      ∀ u i, H.Inside i → Good (Y₀ u i) (Symbols.size H g₀ u i) (Z u) := by
  obtain ⟨F,fixed⟩ := Classical.axiomOfChoice fun a => good div (pos a) (qs a)
  obtain ⟨D,incGood⟩ := Classical.axiomOfChoice fun b =>
    good div ((H.dist b).pos _ _ H.room) (ps b)
  refine ⟨Sum.elim F D,?_,?_⟩
  · rintro (a | b)
    · exact (fixed a).2.1
    exact (incGood b).2.1
  rintro (a | b) i hi
  · exact fixed a
  change Good (Basis66.values (interval H b i) (P b)) (H.rep b i) (D b)
  refine ⟨by simpa [Basis66.values] using (incGood b).1,(incGood b).2.1,?_⟩
  intro t
  unfold interval
  split
  · next rise =>
    rw [H.left rise]
    exact pair hom H.room hi.1 _ _ _ (incGood b) t
  · next fall =>
    rw [H.right fall]
    exact pair hom H.room hi.2 _ _ _ (incGood b) t

end EH26.Frame.MixedForms66
