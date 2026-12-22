module

public import EH26.Move51Vector

/-! Replace the existential move by one finite field vector. The
argument is exact for every incoming tuple, including arbitrary outside
points, and does not invoke the pivot maps or any game hypothesis. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Option50 Cert50 Scheme50
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]
variable (D : Ready P) (f : Map P.N.F K)
  (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (S : Span50.Samples D)
  (ps : Polys P) (φ : Index → B → Map P.N.F K)


def body (i : Index) (hs : List Index) (y : List K) (w : Fin (count P) → K) :=
  let M := Scheme50.actual D f ivK S ps φ
  M.offered (Natural.value K) i (z P w) (out P w) ∧
    ∀ h ∈ hs, M.safe (Natural.value K) i y (out P w) h

theorem column_congr (i : Index) (b : B) (y : List K) {x x' : Nat → K}
    (eq : ∀ k < l.width, x k = x' k) :
    let M := Scheme50.actual D f ivK S ps φ
    M.column (Natural.value K) i b x y (M.optionCol i b) ↔
    M.column (Natural.value K) i b x' y (M.optionCol i b) := by
  simp only [Scheme50.actual,scheme,Scheme.column,Chart50.chart,raw_congr D f i eq]

theorem move_iff (i : Index) (hs : List Index) (y : List K) :
    (Scheme50.actual D f ivK S ps φ).Move (Natural.value K) i y hs ↔
      ∃ w, body D f ivK S ps φ i hs y w := by
  constructor
  · rintro ⟨x,ys,h,g⟩
    let M := Scheme50.actual D f ivK S ps φ
    have e (b : B) (a : M.allowed i b) : out P (pack P x ys) b = ys b :=
      pack_out P x ys b (h b a).1.1
    refine ⟨pack P x ys,?_,?_⟩
    · intro b a
      rw [e b a]
      obtain ⟨cell,q,col⟩ := h b a
      exact ⟨cell,q,(column_congr D f ivK S ps φ i b (ys b) (pack_z P x ys)).mpr col⟩
    intro j m b a
    rw [e b a]
    exact g j m b a
  exact fun ⟨w,h⟩ => ⟨z P w,out P w,h⟩

end EH26.Frame.Move51
