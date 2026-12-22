module

public import EH26.TranslateRender

/-! Both directions between raw Cauchy data and local tests on R. The
quotient projection is used on coordinates only, never on histories. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

open RealPlane
open Render (Name)

def project (x : Name) : R := Render.toR (Render.number x)
def chooseName (x : R) : Name :=
  let a := (Field.Uni.R.rep x).choose
  ⟨a.val,a.ok⟩

@[simp] theorem project_choose (x : R) : project (chooseName x) = x :=
  (Field.Uni.R.rep x).choose_spec.symm

theorem proj_lt (x y : Name) :
    project x < project y ↔ Pos (fun n => y.val n - x.val n) := Iff.rfl

def coords (v : Point2 Name) : Render.XY Name := (v 0,v 1)
def saved (s : Saved u Name) : Saved u R := fun a i j => project (s a i j)
def point (p : Point2 Name) : Point2 R := project ∘ p
def bands (v : Bands u Name) : Bands u R := fun d => point (v d)

def triangle (z : Vec Name 6) : Triangle :=
  Render.tri ((z 0,z 1),(z 2,z 3),(z 4,z 5))

def readMoves (s : Saved u Name) (d : Slot u) : Moves :=
  fun t x => triangle (s (d,ix _ (width_pos u) t) (ix _ (Nat.succ_pos _) x))

theorem accepts_iff (d : Slot u) (l : Schedule) (y : Nat) (s : Saved u Name)
    (p : Point2 Name) (v : Bands u Name) (I : Interval)
    (e : coords (v d) = Render.endpoints I) (hy : y ≤ (kind d).last) :
    accepts d l y (saved s) (point p) (bands v) ↔
      LegalPlay (kind d) (l.q 0) y (readMoves s d) (Render.pt (coords p)) I := by
  let ρ := access d s p v
  have eq : access d (saved s) (point p) (bands v) =
      Render.embedding.env (Render.numbers ρ) := by
    funext t i j
    cases t with
    | zero => rfl
    | succ t => cases t <;> rfl
  unfold accepts body
  rw [eq]
  refine (Render.iso_iff Render.embedding Render.toR_onto _ _).trans
    ((Render.transfer _ ρ).trans ?_)
  exact Render.local_iff ρ l.stop (kind d) (l.q 0) y offerVars
    (.var 0 0 0,.var 0 0 1) (.var 1 0 0,.var 1 0 1)
    I e hy (fun _ h => Schedule.timed h)

def pairNames (z : Render.XY Name) : Point2 Name :=
  fun i => if i.val = 0 then z.1 else z.2

def paintMoves (M : Slot u → Moves) : Saved u Name :=
  fun a i => Render.paint (M a.1 a.2 i)

theorem encode (d : Slot u) {l : Schedule} (h : good d l) {y : Nat}
    (hy : y ≤ (kind d).last) (M : Slot u → Moves) (p : Pt) (I : Slot u → Interval)
    (ok : LegalPlay (kind d) (l.q 0) y (M d) p (I d)) :
    accepts d l y (saved (paintMoves M)) (point (pairNames (Render.name p)))
      (bands fun i => pairNames (Render.endpoints (I i))) := by
  apply (accepts_iff _ _ _ _ _ _ (I d) rfl hy).mpr
  apply Render.transport ok hy (fun _ _ _ => rfl)
  intro t x hx px
  have ht := Nat.lt_of_lt_of_le (Schedule.timed px) h.2.1
  have hb := Nat.lt_succ_of_le (bound_of h hx t)
  simp only [readMoves,paintMoves,ix,dif_pos ht,dif_pos hb]
  rfl

def decodeMove (s : Saved u R) (d : Slot u) : Moves :=
  readMoves (fun a i j => chooseName (s a i j)) d

def decodePoint (p : Point2 R) : Pt := Render.pt (coords (chooseName ∘ p))

def decodeI (z : Point2 R) : Interval := by
  classical
  exact if h : z 0 < z 1 then
    Render.interval (coords (chooseName ∘ z)) ((proj_lt (chooseName (z 0)) (chooseName (z 1))).mp (by
      rw [project_choose,project_choose]; exact h)) else Render.fallback

theorem end_eq (z : Point2 R) (h : z 0 < z 1) :
    coords (chooseName ∘ z) = Render.endpoints (decodeI z) := by
  simp only [decodeI,dif_pos h]
  rfl

theorem separated {v w : Point2 R} (hv : v 0 < v 1) (hw : w 0 < w 1) (h : v 1 < w 0) :
    Pos (fun n => ((decodeI w).atN n).lo - ((decodeI v).atN n).hi) := by
  change project (Render.endpoints (decodeI v)).2 < project (Render.endpoints (decodeI w)).1
  rw [← end_eq _ hv,← end_eq _ hw]
  simpa only [coords,Function.comp_apply,project_choose]

theorem decode (d : Slot u) (l : Schedule) (y : Nat) (s : Saved u R)
    (p : Point2 R) (v : Bands u R) (h : v d 0 < v d 1) (hy : y ≤ (kind d).last)
    (ok : accepts d l y s p v) :
    LegalPlay (kind d) (l.q 0) y (decodeMove s d) (decodePoint p) (decodeI (v d)) := by
  apply (accepts_iff d l y (fun a i j => chooseName (s a i j)) (chooseName ∘ p)
    (fun i => chooseName ∘ v i) _ (end_eq _ h) hy).mp
  have es : saved (u:=u) (fun a i j => chooseName (s a i j)) = s := by
    funext a i j; exact project_choose _
  have eb : bands (u:=u) (fun i => chooseName ∘ v i) = v := by
    funext i j; exact project_choose _
  rw [es,eb,show point (chooseName ∘ p) = p from funext fun _ => project_choose _]
  exact ok

end EH26.Geo.Words.Game.Translate
