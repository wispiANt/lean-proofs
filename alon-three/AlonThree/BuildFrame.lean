module

public import AlonThree.Inner
public import AlonThree.Setup
public import AlonThree.Reindex
public import AlonThree.Presentation
public import AlonThree.Shuffle

@[expose] public section
namespace AlonThree.Plan
open Finset Descent Rise
open scoped Classical
noncomputable section

variable {c p p' q' : ℝ} {v b C τ y' n' z' : ℕ} {a : Stage c v}
    (r : Stage.Step b C a) (child : Result r.next p' q' y' n' z') (j : Inner r p)
    (u : Setup b v τ child.X child.col (Fintype.card child.P) r.next.loss)
    (spl : child.X → Setup.I b v) (addr : r.next.V ↪ Setup.I b v)
    (π : Setup.S v τ → u.C → Shuffle (Fintype.card child.P) child.col)

local notation "D" => Fintype.card child.P
local notation "Z" => u.K × child.X
local notation "S" => send u.roster
local notation "Y" => Outside (Z) (S) (D) r.next.V
local notation "U" => Slot (S) (D)
local notation "A" => shuffleLayout u.geo child.col π
set_option maxHeartbeats 800000

def canonicalTester :
    letI : DecidableEq u.C := fun x y => Classical.propDecidable (x = y)
    Tester u.C (ShortClauses.Record (u.P.directory.data u.roster u.g u.m))
      ShortClauses.Record.active (D) r.next.loss (Fintype.card child.X) := by
  let f := fun inst : DecidableEq u.C =>
    letI := inst
    Tester u.C (ShortClauses.Record (u.P.directory.data u.roster u.g u.m))
      ShortClauses.Record.active (D) r.next.loss (Fintype.card child.X)
  exact cast (congrArg f (Subsingleton.elim u.dc (fun x y => Classical.propDecidable (x = y)))) u.tester

local notation "F" => partialFrame r.next.A (A) child.numbered (And.left (And.right child.number_spec)) (And.left (And.right (And.right child.number_spec))) u.P spl addr
  u.roster u.m u.g (canonicalTester r child u)

def assembled : Frame (Frame.Site (Y) (U) j.Y) ((U) × j.Q) a.V :=
  (F).openSlots j.F j.e

def assembledColor : Frame.Site (Y) (U) j.Y → Fin 3 :=
  Frame.openColor (Sum.elim (fun z => child.col z.2)
    (fun w => r.next.A.color w.val.2.2)) j.col

theorem assembled_balanced : Balanced (assembledColor r child j u) :=
  balanced_sum (balanced_sum (balanced_prod child.balanced)
    (outer_balanced r.next.A (S) (D)))  (by
      intro i l
      simp only [card_filter, Fintype.sum_sigma]
      simp only [← card_filter, j.balanced i l])

theorem assembled_proper :
    (∀ ⦃x y⦄, (assembled r child j u spl addr π).exterior.Adj x y →
      assembledColor r child j u x ≠ assembledColor r child j u y) ∧
    (∀ x i w, (assembled r child j u spl addr π).contact x i w →
      assembledColor r child j u x ≠ a.A.color w) := by
  let bd := sharedBoard r.next.A (S) (A) child.numbered child.number_spec.2.1 child.number_spec.2.2.1
    (physicalMask (A) u.P spl addr u.roster u.m)
  apply Frame.open_proper (F) j.F j.e (Sum.elim (fun z => child.col z.2)
    (fun w => r.next.A.color w.val.2.2)) j.col a.A.color r.next.A.color
    _ _ j.proper j.contact j.outer j.slot
  · rintro (x|x) (y|y) h <;> exact bd.proper_graph r.next.A (canonicalTester r child u) h
  · rintro (x|x) i w h <;> exact bd.proper_graph r.next.A (canonicalTester r child u) h

private theorem cap_congr {X P V : Type} {f : Frame X P V} {i l : Fintype P} {s k : ℕ}
    (h : @Frame.Cap X P V f i s k) : @Frame.Cap X P V f l s k := by
  rwa [Subsingleton.elim l i]


theorem assembled_cap (pay : 2^(3*Setup.r b v) * Fintype.card child.X ≤ D) :
    (assembled r child j u spl addr π).Cap a.s ((2^τ-Setup.H b v τ)*child.k) := by
  obtain ⟨J,hJ,_⟩ := r.next.A.select ∅ r.next.A.good_empty ∅ (by simp) 0
  have hk := child.cap ∅ (fun _ => J) (by simp) (fun _ => hJ.card_eq.le) (by simp)
  simp only [card_empty,zero_add,sum_const,card_univ,smul_eq_mul,hJ.card_eq] at hk
  have h := opened_cap r.next.A (A) child.numbered child.number_spec.2.1 child.number_spec.2.2.1 u.P spl addr u.roster
    u.m u.g (canonicalTester r child u) j.F j.e pay (by positivity) child.number_spec.1 hk j.cap
  rw [u.units,u.quota] at h
  exact cap_congr h

theorem assembled_obstruction
    (E : Finset (Frame.Site (Y) (U) j.Y)) (lost : Finset ((U) × j.Q))
    (Zbad : Finset (Z)) (Pbad : Finset (u.C × Fin (D)))
    (hz : ∀ z, Sum.inl (Sum.inl z) ∈ E → z ∈ Zbad)
    (good : ∀ c (h : c ∈ (S)) i, (c,i) ∉ Pbad → ¬ r.next.A.bad
      (univ.filter fun v => Sum.inl (Sum.inr (⟨(c,i,v),h⟩ : Outer (S) (D) r.next.V)) ∈ E))
    (reserve : ∀ p : (U), p.val ∉ Pbad → j.F.Reserved j.e a.s a.L r.next.s (2*r.next.L) E lost p)
    (fail : ¬ (assembled r child j u spl addr π).Success a.s a.L
      ((2^τ-Setup.H b v τ)*child.k) E lost) :
    ∀ σ, 2*2^(τ-1000*v^2) ≤
      (failing (A) child.numbered spl (Setup.cost τ) r.next.s r.next.L child.k Zbad Pbad σ).card := by
  apply obstruction r.next.A (A) child.numbered child.number_spec.2.1 child.number_spec.2.2.1
    u.P spl addr u.roster u.m u.g (canonicalTester r child u) j.F j.e E lost Zbad Pbad hz
    good reserve u.groups u.jobs u.small u.exceptional
  rw [u.units,u.quota]
  exact fail

end
end AlonThree.Plan
