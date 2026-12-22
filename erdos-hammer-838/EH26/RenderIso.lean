module

public import EH26.RenderNegative

/-! Transport along a surjective ordered-ring embedding, without
assuming quantifier elimination in either model. The two presentations
of Cauchy reals use different definitions of equivalence. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar RealPlane
open Field.Uni (Seq R)

noncomputable section

def target : Ops R := ⟨Int.cast,(· + ·),(· * ·),(· < ·)⟩
def seq (x : Name) : Seq := ⟨x.val,x.property⟩

theorem equivalent_iff (x y : Name) : Equivalent x.val y.val ↔
    Field.Uni.Seq.Same (seq x) (seq y) := by
  constructor
  · intro h
    constructor
    · rintro ⟨d,p,m⟩
      obtain ⟨n,v,t⟩ := (m.and (h d p)).some
      simp only [seq] at v
      grind
    · rintro ⟨d,p,m⟩
      obtain ⟨n,v,t⟩ := (m.and (h d p)).some
      simp only [seq] at v
      grind
  · intro h e p
    have a := Field.Uni.Seq.small h.1 p
    have b := Field.Uni.Seq.small h.2 p
    simp only [seq] at a b
    exact (a.and b).mono fun n h => by grind

def toR : Real → R :=
  Quotient.lift (fun x => Field.Uni.R.ofSeq (seq x)) (fun x y h =>
    Quotient.sound (s:=Field.Uni.Seq.equiv) ((equivalent_iff x y).mp h))

theorem toR_onto (x : R) : ∃ y, toR y = x := by
  obtain ⟨a,rfl⟩ := Field.Uni.R.rep x
  exact ⟨number ⟨a.val,a.ok⟩,rfl⟩

def embedding : Field.Embedding reals target where
  map := toR
  int _ := rfl
  add a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    rfl
  mul a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    rfl
  lt a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    rfl
  eq a b := by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        change Field.Uni.R.ofSeq (seq x) = Field.Uni.R.ofSeq (seq y) ↔ number x = number y
        rw [number_eq,equivalent_iff]
        exact ⟨Quotient.exact,fun h => Quotient.sound (s:=Field.Uni.Seq.equiv) h⟩

variable {F K : Type} {o : Ops F} {u : Ops K} (i : Field.Embedding o u)

theorem env_extend (ρ : Env F) {k d : Nat} (M : Matrix F k d) :
    EH26.Sweep.Scalar.extend u (k:=k) (d:=d) (fun r s => i.map (M r s)) (i.env ρ) =
      i.env (EH26.Sweep.Scalar.extend o M ρ) := by
  funext l r s
  cases l with
  | zero =>
    simp only [Field.Embedding.env,EH26.Sweep.Scalar.extend]
    split
    · split <;> simp only [i.int]
    · exact (i.int 0).symm
  | succ => rfl

theorem iso_iff (onto : ∀ y, ∃ x, i.map x = y) (p : Sentence) (ρ : Env F) :
    p.holds u (i.env ρ) ↔ p.holds o ρ := by
  induction p generalizing ρ with
  | truth => rfl
  | equal => rw [Sentence.holds,Sentence.holds,i.term,i.term,i.eq]
  | less => rw [Sentence.holds,Sentence.holds,i.term,i.term,i.lt]
  | both _ _ ih jh => rw [Sentence.holds,Sentence.holds,ih,jh]
  | neg _ ih => rw [Sentence.holds,Sentence.holds,ih]
  | ex k d p ih =>
    rw [Sentence.holds,Sentence.holds]
    constructor
    · rintro ⟨M,h⟩
      let N : Matrix F k d := fun r s => (onto (M r s)).choose
      have e : M = fun r s => i.map (N r s) := by
        funext r s; exact (onto _).choose_spec.symm
      rw [e,env_extend,ih] at h
      exact ⟨N,h⟩
    · rintro ⟨N,h⟩
      exact ⟨fun r s => i.map (N r s),by rw [env_extend,ih]; exact h⟩

theorem target_iff (p : Sentence) :
    p.holds target (empty target) ↔ p.holds reals (empty reals) :=
  iso_iff embedding toR_onto p (empty reals)

end

end EH26.Geo.Words.Game.Render
