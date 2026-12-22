module

public import EH26.Fixed67

@[expose] public section
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Fixed67
open Std Trajectory Linear Cert50 Cell48 Place49 Syntax60
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Fill62 (Code evalCode columns block address chart)
open Lead52
variable {A B : Type} (C : Cert A B) (U : Ultra Trials)
local notation "K" => Scalar U
local notation "G" => Gamma U
local notation "V" => valuation U
variable (t : Fin C.m → Scalar U) (v : Tape (Scalar U)) (z : Vec (Scalar U) C.l.width)

def coords (b : B) (j : Fin (C.layout.dim b)) :=
  (coord C b j).eval (ops K) (env C U t v z)

theorem site_ok (b : B) (q ys : List G)
    (len : q.length = C.recipe.oldCommon + C.size)
    (width : ys.length = block C)
    (h : (siteTest C b).holds V (env C U t v z) (Valued.coordinate (q ++ ys))) :
    let u := coords C U t v z b
    (∀ j, 0 < u j) ∧
    (∀ j : Fin (C.layout.dim b), ys[C.recipe.oldLocal + j.val]? = some ((V).val (u j))) ∧
    ∀ i, total (List.finRange (C.layout.dim b))
      (fun j => u j * entry C U t ⟨b,i,j⟩) =
        (C.layout.terms i).eval (ops K) (Place49.row C.s (tape C U v z)) := by
  intro u
  have good := (every_ok U _ _ _ _).mp h.2
  have pos : ∀ j, 0 < u j := by
    intro j
    have s := (good j).1
    simp only [Valued.Formula.holds,Sentence.holds,Term.eval,Subst.zero] at s
    exact s
  refine ⟨pos,?_,?_⟩
  · intro j
    have lt : C.recipe.oldLocal+j.val < ys.length := by
      have le := Fill62.bound C b
      rw [width,Fill62.block]; omega
    have e := pin_ok U _ _ _ _ (good j).2
    change Valued.coordinate (q ++ ys) (C.offset+j.val) = Valued.value V (u j) at e
    rw [Cert.offset,← len,Nat.add_assoc,Valued.coordinate,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem lt,Valued.value,if_neg
        (Lean.Grind.Preorder.ne_of_gt (pos j))] at e
    rw [List.getElem?_eq_getElem lt]; exact congrArg some e
  intro i
  have eq := (Seed48.every_ok _ _).mp h.1 i
  simp only [Sentence.holds,Seed48.dot_ok,mat_ok,col,Subst.eval (raw_ok C U t v z)] at eq
  simpa only [u,coords,entry,Lean.Grind.CommSemiring.mul_comm] using eq

variable (cs : List B) (q : List (Gamma U))
  (len : q.length = C.recipe.oldCommon + C.size)
  (h : (common C).holds (valuation U) (binders (Trajectory.read []) (List.ofFn t)) (Valued.coordinate q))
local notation "dim" => fun i => C.layout.dim (cs.get i)

include h len in
theorem decode (table : Fill62.Table C)
    (r : Slate B G) (packed : r.common = q)
    (colors : cs = r.report.colors) (ok : C.check r.report)
    (u : Columns K dim) (pos : ∀ i j, 0 < u i j)
    (pins : ∀ i j, (r.sites.flatMap Prod.snd)[address C cs i j]? =
        some ((V).val (u i j)))
    (out : Fin cs.length → Tape K) (typed : ∀ i, Typed (.play C.s C.l) (out i))
    (recon : assemble (columns C cs (entry C U t)) u =
      fun i j => (C.layout.terms j).eval (ops K) (Place49.row C.s (out i))) :
    C.recipe.fill (Linear.divisible U) r.common r.sites =
      (C.names cs).map (fun p =>
        let x := p.eval (ops K) (Trajectory.read (List.ofFn out))
        (sign x,Valued.value V x)) := by
  obtain ⟨rows,names,recipe,races⟩ := table cs
  change cs = r.sites.map Prod.fst at colors
  simp only [Recipe.fill,← colors,← recipe,← names,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro line mem
  have slot (j) :
      let p := line.code j
      sign (evalCode C (entry C U t) p) = C.target p ∧
      Valued.coordinate q (C.recipe.oldCommon + (C.terms.length + line.idx j)) =
        Valued.value V (evalCode C (entry C U t) p) := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp (line.cover j)
    simpa only [List.get_eq_getElem,eq] using common_ok C U t q ⟨_,lt⟩ h
  have link : Coeff55.ReadsAt (chart C cs line.code line.start line.idx)
      (C.recipe.oldCommon + C.size) V (Forward56.identityHom G)
      (evalCode C (entry C U t) ∘ line.code) u r := by
    refine ⟨packed ▸ len,fun j => (slot j).1.symm,?_,pins⟩
    intro j nz
    have ne : evalCode C (entry C U t) (line.code j) ≠ 0 :=
      fun e => nz ((slot j).1.symm.trans ((Coeff55.sign_zero _).mpr e))
    have lt := (List.getElem?_eq_some_iff.mp (line.cover j)).choose
    let k := C.recipe.oldCommon + (C.terms.length + line.idx j)
    have m : k < q.length := by rw [len,Cert.size]; unfold k; omega
    have e := (slot j).2
    change Valued.coordinate q k = _ at e
    rw [Valued.coordinate,List.getElem?_eq_getElem m,Valued.value,if_neg ne] at e
    rw [packed]
    exact (List.getElem?_eq_getElem m).trans (congrArg some e)
  have pass := ok cs colors line.races (races ▸ List.mem_map_of_mem mem)
  have eq := Coeff55.sound (List.finRange cs.length) link pos line.choice pass (Linear.divisible U)
  obtain ⟨T,lin,coeff,actual⟩ := line.valid K
  have evaluate := actual out typed
  rw [← recon,lin.expansion _ _ _ rows_distinct (fun i => by simp [List.finRange]) line.start,
    ← coeff (entry C U t)] at evaluate
  rw [← evaluate]
  exact eq
end EH26.Frame.Fixed67
