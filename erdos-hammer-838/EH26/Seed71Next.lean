module

public import EH26.Seed71Rows

/-! A checked finite table equates all seed values with the actual
preceding recipe. Its entries are given by the preceding menu. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed71
open Std Lean.Grind Cert50 Trajectory Describe60 Chain65 Pass62 Report68 Truth67 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
set_option maxHeartbeats 800000
variable {A B : Type} [DecidableEq A] [DecidableEq B] {a k d n : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a)) (valid : Truth70.Valid o)
  (C : Syntax60.Cert A B) (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Truth67.Menu B a) (v : Truth67.Menu A a) (r : Recipe A)
local notation "M" => Formal Nat R
variable (div : Divisible M) (old : Nat → A)

open Seed69 (test checkRows allRows cols)

def common (n : Nat) := v.common.map (Truth70.eval o l x h n [])

def point (i : Fin n) :=
  (old i.val,(Truth67.slots v (some (old i.val))).map (Truth70.eval o l x h n [i.val]))

include valid in
theorem matchTuple (is : List (Fin n)) (ord : is.Pairwise (· < ·))
    (ok : test C l u v r is.length (is.map (old ∘ Fin.val)) = true) :
    tuple o C l x h u n (is.map (old ∘ Fin.val)) (is.map Fin.val) =
      r.fill div (common o l x h v n) (is.map (point o l x h v old)) := by
  have lt (i j : Fin is.length) (ij : i < j) : is.get i < is.get j :=
    List.pairwise_iff_getElem.mp ord i.val j.val i.isLt j.isLt ij
  have e : (List.finRange is.length).map is.get = is := by
    apply List.ext_getElem <;> simp
  have ix : (List.finRange is.length).map (fun i => (is.get i).val) = is.map Fin.val := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Fin.val) e
  let S := symbols (basis x l h) (Order70.rankAt o is.get) (Order70.keys o is.length) (Order70.ordered o Sweep.Flags.rational valid is.get lt)
  let cs := is.map (old ∘ Fin.val)
  have look (i : Fin is.length) : cs[i.val]? = some (old (is.get i).val) := by
    simp [cs,i.isLt]
  have vec : (cols l v is.length cs).map S.value =
      common o l x h v n ++ (is.map (point o l x h v old)).flatMap Prod.snd := by
    have localEq : (is.map (point o l x h v old)).flatMap Prod.snd =
        (((List.finRange is.length).map is.get).map (point o l x h v old)).flatMap Prod.snd := by
      rw [e]
    rw [localEq]
    simp only [cols,look,List.map_append,List.map_flatMap,List.flatMap_map,List.map_map,
      Function.comp_def,S,Truth70.restrict o l x h valid is.get lt,List.map_nil,List.map_cons,common,point]
  have hit := liftRows o valid l x h div is.get lt (cols l v is.length cs)
    (Marks68.observations u C.tests (cs.map C.l.extend)) (r.table cs) ok
  rw [ix,vec] at hit
  have fst : (is.map (point o l x h v old)).map Prod.fst = cs := by rw [List.map_map]; rfl
  rw [Recipe.fill,fst]
  exact hit

include valid in
theorem nextValues (support : List Nat)
    (bound : ∀ cs, cs.length ∉ support → r.table cs = [])
    (ok : checkRows C l u v r support = true)
    (b : List A → Entries M)
    (base : (b (word n old)).common = common o l x h v n)
    (siteEq : ∀ i : Fin n, (b (word n old)).site (site i.val) = (point o l x h v old i).2) :
    Cert50.nonzero (Order71.marks o l x h u C.tests C.l.back n (seed C n old)) =
      Cert50.nonzero (Chain65.next div n r b (word n old)) := by
  have zip : (word n old).zip ((sites n).map (b (word n old)).site) =
      (List.finRange n).map (point o l x h v old) := by
    apply List.ext_getElem
    · simp [word,Pass62.sites]
    intro i hi hj
    have ii : i < n := by simpa using hj
    simpa [word,Pass62.sites,point] using siteEq ⟨i,ii⟩
  rw [decompose]
  change _ = Cert50.nonzero ((parts ((word n old).zip ((sites n).map (b (word n old)).site))).flatMap
    (r.fill div (b (word n old)).common))
  rw [zip,parts_map,List.flatMap_map,base]
  apply congrArg Cert50.nonzero
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro is mem
  have ord : is.Pairwise (· < ·) := by
    apply List.Pairwise.sublist (parts_mem.mp mem)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj lt => by simp [lt]
  apply matchTuple o valid C l x h u v r div old is ord
  simpa only [List.length_map] using allRows C l u v r support bound ok (is.map (old ∘ Fin.val))

end EH26.Frame.Seed71
