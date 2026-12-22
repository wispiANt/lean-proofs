module

public import EH26.Dominance53

/-! Compile one proposed expansion to a recipe entry and strict
comparisons. Both computations use the very same winning row. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Coeff55
open Std Lean.Grind Linear Cert50 Dominance53 Lead52
open EH26.Sweep.Scalar.Field (Sign)
open EH26.Sweep.Scalar.Field.Uni (sign)
open scoped Classical

variable {R B F G H : Type} {dim : R → Nat}

/-- Absolute indices into the common vector and the concatenated local vectors,
respectively. Slots of zero coefficients are ignored. -/
structure Data (dim : R → Nat) where
  keys : List (Key dim)
  unique : keys.Nodup
  full : ∀ j, j ∈ keys
  label : Key dim → Sign
  slot : Key dim → Nat
  coord : (r : R) → Fin (dim r) → Nat

inductive Choice (a : Data dim) where
  | vanish (all : ∀ j, a.label j = .zero)
  | lead (k : Key dim) (nz : a.label k ≠ .zero)

variable (a : Data dim) (rs : List R) (n : Nat)

def row (k : Key dim) : Row :=
  rs.foldr (fun r p => Linear.sum (single (n + a.coord r (k r))) p) (single (a.slot k))

def race (k : Key dim) : Race :=
  ⟨row a rs n k,
    (a.keys.filter (fun j => decide (j ≠ k ∧ a.label j ≠ .zero))).map (row a rs n)⟩

def entry : Choice a → RowTest
  | .vanish _ => (.zero,0,[])
  | .lead k _ => (a.label k,0,(race a rs n k).top)

def races : Choice a → List Race
  | .vanish _ => []
  | .lead k _ => [race a rs n k]

def accept (z : Choice a) (s : Report B) := ∀ r ∈ races a rs n z, r.check s

variable [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  [IntModule H] [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H] [OrderedAdd H]
  (v : Valuation F G) (e : Hom G H) (c : Key dim → F) (U : Columns F dim)
  (s : Slate B H)

structure ReadsAt : Prop where
  width : s.common.length = n
  labels : ∀ j, a.label j = sign (c j)
  common : ∀ j, a.label j ≠ .zero → s.common[a.slot j]? = some (e.apply (v.val (c j)))
  localValues : ∀ r i, (s.sites.flatMap Prod.snd)[a.coord r i]? = some (e.apply (v.val (U r i)))

theorem sign_zero (x : F) : sign x = .zero ↔ x = 0 := by unfold sign; grind

variable {a n v e c U s}

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] [LE H] [LawfulOrderLT H] [IsLinearOrder H] [OrderedAdd H] in
theorem ReadsAt.live (h : ReadsAt a n v e c U s) (j) : a.label j ≠ .zero ↔ c j ≠ 0 := by
  rw [h.labels]; exact not_congr (sign_zero _)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] [LE H] [LawfulOrderLT H] [IsLinearOrder H] [OrderedAdd H] in
theorem ReadsAt.read (h : ReadsAt a n v e c U s) (j) (nz : a.label j ≠ .zero) :
    dot (row a rs n j) (s.common ++ s.sites.flatMap Prod.snd) =
      e.apply (cost (valuationCols v U) j (v.val (c j)) rs) := by
  induction rs with
  | nil =>
    apply at_entry
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp (h.common j nz)).choose).trans
      (h.common j nz)
  | cons r rs ih =>
    have slot : (s.common ++ s.sites.flatMap Prod.snd)[n + a.coord r (j r)]? =
        some (e.apply (v.val (U r (j r)))) := by
      rw [List.getElem?_append_right (by rw [h.width]; omega),h.width,Nat.add_sub_cancel_left]
      exact h.localValues _ _
    simp only [row,List.foldr_cons,cost] at ih ⊢
    rw [dot_sum,at_entry _ _ _ slot,ih,e.add]
    rfl

def Strict (v : Valuation F G) (U : Columns F dim) (rs : List R) (c : Key dim → F)
    (k : Key dim) :=
  ∀ j, j ≠ k → c j ≠ 0 →
    cost (valuationCols v U) j (v.val (c j)) rs < cost (valuationCols v U) k (v.val (c k)) rs

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem race_iff (h : ReadsAt a n v e c U s) (k) (nz : a.label k ≠ .zero) :
    accept a rs n (.lead k nz) s.report ↔ Strict v U rs c k := by
  simp only [accept,races,List.mem_singleton,forall_eq,check_iff]
  constructor
  · intro ok j ne live
    have hj := (h.live j).mpr live
    have b := ok (row a rs n j) (List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨a.full j,decide_eq_true ⟨ne,hj⟩⟩,rfl⟩)
    change _ < dot (row a rs n k) _ at b
    rw [h.read rs j hj,h.read rs k nz,← e.lt] at b
    exact b
  intro strict p mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ne,live⟩ := _root_.of_decide_eq_true (List.mem_filter.mp hj).2
  change _ < dot (row a rs n k) _
  rw [h.read rs j live,h.read rs k nz,← e.lt]
  exact strict j ne ((h.live j).mp live)

theorem sound (h : ReadsAt a n v e c U s) (pos : ∀ r i, 0 < U r i)
    (z : Choice a) (ok : accept a rs n z s.report) (d : Divisible H) :
    let x := evaluation U rs a.keys c
    let t := entry a rs n z
    (t.1,root d (s.common ++ s.sites.flatMap Prod.snd) t.2) =
      (sign x,e.apply (Valued.value v x)) := by
  intro x t
  have readRoot (r : Row) :
      root d (s.common ++ s.sites.flatMap Prod.snd) (0,r) =
        dot r (s.common ++ s.sites.flatMap Prod.snd) := by
    simpa only [Nat.zero_add,NatModule.one_nsmul] using
      root_eq d (s.common ++ s.sites.flatMap Prod.snd) (0,r)
  unfold t
  cases z with
  | vanish all =>
    have zero : x = 0 := total_zero _ _ fun j _ =>
      (term v U pos j (c j) rs).1.mpr ((sign_zero _).mp ((h.labels j).symm.trans (all j)))
    simp [zero,entry,readRoot,Valued.value,e.zero,sign,Preorder.lt_irrefl,dot]
  | lead k nz =>
    have alive := (h.live k).mp nz
    obtain ⟨ne,positive,value⟩ := Frame.observation v U pos rs a.keys a.unique c k
      (a.full k) alive (fun j _ => (race_iff rs h k nz).mp ok j)
    change x ≠ 0 at ne
    change (0 < x ↔ 0 < c k) at positive
    change v.val x = _ at value
    have sg : sign x = sign (c k) := by unfold sign; grind
    simp only [entry,race,readRoot,h.read rs k nz,h.labels,Valued.value,if_neg ne,sg,value]

end EH26.Frame.Coeff55
