module

public import EH26.PruningGap

/-! Transfer a fixed-endpoint estimate to arbitrary exterior leaves.
All statements are for the new, register-enriched tree law itself. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Early
open Erdos838.Core Erdos838.Extraction Registers Registers.Process Laws Laws.Source EH25.Geo
open EH25.Opt (cap)
open scoped Classical
variable {X : Type} {k d i : Nat} {s : Laws.Source X k d} (w : s.Sample)
  (p : Pruning (Grid X)) (test : Grid X → X → Bool)

def right (y : Grid X) (x : Grid X) := decide (p.erase x = false ∧ test y x.1.1)

theorem fixed_right (e : End s i)
    (ok : ∀ x, p.erase x = false → Frequent s i x)
    {c : Rat} (nn : 0 ≤ c) {y : Grid X}
    (bound : ∀ x, Occurs s.L x → history s i x (fun z => flag (test y z)) ≤
      history s i x (fun _ => 1)*c)
    (x : Grid X) (hx : x ∈ (s.mixed w).ys) :
    charge (empirical (pool (pre s w i) (s.mixed w).ys x) (pool_pos _ hx)) (right p test y) ≤
      ((d^5:Nat):Rat)*c := by
  let q := pool (pre s w i) (s.mixed w).ys x
  let E := empirical q (pool_pos _ hx)
  by_cases ex : ∃ z ∈ q, p.erase z = false
  · obtain ⟨z,hz,hg⟩ := ex
    obtain ⟨m,g⟩ := List.mem_filter.mp hz
    have r := ((last_key s w e hx m).mp g)
    have a : s.hist i z.1.1 = s.hist i x.1.1 := congrArg Prod.fst r.2.1
    have l := ok z hg
    have v : Frequent s i x := by
      unfold Frequent history restricted at l ⊢
      rwa [r.1,r.2.1,a] at l
    have u : charge E (right p test y) ≤ E.mean (fun t => flag (test y t.1.1)) := by
      apply mono
      intro t _
      simp only [right,flag,decide_eq_true_eq]
      split <;> split <;> grind
    apply Rat.le_trans u
    have hx' : Occurs s.L x.1.1 := (w.support _ ((s.mixed w).valid x hx).1).1
    apply Rat.le_of_mul_le_mul_left _ (visible_pos i x.2 hx')
    rw [conditional e hx (fun z => flag (test y z)),← Rat.mul_assoc]
    apply Rat.le_trans _ (Rat.le_trans (bound _ hx') (Rat.mul_le_mul_of_nonneg_right v nn))
    apply mono
    intro z _
    have h : visible s i x.2 z = visible s i x.2 x.1.1 → s.hist i z = s.hist i x.1.1 :=
      fun k => congrArg Prod.fst k
    have n : 0 ≤ flag (test y z) := flag_nonneg _
    split <;> split <;> grind
  apply Rat.le_trans _ (Rat.mul_nonneg Rat.natCast_nonneg nn)
  rw [← E.constant 0]
  apply mono
  intro t ht
  have h : p.erase t ≠ false := fun he => ex ⟨t,path_mem [] _ _ ht,he⟩
  simp [right,h,flag,Rat.le_refl]

variable (ts : List (Test (Grid X)))
def bad_pair (T : Law (Grid X)) (x : Grid X) :=
  decide (∃ y ∈ Album.others ts T x, right p test y x = true)

def bad_tree (T : Law (Grid X)) :=
  decide (∃ x, Occurs T x ∧ bad_pair p test ts T x = true)

theorem exterior_bound {b : Rat} (nn : 0 ≤ b)
    (part : ∃ us, s.questions w (s.mixed w) true = ts++us)
    (bound : ∀ y ∈ (s.mixed w).ys, ∀ x, ∀ hx : x ∈ (s.mixed w).ys,
      charge (empirical (pool ts (s.mixed w).ys x) (pool_pos _ hx)) (right p test y) ≤ b) :
    weighted (s.tree w (s.mixed w) true) (fun T x => flag (bad_pair p test ts T x)) ≤
      (cap k:Rat)*b := by
  obtain ⟨us,e⟩ := part
  unfold Source.tree
  rw [e]
  apply expose
  constructor
  · intro x _ T _ M _ eq
    have r (y) : y ∈ Album.others ts T x ↔ y ∈ Album.others ts M x := by
      rw [Album.other,Album.other]
      exact ⟨fun ⟨a,b⟩ => ⟨(eq _ b).mp a,b⟩,fun ⟨a,b⟩ => ⟨(eq _ b).mpr a,b⟩⟩
    simp only [bad_pair,r]
  intro x hx T ht
  rw [← e] at ht
  have u : (T.atoms.map Prod.fst).length ≤ cap k := by
    rw [List.length_map]; exact s.few w _ _ _ ht
  have q := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr u) nn
  rw [← total_const] at q
  apply Rat.le_trans _ q
  apply union_mean _ _ (right p test)
  · intro z _ fail
    obtain ⟨y,hy,hit⟩ := of_decide_eq_true fail
    exact ⟨y,(List.mem_filter.mp hy).1,hit⟩
  intro y hy
  obtain ⟨⟨z,r⟩,hz,rfl⟩ := List.mem_map.mp hy
  exact bound z (support ht ⟨r,hz⟩) x hx

theorem existence_bound {ρ b : Rat} (pos : 0 < ρ)
    (kept : ∀ T, Occurs (Layout.trees w) T → ∀ x r, (x,r) ∈ T.atoms → p.erase x = false → ρ ≤ r)
    (u : weighted (s.tree w (s.mixed w) true) (fun T x => flag (bad_pair p test ts T x)) ≤ b) :
    charge (Layout.trees w) (bad_tree p test ts) ≤ b/ρ := by
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.mul_comm,charge,← Law.scale]
  apply Rat.le_trans _ u
  apply mono
  intro T ht
  let f (x : Grid X) := flag (bad_pair p test ts T x)
  by_cases e : bad_tree p test ts T = true
  · obtain ⟨x,⟨r,hx⟩,hit⟩ := of_decide_eq_true e
    obtain ⟨_,_,g⟩ := of_decide_eq_true hit
    have h := kept _ ht _ _ hx (of_decide_eq_true g).1
    have t : r*f x ≤ T.mean f := at_atom hx f (fun _ => flag_nonneg _)
    rw [show f x = 1 from if_pos hit,Rat.mul_one] at t
    rw [flag,if_pos e,Rat.mul_one]
    exact Rat.le_trans h t
  rw [flag,if_neg e,Rat.mul_zero]
  conv => lhs; rw [← T.constant 0]
  exact mono T (fun _ _ => flag_nonneg _)

end EH26.Dense.Early
