module

public import EH26.DenseExterior

/-! A fixed-line estimate under each empirical part posterior
controls the whole random list of lines chosen from other branches. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Album
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Registers.Process
open Laws Laws.Source Geo.Words.Game.Marker EH25.Geo
open scoped Classical
variable {X P : Type} {k d N : Nat} {s : Laws.Source X k d}
    (A : Album s N P) (G : Nat) (p : Pruning (Grid X)) (w : s.Sample)
    (ts : List (Test (Grid X))) (a : Nat)

def touches (f : Cutting.Line) (x : Grid X) :=
  decide (p.erase x = false ∧ Cutting.touches (A.seen a x.1.1) f)

def hit (T : Law (Grid X)) (x : Grid X) :=
  decide (∃ f ∈ (A.exterior G ts T x).lines, A.touches p a f x)

def Fixed (b : Rat) :=
  ∀ x, ∀ hx : x ∈ (s.mixed w).ys, ∀ f,
    charge (empirical (pool ts (s.mixed w).ys x) (pool_pos ts hx)) (A.touches p a f) ≤ b

theorem unchanged {x y : Grid X} (h : Process.agrees ts x y = true) (T : Law (Grid X)) :
    A.exterior G ts T x = A.exterior G ts T y := by
  have e : others ts T x = others ts T y := by
    apply List.filter_congr
    intro z _
    have u : Process.agrees ts x z = Process.agrees ts y z := by
      simp only [Process.agrees]
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true,List.all_eq_true]
      have g (t) (ht : t ∈ ts) : t.take x = t.take y :=
        beq_iff_eq.mp (List.all_eq_true.mp h t ht)
      exact ⟨fun v t ht => by rw [← g t ht]; exact v t ht,
        fun v t ht => by rw [g t ht]; exact v t ht⟩
    rw [u]
  rw [exterior,exterior,e]

theorem estimate {b : Rat} (nn : 0 ≤ b) (part : ∃ us, s.questions w (s.mixed w) true = ts++us)
    (test : A.Fixed p w ts a b) :
    weighted (s.tree w (s.mixed w) true) (fun T x => flag (A.hit G p ts a T x)) ≤
      (price k N:Rat)*b := by
  obtain ⟨us,e⟩ := part
  unfold Source.tree
  rw [e]
  apply expose
  constructor
  · intro x _ T _ M _ eq
    have r := A.exterior_mem G eq
    simp only [hit,r]
  · intro x hx T ht
    rw [← e] at ht
    have u := A.limit G ts T x (s.few w _ _ _ ht)
    have q := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr u) nn
    rw [← total_const] at q
    apply Rat.le_trans _ q
    apply union_mean _ _ (A.touches p a) _ _ _ (fun f _ => test x hx f)
    intro y hy bad
    have m : y ∈ pool ts (s.mixed w).ys x := path_mem [] _ _ hy
    rw [A.unchanged G ts (List.mem_filter.mp m).2 T]
    exact of_decide_eq_true bad

end EH26.Dense.Album
