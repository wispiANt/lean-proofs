module

public import EH26.CellsLinear

/-! A layer has three optional tests. They record the nearest strictly
lower height, any coincident height and the nearest strictly upper
height. The enable bit makes the entire code real-valued. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Sweep.Scalar.Field Sweep.Scalar.Field.Uni
open scoped Classical

abbrev Layer := Nat → Row

def disabled : Row := fun _ => 0
def enabled (a : Row) : Row
  | 0 => 1
  | i+1 => a i

def options (l : List Row) := disabled :: l.map enabled

def check (c : Row) (p : Row → Prop) :=
  c 0 ≠ 0 → p (fun i => c (i+1))

theorem off (p) : check disabled p := fun n => False.elim (n rfl)
theorem on (a p) : check (enabled a) p ↔ p a :=
  ⟨fun h => h (show (1:R) ≠ 0 by have := R.pos_one; grind),fun h _ => h⟩

private theorem extreme (v : Row → R) (p : Row → Prop) (l : List Row)
    (h : ∃ a ∈ l, p a) :
    ∃ a ∈ l, p a ∧ ∀ b ∈ l, p b → v b ≤ v a := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : ∃ b ∈ l, p b
    · obtain ⟨b,hb,pb,t⟩ := ih e
      by_cases g : p a ∧ v b ≤ v a
      · exact ⟨a,List.mem_cons_self,g.1,fun c hc pc => by
          rcases List.mem_cons.mp hc with rfl|hc
          · grind
          · have := t c hc pc; grind⟩
      · exact ⟨b,List.mem_cons_of_mem _ hb,pb,fun c hc pc => by
          rcases List.mem_cons.mp hc with rfl|hc
          · grind
          · exact t c hc pc⟩
    · refine ⟨a,List.mem_cons_self,by grind,fun c hc pc => ?_⟩
      rcases List.mem_cons.mp hc with rfl|hc
      · grind
      · exact False.elim (e ⟨_,hc,pc⟩)

private theorem select (l : List Row) (v : Row → R) (p : Row → Prop) :
    ∃ a ∈ options l, check a p ∧ ∀ q, check a q →
      ∀ b ∈ l, p b → ∃ c ∈ l, v b ≤ v c ∧ q c := by
  by_cases h : ∃ a ∈ l, p a
  · obtain ⟨a,ha,pa,t⟩ := extreme v p l h
    exact ⟨enabled a,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ha,rfl⟩),
      (on _ _).mpr pa,fun q hq b hb pb => ⟨_,ha,t _ hb pb,(on _ _).mp hq⟩⟩
  · exact ⟨_,List.mem_cons_self,off _,fun _ _ b hb pb => False.elim (h ⟨_,hb,pb⟩)⟩

def level (n : Nat) (x : Row) (a : Row) := dot n (height n a) x

def layer (n : Nat) (c : Layer) (x : Row) :=
  check (c 0) (fun a => level n x a < x n) ∧
  check (c 1) (fun a => level n x a = x n) ∧
  check (c 2) (fun a => x n < level n x a)

def triple (a : Row) (b : Row × Row) : Layer
  | 0 => a
  | 1 => b.1
  | _ => b.2

def choices (l : List Row) :=
  pairs triple (options l) (pairs Prod.mk (options l) (options l))

def Heights (n : Nat) (l : List Row) (x y : Row) :=
  ∀ t ∈ l, sign (x n - level n x t) = sign (y n - level n y t)

theorem layer_heights (n : Nat) (l : List Row) (x : Row) :
    ∃ c ∈ choices l, layer n c x ∧
      ∀ y, Fixed n (project n l) x y → layer n c y → Heights n l x y := by
  obtain ⟨a,ha,pa,la⟩ := select l (level n x) (fun t => level n x t < x n)
  obtain ⟨b,hb,pb,lb⟩ := select l (level n x) (fun t => level n x t = x n)
  obtain ⟨c,hc,pc,lc⟩ := select l (fun t => -level n x t) (fun t => x n < level n x t)
  refine ⟨triple a (b,c),pair_mem.mpr ⟨_,ha,_,pair_mem.mpr ⟨_,hb,_,hc,rfl⟩,rfl⟩,
    ⟨pa,pb,pc⟩,fun y h u => ?_⟩
  have mono : ∀ i ∈ l, ∀ j ∈ l, level n x i ≤ level n x j → level n y i ≤ level n y j :=
    fun _ hi _ hj => order h hi hj
  intro t ht
  rw [sign_sub]
  change ((x n < level n x t ↔ y n < level n y t) ∧ (x n = level n x t ↔ y n = level n y t))
  by_cases low : level n x t < x n
  · obtain ⟨i,hi,hv,k⟩ := la (fun r => level n y r < y n) u.1 t ht low
    have := mono _ ht _ hi hv
    grind
  by_cases eq : level n x t = x n
  · have chooseEq : check b (fun r => level n x r = x n ∧ level n y r = y n) :=
      fun g => ⟨pb g,u.2.1 g⟩
    obtain ⟨j,hj,_,e,w⟩ := lb _ chooseEq t ht eq
    have := mono _ ht _ hj (by grind)
    have := mono _ hj _ ht (by grind)
    grind
  · obtain ⟨i,hi,hv,k⟩ := lc (fun r => y n < level n y r) u.2.2 t ht (by grind)
    have := mono _ hi _ ht (by grind)
    grind

theorem layer_exists (n : Nat) (l : List Row) (x : Row) :
    ∃ c ∈ choices l, layer n c x ∧
      ∀ y, Fixed n (project n l) x y → layer n c y → Fixed (n+1) l x y := by
  obtain ⟨c,hc,e,w⟩ := layer_heights n l x
  exact ⟨c,hc,e,fun y h u => lift_sign h (w y h u)⟩

end EH26.Cells
