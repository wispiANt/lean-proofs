module

public import BM.Statement
public import BM.CompileOrder

@[expose] public section

/-! Enumerate strict scale orders, checking on three positions. Restrict
a comparison to the ranks of the at most three indices it mentions. -/
namespace BM.Compile
open EH25.SweepOrder EH25.SweepOnline
variable {c r : Nat}

theorem all_cells (x : Label c r × Label c r × Ordering) : x ∈ cells c r := by
  obtain ⟨a,b,k⟩ := x
  have all (z : Label c r) : z ∈ labels c r := by cases z <;> simp [labels,List.finRange]
  exact List.mem_flatMap.mpr ⟨a,all _,List.mem_flatMap.mpr ⟨b,all _,
    List.mem_map.mpr ⟨k,by cases k <;> simp,rfl⟩⟩⟩

def tables (c r : Nat) : List (Table c r) := maps [true,false] (cells c r)

theorem all_tables (t : Table c r) : t ∈ tables c r := by
  obtain ⟨g,m,h⟩ := maps_mem [true,false] (by intro b; cases b <;> simp) (cells c r) t
  exact (show g = t from funext fun x => h x (all_cells _)) ▸ m

def pos : Name c r → Nat
  | .inl _ => 0
  | .inr (_,i) => i

def place (f : Nat → Nat) : Name c r → Name c r
  | .inl a => .inl a
  | .inr (a,i) => .inr (a,f i)

theorem place_eq {f : Nat → Nat} {a b : Name c r}
    (cmp : compare (f (pos a)) (f (pos b)) = compare (pos a) (pos b))
    (eq : place f a = place f b) : a = b := by
  rcases a with a|⟨a,i⟩ <;> rcases b with b|⟨b,j⟩ <;> simp_all [place,pos]
  exact Nat.compare_eq_eq.mp cmp.symm

theorem place_above (t : Table c r) (f : Nat → Nat) (a b : Name c r)
    (cmp : compare (f (pos a)) (f (pos b)) = compare (pos a) (pos b)) :
    above t (place f a) (place f b) = above t a b := by
  rcases a with a|⟨a,i⟩ <;> rcases b with b|⟨b,j⟩ <;> simp_all [place,pos,above,label,ord]

theorem compress (l : List Nat) :
    ∃ f : Nat → Nat, (∀ i ∈ l, f i < l.length) ∧
      ∀ i ∈ l, ∀ j ∈ l, compare (f i) (f j) = compare i j := by
  let p := fun x y : Nat => decide (y < x)
  let f := fun i => l.countP (p i)
  refine ⟨f,fun i hi => count_bound hi (by simp [p]),?_⟩
  have inc (i j) (hi : i ∈ l) (lt : i < j) : f i < f j := by
    apply count_strict _ hi (by simp [p]) (by simpa [p] using lt)
    exact fun _ h => decide_eq_true (Nat.lt_trans (of_decide_eq_true h) lt)
  intro i hi j hj
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (inc i j hi h)]
  · simp
  rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (inc j i hj h)]

theorem valid_iff (t : Table c r) : testOrder t = true ↔ Valid t := by
  simp only [testOrder,List.all_eq_true,mem_names,decide_eq_true_eq]
  constructor
  · intro h
    have localAll (a b z : Name c r) :
        above t a a = false ∧ (a = b ∨ above t a b ∨ above t b a) ∧
        (above t a b → above t b z → above t a z) := by
      let l := [pos a,pos b,pos z]
      obtain ⟨f,bound,cmp⟩ := compress l
      have valid (x : Name c r) (m : pos x ∈ l) : Inside 3 (place f x) := by
        cases x with
        | inl => trivial
        | inr => exact bound _ m
      have ha : pos a ∈ l := by simp [l]
      have hb : pos b ∈ l := by simp [l]
      have hz : pos z ∈ l := by simp [l]
      have q := h _ (valid a ha) _ (valid b hb) _ (valid z hz)
      rw [place_above t f a a (cmp _ ha _ ha),place_above t f a b (cmp _ ha _ hb),
        place_above t f b a (cmp _ hb _ ha),place_above t f b z (cmp _ hb _ hz),
        place_above t f a z (cmp _ ha _ hz)] at q
      exact ⟨q.1,Or.imp_left (place_eq (cmp _ ha _ hb)) q.2.1,q.2.2⟩
    exact ⟨fun a => (localAll a a a).1,fun a b => (localAll a b a).2.1,
      fun a b z => (localAll a b z).2.2⟩
  · exact fun h a _ b _ z _ => ⟨h.irrefl _,h.total _ _,h.trans _ _ _⟩

end BM.Compile
