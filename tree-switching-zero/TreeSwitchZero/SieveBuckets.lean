module

public import TreeSwitchZero.SieveRatio

@[expose] public section


/-! Group possible joins by the modular score ratio. Each successful inverse
supports binary partitioning by the key. No assumption about the frequency
or even the existence of successful inversions enters the coverage proof. -/
namespace TreeSwitchZero.Enumeration
open Shape

abbrev Bucket := List (ℕ × Shape)

def crossAll (test : Shape → Shape → Bool) (u v : Bucket) : Bool :=
  u.all fun a => v.all fun b => test a.2 b.2

def splitAll (test : Shape → Shape → Bool) : ℕ → Bucket → Bucket → Bool
  | 0, u, v => crossAll test u v
  | d+1, u, v =>
    if u.isEmpty || v.isEmpty then true else
    let l := u.partition (fun a => a.1.testBit d)
    let r := v.partition (fun b => b.1.testBit d)
    splitAll test d l.1 r.1 && splitAll test d l.2 r.2

def joinAll (x : ℤ) (test : Shape → Shape → Bool) (d : ℕ) (u v : List Shape) : Bool :=
  let l := u.map fun a => (lkey x a, a)
  let r := v.map fun b => (rkey x b, b)
  let ls := l.partition fun a => a.1 == 4591
  let rs := r.partition fun b => b.1 == 4591
  crossAll test ls.1 r && crossAll test l rs.1 && splitAll test d ls.2 rs.2

variable {test : Shape → Shape → Bool} {u v : Bucket} {a b : Shape} {i j : ℕ}

private theorem cross_ok (h : crossAll test u v = true)
    (ha : (i,a) ∈ u) (hb : (j,b) ∈ v) : test a b = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb

private theorem split_ok {d : ℕ} (h : splitAll test d u v = true)
    (ha : (i,a) ∈ u) (hb : (i,b) ∈ v) : test a b = true := by
  induction d generalizing u v with
  | zero => exact cross_ok h ha hb
  | succ d ih =>
    have hu : u.isEmpty = false := by simpa using List.ne_nil_of_mem ha
    have hv : v.isEmpty = false := by simpa using List.ne_nil_of_mem hb
    simp only [splitAll,hu,hv,Bool.false_or,Bool.false_eq_true,ite_false,
      List.partition_eq_filter_filter,Bool.and_eq_true] at h
    by_cases e : i.testBit d = true
    · exact ih h.1 (List.mem_filter.mpr ⟨ha,e⟩) (List.mem_filter.mpr ⟨hb,e⟩)
    · exact ih h.2 (List.mem_filter.mpr ⟨ha,by simp [e]⟩)
        (List.mem_filter.mpr ⟨hb,by simp [e]⟩)

theorem join_ok {x : ℤ} {d : ℕ} {l r : List Shape} (h : joinAll x test d l r = true)
    (ha : a ∈ l) (hb : b ∈ r) (p : (4591 : ℤ) ∣ (score x (fork a b)).1) : test a b = true := by
  simp only [joinAll,List.partition_eq_filter_filter,Bool.and_eq_true] at h
  have hl : (lkey x a, a) ∈ l.map (fun t => (lkey x t,t)) := List.mem_map.mpr ⟨a,ha,rfl⟩
  have hr : (rkey x b, b) ∈ r.map (fun t => (rkey x t,t)) := List.mem_map.mpr ⟨b,hb,rfl⟩
  by_cases u : lkey x a = 4591
  · exact cross_ok h.1.1 (List.mem_filter.mpr ⟨hl,by simp [u]⟩) hr
  by_cases v : rkey x b = 4591
  · exact cross_ok h.1.2 hl (List.mem_filter.mpr ⟨hr,by simp [v]⟩)
  have eq := keys p u v
  apply split_ok h.2 (List.mem_filter.mpr ⟨hl,by simp [u]⟩)
  rw [eq]
  exact List.mem_filter.mpr ⟨hr,by simp [v]⟩

end TreeSwitchZero.Enumeration
