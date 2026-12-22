module

public import EH26.FrameLeading

/-! Enumerate every role-dependent coordinate tuple exactly once. -/

@[expose] public section
namespace EH26.Frame
variable {R : Type} [DecidableEq R] {dim : R → Nat}

def put {V : R → Type} (x : (r : R) → V r) (i : R) (y : V i) : (r : R) → V r :=
  fun r => if h : i = r then h ▸ y else x r

@[simp] theorem put_hit {V : R → Type} (x : (r : R) → V r) (i : R) (y : V i) :
    put x i y i = y := by simp [put]

theorem put_miss {V : R → Type} (x : (r : R) → V r) (i : R) (y : V i) {j : R}
    (ne : i ≠ j) : put x i y j = x j := by simp [put,ne]

def enumerate : List R → Key dim → List (Key dim)
  | [], k => [k]
  | r::rs, k => (List.finRange (dim r)).flatMap fun i => enumerate rs (put k r i)

theorem fixed_key {rs : List R} {seed k : Key dim} (h : k ∈ enumerate rs seed)
    {r : R} (hr : r ∉ rs) : k r = seed r := by
  induction rs generalizing seed with
  | nil => rw [show k = seed by simpa [enumerate] using h]
  | cons a rs ih =>
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
    rw [ih m (fun e => hr (List.mem_cons_of_mem _ e)),put_miss _ _ _ (fun eq => hr (by simp [eq]))]

theorem all_keys (rs : List R) (seed k : Key dim) (cover : ∀ r, r ∉ rs → k r = seed r) :
    k ∈ enumerate rs seed := by
  induction rs generalizing seed with
  | nil =>
    have e : k = seed := funext fun r => cover r (by simp)
    simp [e,enumerate]
  | cons a rs ih =>
    refine List.mem_flatMap.mpr ⟨k a,by simp [List.finRange],ih (put seed a (k a)) ?_⟩
    intro r hr
    by_cases eq : a = r
    · subst r
      simp
    rw [put_miss _ _ _ eq]
    exact cover _ (by simp [Ne.symm eq,hr])

theorem enumerate_unique (rs : List R) (nd : rs.Nodup) (seed : Key dim) :
    (enumerate rs seed).Nodup := by
  induction rs generalizing seed with
  | nil => simp [enumerate]
  | cons r rs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [enumerate]
    refine List.pairwise_flatMap.mpr ⟨fun _ _ => ih tail _,?_⟩
    apply List.Pairwise.imp _ (show (List.finRange (dim r)).Pairwise (· ≠ ·) from rows_distinct)
    intro i j ne x hx y hy eq
    subst y
    have a := fixed_key hx out
    have b := fixed_key hy out
    rw [put_hit] at a b
    exact ne (a.symm.trans b)

end EH26.Frame
