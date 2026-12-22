module

public import EH26.Order69

/-! A homogeneous physical key order. Index zero hosts all common labels,
and each repeated label at physical position i uses index i+1. The
comparison table is read at side false. Only the three-index check is
needed, including for arbitrary embeddings into a larger word. -/

@[expose] public section
namespace EH26.Frame.Order70
open Std Erdos838.Group Sweep Sweep.Flags Describe60
open Order69 (Label)
variable {a n m : Nat} {I : Type}

def token (k : Truth67.Key a) : Label a × Nat :=
  match k.1 with
  | 0 => (.inl k.2,0)
  | i+1 => (.inr k.2,i+1)

variable (o : Pivot.OrderTable (Label a))

def beats (x y : Truth67.Key a) := o false (token x).1 (token y).1 (rel x.1 y.1)

def keys (n : Nat) := (Truth67.keys a n).mergeSort (fun x y => !(beats o y x))

theorem perm (n : Nat) : (keys o n).Perm (Truth67.keys a n) := List.mergeSort_perm _ _

theorem nodup (n : Nat) : (keys o n).Nodup :=
  (perm o n).nodup_iff.mpr (Slots68.keys a n).nodup

theorem mem (k : Truth67.Key a) : k ∈ keys o n ↔ k.1 ≤ n := by
  rw [(perm o n).mem_iff]
  exact ⟨Order69.in_range k,fun h => Truth67.key_mem _ h _⟩

def embed (f : Fin n → Fin m) (j : Truth67.Key a) : Truth67.Key a := (Truth67.place f j.1,j.2)

noncomputable def rankAt (f : Fin n → Fin m) (j : Truth67.Key a) :=
  rank (keys o m) (embed f j)

@[simp] theorem token_snd (k : Truth67.Key a) : (token k).2 = k.1 := by
  obtain ⟨i,j⟩ := k
  cases i <;> rfl

theorem token_inj {x y : Truth67.Key a} (e : token x = token y) : x = y := by
  obtain ⟨i,t⟩ := x
  obtain ⟨j,u⟩ := y
  cases i <;> cases j <;> simp [token] at e ⊢ <;> grind

variable (d : Directions I) (ok : OrderChecks (Pivot.reader d o) 3)

theorem read_eq (x y : Truth67.Key a) :
    (Pivot.reader d o).beats false (token x) (token y) = beats o x y := by
  simp [Reading.beats,Pivot.reader,beats]

include ok

theorem irr (x : Truth67.Key a) : beats o x x = false := by
  rw [← read_eq o d]
  exact (three_indices _ ok _).irr _ _ (Nat.lt_succ_self _)

theorem total (x y : Truth67.Key a) : beats o x y ∨ x = y ∨ beats o y x := by
  have h := (three_indices _ ok ((token x).2 + (token y).2 + 1)).total false
    (token x) (token y) (by omega) (by omega)
  rw [read_eq,read_eq] at h
  exact h.imp_right (fun t => t.imp_left token_inj)

theorem trans (x y z : Truth67.Key a) :
    beats o x y → beats o y z → beats o x z := by
  rw [← read_eq o d,← read_eq o d,← read_eq o d]
  exact (three_indices _ ok ((token x).2 + (token y).2 + (token z).2 + 1)).trans
    _ _ _ _ (by omega) (by omega) (by omega)

theorem sorted (n : Nat) : (keys o n).Pairwise (fun x y => beats o x y = true) := by
  let cmp := fun x y => !(beats o y x)
  have asym (x y) (h : beats o x y) : ¬beats o y x := by
    intro t
    have v := trans o d ok x y x h t
    rw [irr o d ok] at v
    contradiction
  have tr (x y z) (h : cmp x y) (k : cmp y z) : cmp x z := by
    simp only [cmp,Bool.not_eq_true',← Bool.not_eq_true] at *
    intro t
    rcases total o d ok x y with u|e|v
    · exact k (trans o d ok _ _ _ t u)
    · exact k (e ▸ t)
    exact h v
  have tot (x y) : (cmp x y || cmp y x) = true := by
    simp only [cmp,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true]
    by_cases h : beats o x y
    · exact .inl (asym _ _ h)
    exact .inr h
  have sorted : (keys o n).Pairwise (fun x y => cmp x y = true) := List.pairwise_mergeSort tr tot _
  apply (sorted.and (nodup o n)).imp
  intro x y h
  have t := h.1
  simp only [cmp,Bool.not_eq_true',← Bool.not_eq_true] at t
  exact (total o d ok x y).resolve_right (fun u => u.elim h.2 t)

theorem rank_lt {x y : Truth67.Key a} (hx : x ∈ keys o n) (hy : y ∈ keys o n)
    (h : beats o x y) : rank (keys o n) y < rank (keys o n) x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have lt : i < j := by
    rcases Nat.lt_trichotomy i j with l | e | g
    · exact l
    · subst j
      rw [irr o d ok] at h
      contradiction
    have t := List.pairwise_iff_getElem.mp (sorted o d ok n) j i hj hi g
    have bad := trans o d ok _ _ _ h t
    rw [irr o d ok] at bad
    contradiction
  exact List.pairwise_iff_getElem.mp (descending _ (nodup o n)) i j hi hj lt

omit ok
variable (f : Fin n → Fin m) (inc : ∀ i j, i < j → f i < f j)

theorem embed_mem {x : Truth67.Key a} (hx : x ∈ keys o n) : embed f x ∈ keys o m := by
  obtain ⟨i,j⟩ := x
  have hi : i ≤ n := (mem _ _).mp hx
  rw [mem]
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    have t : i < n := hi
    simp only [embed,Truth67.place,dif_pos t]
    exact (f ⟨i,t⟩).isLt

theorem embed_token {x : Truth67.Key a} (hx : x.1 ≤ n) :
    (token (embed f x)).1 = (token x).1 := by
  obtain ⟨i,j⟩ := x
  cases i with
  | zero => rfl
  | succ i => simp [token,embed,Truth67.place,show i < n from hx]

include inc
theorem place_lt {i j : Nat} (hj : j ≤ n) (h : i < j) :
    Truth67.place f i < Truth67.place f j := by
  cases j with
  | zero => contradiction
  | succ j =>
    cases i with
    | zero => simp [Truth67.place,show j < n by omega]
    | succ i =>
      have t := inc ⟨i,by omega⟩ ⟨j,by omega⟩ (show i < j by omega)
      simpa [Truth67.place,show i < n by omega,show j < n by omega] using! t

theorem embed_rel {i j : Nat} (hi : i ≤ n) (hj : j ≤ n) :
    rel (Truth67.place f i) (Truth67.place f j) = rel i j := by
  unfold rel
  rcases Nat.lt_trichotomy i j with h | e | h
  · simp [h,place_lt f inc hj h]
  · simp [e]
  have := place_lt f inc hi h
  simp [Nat.not_lt_of_ge (Nat.le_of_lt this),Nat.not_lt_of_ge (Nat.le_of_lt h), Ne.symm (Nat.ne_of_lt this), Ne.symm (Nat.ne_of_lt h)]

theorem faithful {x y : Truth67.Key a} (hx : x.1 ≤ n) (hy : y.1 ≤ n) :
    beats o (embed f x) (embed f y) = beats o x y := by
  rw [beats,beats,embed_token f hx,embed_token f hy]
  exact congrArg _ (embed_rel f inc hx hy)

include ok in
theorem ordered :
    (keys o n).Pairwise fun i j => rankAt o f j < rankAt o f i := by
  apply (sorted o d ok n).imp_of_mem
  intro i j hi hj lt
  apply rank_lt o d ok (embed_mem o f hi) (embed_mem o f hj)
  rwa [faithful o f inc ((mem o i).mp hi) ((mem o j).mp hj)]

end EH26.Frame.Order70
