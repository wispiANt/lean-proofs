module

public import Std
public import Green24.Arithmetic

@[expose] public section

namespace Green24

abbrev Copy := Int × Int

def Valid (A : List Int) (p : Copy) : Prop :=
  p.2 ≠ 0 ∧ p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 3*p.2 ∈ A

/-- A duplicate-free exhaustive enumeration of the signed copies. -/
def Counts (A : List Int) (m : Nat) : Prop :=
  ∃ L : List Copy, L.Nodup ∧ L.length = m ∧ ∀ p, p ∈ L ↔ Valid A p

def target (n : Nat) := n*n/3 + 1 - n + (if n = 7 then 1 else 0)

def Maximum (n m : Nat) : Prop :=
  (∀ A : List Int, A.Nodup → A.length = n → ∀ k, Counts A k → k ≤ m) ∧
  ∃ A : List Int, A.Nodup ∧ A.length = n ∧ Counts A m

def interval : Nat → List Int
  | 0 => []
  | n+1 => n :: interval n

@[simp] theorem mem_interval (x : Int) (n : Nat) :
    x ∈ interval n ↔ 0 ≤ x ∧ x < n := by
  induction n with
  | zero => simp [interval] <;> omega
  | succ n ih => rw [interval, List.mem_cons, ih]; omega

@[simp] theorem len_interval (n : Nat) : (interval n).length = n := by
  induction n <;> simp_all [interval]

theorem nd_interval (n : Nat) : (interval n).Nodup := by
  induction n <;> simp_all [interval]

def up (x i : Nat) : Copy := (↑x - 3*((i:Int)+1), (i:Int)+1)
def down (x b i : Nat) : Copy := (x, -((i:Int)+b+1))

private theorem ndMap (f : Nat → Copy) (n : Nat)
    (h : ∀ i j, f i = f j → i = j) : ((List.range n).map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.nodup_range.imp fun {i j} hij e => hij (h i j e)

private theorem extend {n m : Nat} (h : Counts (interval n) m)
    (b : Nat) (hb : b ≤ 1) :
    Counts (((n+b : Nat) : Int) :: interval n)
      (m + (n+b)/3 + ((n+b)/3-b)) := by
  obtain ⟨L, nd, len, mem⟩ := h
  let x := n+b
  refine ⟨L ++ (List.range (x/3)).map (up x) ++
    (List.range (x/3-b)).map (down x b), ?_, by simp [len,x,Nat.add_assoc], ?_⟩
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨nd, ndMap _ _ ?_, ?_⟩, ndMap _ _ ?_, ?_⟩
    · intro i j e
      simp [up] at e
      omega
    · intro a ha c hc
      rw [mem] at ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      rintro rfl
      simp [Valid, up, x] at ha
      omega
    · intro i j e
      simp [down] at e
      omega
    · intro a ha c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      rintro rfl
      simp [mem, Valid, up, down, x] at ha
      grind
  · rintro ⟨s,d⟩
    simp only [List.mem_append, mem, List.mem_map, List.mem_range, Valid,
      List.mem_cons, mem_interval, up, down, Prod.mk.injEq, x]
    constructor
    · rintro ((h | ⟨i,hi,e,f⟩) | ⟨i,hi,e,f⟩) <;> omega
    · intro h
      by_cases hd : d > 0
      · by_cases he : s + 3*d = ↑(n+b : Nat)
        · exact .inl (.inr ⟨d.toNat-1, by omega, by omega, by omega⟩)
        · exact .inl (.inl (by omega))
      · by_cases he : s = ↑(n+b : Nat)
        · exact .inr ⟨(-d).toNat-b-1, by omega, by omega, by omega⟩
        · exact .inl (.inl (by omega))

theorem interval_count (n : Nat) :
    ∃ m, Counts (interval n) m ∧ 3*(m+n) = n*n + if n%3 = 0 then 0 else 2 := by
  induction n with
  | zero => exact ⟨0, ⟨[], by simp, rfl, by simp [Valid, interval]⟩, rfl⟩
  | succ n ih =>
    obtain ⟨m,h,e⟩ := ih
    refine ⟨_, extend h 0 (by decide), ?_⟩
    rw [show n.succ*n.succ = n*n + 2*n + 1 by grind]
    split at e <;> split <;> omega

def seven : List Int := [0,3,6,8,9,12,18]
def sevenCopies : List Copy := [(0, 3), (0, 6), (3, 3), (3, 5), (6, 2), (9, -3), (9, -1), (9, 3), (12, -4), (12, -3), (18, -6)]

set_option maxHeartbeats 2000000 in
theorem seven_count : Counts seven 11 := by
  refine ⟨sevenCopies, by decide, rfl, ?_⟩
  rintro ⟨s,d⟩
  have small : ∀ i : Fin 19, ∀ j : Fin 13,
      ((↑i.val, (j.val:Int)-6) : Copy) ∈ sevenCopies ↔
      Valid seven (↑i.val, (j.val:Int)-6) := by
    unfold Valid
    decide +kernel
  by_cases h : 0 ≤ s ∧ s < 19 ∧ -6 ≤ d ∧ d ≤ 6
  · have a := small ⟨s.toNat, by omega⟩ ⟨(d+6).toNat, by omega⟩
    simp only at a
    rw [show (↑s.toNat : Int) = s by omega, show (↑(d+6).toNat : Int)-6 = d by omega] at a
    exact a
  · have b : ∀ x ∈ seven, 0 ≤ x ∧ x ≤ 18 := by decide
    constructor
    · simp only [sevenCopies, List.mem_cons, Prod.mk.injEq, List.not_mem_nil]
      intro hmem; exfalso; rcases hmem with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;> omega
    · intro v
      have := b _ v.2.1
      have := b _ v.2.2.2
      dsimp at *
      omega

def witness (n : Nat) : List Int :=
  if n = 7 then seven else if n%3 = 0 then n :: interval (n-1) else interval n

theorem attainment (n : Nat) (hn : 1 ≤ n) :
    (witness n).Nodup ∧ (witness n).length = n ∧ Counts (witness n) (target n) := by
  unfold witness
  split
  · subst n
    exact ⟨by decide, rfl, seven_count⟩
  split
  · obtain ⟨m,h,e⟩ := interval_count (n-1)
    refine ⟨by simp [nd_interval], by simp; omega, ?_⟩
    have he := extend h 1 (by decide)
    rw [Nat.sub_add_cancel hn] at he
    have eq : (n-1)*(n-1) + 2*n = n*n+1 := by
      cases n with
      | zero => omega
      | succ k => simp only [Nat.succ_sub_one]; grind
    unfold target
    suffices targetN : n*n/3 + 1 - n + (if n = 7 then 1 else 0) = m + n/3 + (n/3-1) from targetN.symm ▸ he
    split at e <;> split <;> omega
  · obtain ⟨m,h,e⟩ := interval_count n
    refine ⟨nd_interval _, len_interval _, ?_⟩
    unfold target
    suffices targetN : n*n/3 + 1 - n + (if n = 7 then 1 else 0) = m from targetN.symm ▸ h
    split at e <;> split <;> omega


def row {α : Type} (f : α → Int) (r : Int) (L : List α) :=
  L.filter fun x => decide (f x % 3 = r)

theorem rows {α : Type} (f : α → Int) (L : List α) :
    (row f 0 L).length + (row f 1 L).length + (row f 2 L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have : f x % 3 = 0 ∨ f x % 3 = 1 ∨ f x % 3 = 2 := by omega
    unfold row at *
    rcases this with h|h|h <;> simp [h] <;> omega

abbrev size (A : List Int) (i : Int) := (row id i A).length

/-- The nontrivial row estimate needed from EXACT (2), in original coordinates.
The list L may contain any subset of copies starting in the specified row. -/
def OutsideBound (n : Nat) : Prop :=
  ∀ (A : List Int), A.length = n → A.Nodup → ∀ (i j k : Int),
    ((i,j,k) = (0,1,2) ∨ (i,j,k) = (1,2,0) ∨ (i,j,k) = (2,0,1)) →
    size A i < A.length →
    ∀ L : List Copy, L.Nodup → (∀ p ∈ L, Valid A p ∧ p.1 % 3 = i) →
    RowBound (size A i) (size A j) (size A k) L.length

private theorem shrink {A : List Int} {r : Int} (same : ∀ x ∈ A, x%3 = r)
    {p : Copy} (hp : Valid A p) :
    Valid (A.map (· / 3)) (p.1/3,p.2/3) ∧ (p.2/3).natAbs < p.2.natAbs := by
  obtain ⟨ne,a,b,c⟩ := hp
  have := same _ a
  have := same _ b
  refine ⟨⟨by dsimp; omega, List.mem_map.mpr ⟨_,a,rfl⟩,
    List.mem_map.mpr ⟨_,b,by dsimp; omega⟩,
    List.mem_map.mpr ⟨_,c,by dsimp; omega⟩⟩, by omega⟩

private theorem upper {n : Nat} (outside : OutsideBound n) (t : Nat)
    (A : List Int) (len : A.length = n) (nd : A.Nodup) (L : List Copy) (nl : L.Nodup)
    (v : ∀ p ∈ L, Valid A p) (small : ∃ p ∈ L, p.2.natAbs = t) :
    L.length ≤ target A.length := by
  induction t using Nat.strongRecOn generalizing A L with
  | ind t ih =>
    by_cases h : ∃ r, ∀ x ∈ A, x%3 = r
    · obtain ⟨r,same⟩ := h
      obtain ⟨p,hp,rfl⟩ := small
      let f : Copy → Copy := fun q => (q.1/3,q.2/3)
      have na : (A.map (· / 3)).Nodup := by
        unfold List.Nodup
        rw [List.pairwise_map]
        exact nd.imp_of_mem fun {a b} ha hb ne e => by
          have := same a ha
          have := same b hb
          omega
      have nm : (L.map f).Nodup := by
        unfold List.Nodup
        rw [List.pairwise_map]
        apply List.Pairwise.imp_of_mem _ nl
        intro a b ha hb ne e
        have := same _ (v a ha).2.1
        have := same _ (v b hb).2.1
        have := same _ (v a ha).2.2.1
        have := same _ (v b hb).2.2.1
        simp [f] at e
        exact ne (Prod.ext (by omega) (by omega))
      have vm : ∀ q ∈ L.map f, Valid (A.map (· / 3)) q := by
        intro q hq
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
        exact (shrink same (v a ha)).1
      simpa using ih _ (shrink same (v p hp)).2 _ (by simpa using len) na _ nm vm
        ⟨f p, List.mem_map.mpr ⟨p,hp,rfl⟩, rfl⟩
    · have est : ∀ i j k : Int,
          ((i,j,k) = (0,1,2) ∨ (i,j,k) = (1,2,0) ∨ (i,j,k) = (2,0,1)) →
          RowBound (size A i) (size A j) (size A k) (row Prod.fst i L).length := by
        intro i j k cyc
        apply outside A len nd i j k cyc
        · unfold size row
          apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
          intro eq
          exact h ⟨i,fun x hx => of_decide_eq_true (List.length_filter_eq_length_iff.mp eq x hx)⟩
        · exact nl.filter _
        · intro p hp
          obtain ⟨a,b⟩ := List.mem_filter.mp hp
          exact ⟨v p a, of_decide_eq_true b⟩
      have bound := combine (est 0 1 2 (by decide)) (est 1 2 0 (by decide)) (est 2 0 1 (by decide))
      unfold size at bound
      rw [rows, rows] at bound
      exact bound

theorem maximum_of_outside (n : Nat) (outside : OutsideBound n) (hn : 1 ≤ n) :
    Maximum n (target n) := by
  refine ⟨?_, witness n, attainment n hn⟩
  rintro A nd rfl k ⟨L,nl,rfl,mem⟩
  cases L with
  | nil => exact Nat.zero_le _
  | cons p ps =>
    exact upper outside _ A rfl nd _ nl (fun q h => (mem q).mp h) ⟨p,by simp,rfl⟩

end Green24
