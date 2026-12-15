module

public import Brualdi.Basic

@[expose] public section

namespace BipartiteFeedback

abbrev Board (r c : ℕ) := Fin r → Fin c → Bool

variable {r c : ℕ}

def flipCells (A : Board r c) (S : Finset (Fin r × Fin c)) : Board r c :=
  fun i x => if (i, x) ∈ S then !(A i x) else A i x

def rectCells (i j : Fin r) (x y : Fin c) : Finset (Fin r × Fin c) :=
  {(i, x), (j, x), (j, y), (i, y)}

/-- A path with exactly the given number of legal interchanges. -/
inductive SwitchPath : Board r c → Board r c → ℕ → Prop where
  | refl (A : Board r c) : SwitchPath A A 0
  | cons {A B : Board r c} {n : ℕ} (i j : Fin r) (x y : Fin c)
      (hij : i ≠ j) (hxy : x ≠ y)
      (hix : A i x = true) (hjx : A j x = false)
      (hjy : A j y = true) (hiy : A i y = false)
      (tail : SwitchPath (flipCells A (rectCells i j x y)) B n) :
      SwitchPath A B (n + 1)

theorem SwitchPath.trans {A B C : Board r c} {m n : ℕ}
    (p : SwitchPath A B m) (q : SwitchPath B C n) : SwitchPath A C (m + n) := by
  induction p with
  | refl => simpa using q
  | cons i j x y hij hxy hix hjx hjy hiy _ ih =>
    rw [Nat.succ_add]
    exact .cons i j x y hij hxy hix hjx hjy hiy (ih q)

/-- Column t contains the two cycle cells at rows t and t+1, with a k = a 0. -/
def cycleCells (k : ℕ) (a : ℕ → Fin r) (b : ℕ → Fin c) : Finset (Fin r × Fin c) :=
  (Finset.range k).biUnion fun t => {(a t, b t), (a (t + 1), b t)}

private theorem mem_cycle_iff {k : ℕ} {a : ℕ → Fin r} {b : ℕ → Fin c}
    {i : Fin r} {x : Fin c} :
    (i, x) ∈ cycleCells k a b ↔
      ∃ t < k, x = b t ∧ (i = a t ∨ i = a (t+1)) := by
  simp only [cycleCells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, ← or_and_right]
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

private theorem mem_cycle_at {k : ℕ} {a : ℕ → Fin r} {b : ℕ → Fin c}
    (hb : Set.InjOn b (Set.Iio k)) (i : Fin r) (t : ℕ) (ht : t < k) :
    (i, b t) ∈ cycleCells k a b ↔ i = a t ∨ i = a (t+1) := by
  rw [mem_cycle_iff]
  constructor
  · rintro ⟨s, hs, h, h'⟩
    rwa [hb ht hs h]
  · exact fun h => ⟨t, ht, rfl, h⟩

private def skipRow (a : ℕ → Fin r) : ℕ → Fin r
  | 0 => a 0
  | t + 1 => a (t+2)

private def skipCol (b : ℕ → Fin c) (t : ℕ) : Fin c := b (t+1)

private theorem inj_skipRow {n : ℕ} {a : ℕ → Fin r}
    (ha : Set.InjOn a (Set.Iio (n+1))) : Set.InjOn (skipRow a) (Set.Iio n) := by
  intro i hi j hj he
  change i < n at hi
  change j < n at hj
  have heq : ∀ i j, i < n+1 → j < n+1 → a i = a j → i = j :=
    fun _ _ hi hj => ha hi hj
  cases i <;> cases j
  · rfl
  all_goals
    simp only [skipRow] at he
    have eq := heq _ _ (by omega) (by omega) he
    omega

private theorem inj_skipCol {n : ℕ} {b : ℕ → Fin c}
    (hb : Set.InjOn b (Set.Iio (n+1))) : Set.InjOn (skipCol b) (Set.Iio n) := by
  intro i hi j hj he
  exact Nat.succ.inj (hb (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) he)

private theorem head_not_mem {n : ℕ} {a : ℕ → Fin r} {b : ℕ → Fin c}
    (hb : Set.InjOn b (Set.Iio (n+1))) (i : Fin r) :
    (i, b 0) ∉ cycleCells n a (skipCol b) := by
  rw [mem_cycle_iff]
  rintro ⟨t, ht, eq, _⟩
  exact Nat.zero_ne_add_one t (hb (Nat.zero_lt_succ n) (Nat.succ_lt_succ ht) eq)

private theorem tail_mem_iff {n : ℕ} {a : ℕ → Fin r} {b : ℕ → Fin c}
    {x : Fin c} (hx : x ≠ b 0) (hy : x ≠ b 1) (i : Fin r) :
    (i, x) ∈ cycleCells n (skipRow a) (skipCol b) ↔
      (i, x) ∈ cycleCells (n+1) a b := by
  rw [mem_cycle_iff, mem_cycle_iff]
  constructor
  · rintro ⟨_|t, ht, eq, h⟩
    · exact (hy eq).elim
    · exact ⟨t+2, Nat.succ_lt_succ ht, eq, h⟩
  · rintro ⟨_|(_|t), ht, eq, h⟩
    · exact (hx eq).elim
    · exact (hy eq).elim
    · exact ⟨t+1, Nat.lt_of_succ_lt_succ ht, eq, h⟩

private theorem flipCells_comm (A : Board r c) (S T : Finset (Fin r × Fin c)) :
    flipCells (flipCells A S) T = flipCells (flipCells A T) S := by
  funext i x
  by_cases hs : (i,x) ∈ S <;> by_cases ht : (i,x) ∈ T <;> simp [flipCells, hs, ht]

private theorem flip_head_tail (A : Board r c) {n : ℕ} {a : ℕ → Fin r} {b : ℕ → Fin c}
    (hn : 2 ≤ n) (ha : Set.InjOn a (Set.Iio (n+1))) (hb : Set.InjOn b (Set.Iio (n+1))) :
    flipCells (flipCells A (rectCells (a 0) (a 1) (b 0) (b 1)))
        (cycleCells n (skipRow a) (skipCol b)) = flipCells A (cycleCells (n+1) a b) := by
  have ht : 1 < n+1 := by omega
  have hxy : b 0 ≠ b 1 := fun h => Nat.zero_ne_one (hb (Nat.zero_lt_succ n) ht h)
  have hu : a 0 ≠ a 1 := fun h => Nat.zero_ne_one (ha (Nat.zero_lt_succ n) ht h)
  have hv : a 0 ≠ a 2 := fun h => Nat.zero_ne_add_one 1 (ha (Nat.zero_lt_succ n) (Nat.lt_succ_of_le hn) h)
  have hw : a 1 ≠ a 2 := fun h => Nat.succ_ne_self 1 (ha ht (Nat.lt_succ_of_le hn) h).symm
  funext i x
  by_cases hx : x = b 0
  · subst x
    simp only [flipCells, head_not_mem hb, mem_cycle_at hb i 0 (Nat.zero_lt_succ n)]
    simp [rectCells, hxy]
  by_cases hy : x = b 1
  · subst x
    have htail : (i,b 1) ∈ cycleCells n (skipRow a) (skipCol b) ↔ i = a 0 ∨ i = a 2 :=
      mem_cycle_at (inj_skipCol hb) i 0 (by omega)
    simp only [flipCells, htail, mem_cycle_at hb i 1 ht]
    by_cases hi : i = a 0
    · subst i
      simp [rectCells, hu, hv, hx]
    by_cases hj : i = a 1
    · subst i
      simp [rectCells, hu.symm, hw, hx]
    simp [rectCells, hi, hj]
  simp only [flipCells, tail_mem_iff hx hy i]
  simp [rectCells, hx, hy]

private theorem tail_bits_after_head (A : Board r c) {n : ℕ} {a : ℕ → Fin r} {b : ℕ → Fin c}
    (hn : 2 ≤ n) (ha : Set.InjOn a (Set.Iio (n+1))) (hb : Set.InjOn b (Set.Iio (n+1)))
    (hbits : ∀ t < n+1, A (a t) (b t) = true ∧ A (a (t+1)) (b t) = false)
    (hchord : A (a 0) (b 1) = false) :
    let D := flipCells A (rectCells (a 0) (a 1) (b 0) (b 1))
    ∀ t < n, D (skipRow a t) (skipCol b t) = true ∧
      D (skipRow a (t+1)) (skipCol b t) = false := by
  intro D t ht
  have hx : b (t+1) ≠ b 0 := fun h =>
    Nat.succ_ne_zero t (hb (Nat.succ_lt_succ ht) (Nat.zero_lt_succ n) h)
  have h := hbits (t+1) (Nat.succ_lt_succ ht)
  cases t with
  | zero =>
    have hu : a 2 ≠ a 0 := fun h => Nat.succ_ne_zero 1 (ha (Nat.lt_succ_of_le hn) (Nat.zero_lt_succ n) h)
    have hv : a 2 ≠ a 1 := fun h => Nat.succ_ne_self 1 (ha (Nat.lt_succ_of_le hn) (Nat.succ_lt_succ ht) h)
    simp [D, flipCells, rectCells, skipRow, skipCol, hchord, hu, hv, h.2]
  | succ t =>
    have hy : b (t+2) ≠ b 1 := fun h =>
      Nat.succ_ne_zero t (Nat.succ.inj (hb (Nat.succ_lt_succ ht) (by simp; omega) h))
    simpa [D, flipCells, rectCells, skipRow, skipCol, hx, hy] using h

/-- A simple alternating cycle with k columns can be flipped in k-1 legal interchanges.
The chord at row 0 and column 1 participates twice, once in a rectangle and once in
the smaller cycle. Its initial bit decides which operation goes first. -/
theorem toggle_cycle (A : Board r c) (k : ℕ) (a : ℕ → Fin r) (b : ℕ → Fin c)
    (hk : 2 ≤ k) (ha : Set.InjOn a (Set.Iio k)) (hb : Set.InjOn b (Set.Iio k))
    (hclose : a k = a 0)
    (hbits : ∀ t < k, A (a t) (b t) = true ∧ A (a (t+1)) (b t) = false) :
    SwitchPath A (flipCells A (cycleCells k a b)) (k-1) := by
  induction k generalizing A a b with
  | zero => omega
  | succ n ih =>
    have hij : a 0 ≠ a 1 := fun h => Nat.zero_ne_one (ha (Nat.zero_lt_succ n) hk h)
    have hxy : b 0 ≠ b 1 := fun h => Nat.zero_ne_one (hb (Nat.zero_lt_succ n) hk h)
    obtain ⟨hix, hjx⟩ := hbits 0 (Nat.zero_lt_succ n)
    obtain ⟨hjy, hlast⟩ := hbits 1 hk
    by_cases hbase : n = 1
    · subst n
      rw [hclose] at hlast
      have hs : cycleCells 2 a b = rectCells (a 0) (a 1) (b 0) (b 1) := by
        ext p
        have hr : Finset.range 2 = {1, 0} := by
          rw [show 2 = 1+1 from rfl, Finset.range_add_one, Finset.range_one]
        change a 2 = a 0 at hclose
        simp [cycleCells, rectCells, hr, hclose]
        tauto
      rw [hs]
      exact .cons _ _ _ _ hij hxy hix hjx hjy hlast (.refl _)
    have hn : 2 ≤ n := by omega
    have hclosed : skipRow a n = skipRow a 0 := by
      cases n with
      | zero => omega
      | succ n => exact hclose
    have htail := fun D => ih D (skipRow a) (skipCol b) hn
      (inj_skipRow ha) (inj_skipCol hb) hclosed
    rw [← flip_head_tail A hn ha hb, show n+1-1 = n-1+1 by omega]
    cases hchord : A (a 0) (b 1) with
    | false =>
      exact .cons _ _ _ _ hij hxy hix hjx hjy hchord
        (htail _ (tail_bits_after_head A hn ha hb hbits hchord))
    | true =>
      have p := htail A (by
        rintro (_|t) ht
        · exact ⟨hchord, hlast⟩
        · exact hbits (t+2) (Nat.succ_lt_succ ht))
      rw [flipCells_comm]
      refine p.trans (.cons _ _ _ _ hij hxy ?_ ?_ ?_ ?_ (.refl _))
      · simpa only [flipCells, head_not_mem hb, ite_false] using hix
      · simpa only [flipCells, head_not_mem hb, ite_false] using hjx
      · have hv : a 1 ≠ a 2 := fun h => Nat.succ_ne_self 1 (ha hk (Nat.lt_succ_of_le hn) h).symm
        have hm : (a 1, b 1) ∉ cycleCells n (skipRow a) (skipCol b) := by
          change (a 1, skipCol b 0) ∉ _
          rw [mem_cycle_at (inj_skipCol hb) (a 1) 0 (by omega)]
          exact not_or_intro hij.symm hv
        simpa [flipCells, hm] using hjy
      · have hm : (a 0, b 1) ∈ cycleCells n (skipRow a) (skipCol b) :=
          mem_cycle_iff.mpr ⟨0, by omega, rfl, Or.inl rfl⟩
        simp [flipCells, hm, hchord]

end BipartiteFeedback
