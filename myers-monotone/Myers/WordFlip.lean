module

public import Myers.WordJoin

@[expose] public section

/-! Complementing a permutation flips point ranks in 0..n-1
and insertion gaps in 0..n. The scan can have repeated letters, whereas
the test at a point requires that point to be distinct from its past. -/
namespace Myers.Word.Mirror

def pt (n x : ℕ) := n - 1 - x
def gap (n x : ℕ) := n - x
def Bounded (n : ℕ) (l : List ℕ) := ∀ x ∈ l, x < n

variable {n x y r : ℕ} {a q : List ℕ}

theorem Bounded.tail (h : Bounded n (x::a)) : Bounded n a :=
  fun _ hy => h _ (List.mem_cons_of_mem _ hy)

theorem Bounded.head (h : Bounded n (x::a)) : x < n := h x List.mem_cons_self

theorem Bounded.rev (h : Bounded n q) : Bounded n q.reverse :=
  fun _ hy => h _ (List.mem_reverse.mp hy)

theorem lt_pt (hx : x < n) (hy : y < n) : pt n x < pt n y ↔ y < x := by
  unfold pt
  omega

theorem low (hx : x < n) (ha : Bounded n a) :
    (a.map (pt n)).countP (· < pt n x) = a.countP (x < ·) := by
  rw [List.countP_map]
  exact List.countP_congr fun y hy => by simp [lt_pt (ha y hy) hx]

theorem high (hx : x < n) (ha : Bounded n a) :
    (a.map (pt n)).countP (pt n x < ·) = a.countP (· < x) := by
  rw [List.countP_map]
  exact List.countP_congr fun y hy => by simp [lt_pt hx (ha y hy)]

theorem at_gap (hr : r ≤ n) (hy : y < n) (ha : Bounded n a) :
    contribution (gap n r) (pt n y) (a.map (pt n)) = contribution r y a := by
  have he : pt n y < gap n r ↔ ¬ y < r := by unfold pt gap; omega
  simp only [contribution, he, low hy ha, high hy ha, ite_not]

theorem at_point (hx : x < n) (ha : Bounded n a) (h : x ∉ a) :
    triples (pt n x) (a.map (pt n)) = triples x a := by
  induction a with
  | nil => rfl
  | cons y a ih =>
    simp only [List.mem_cons, not_or] at h
    have he : x < y ↔ ¬y < x := by omega
    simp only [List.map_cons, triples, ih ha.tail h.2, contribution,
      lt_pt ha.head hx, he, low ha.head ha.tail, high ha.head ha.tail, ite_not]

theorem scores (f : ℕ → ℕ) (ha : Bounded n a) (hd : a.Nodup) :
    stats f (a.map (pt n)) = stats f a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.nodup_cons] at hd
    simp only [List.map_cons, stats, ih ha.tail hd.2, at_point ha.head ha.tail hd.1]

theorem scans (lo hi i m : ℕ) (hr : r ≤ n) (ha : Bounded n a) (hq : Bounded n q) :
    scan lo hi (gap n r) (a.map (pt n)) i m (q.map (pt n)) =
      (scan lo hi r a i m q).map (fun s => (s.1, gap n s.2)) := by
  induction q generalizing a i m with
  | nil => rfl
  | cons x q ih =>
    have hx : Bounded n (x::a) := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact hq.head
      · exact ha z h
    simp only [List.map_cons, scan, at_gap hr hq.head ha]
    have hh := ih (a := x::a) (i+1) (m+contribution r x a) hx hq.tail
    simp only [List.map_cons] at hh
    rw [hh]
    split <;> rfl

theorem scan_rank (lo hi i m : ℕ) {s : ℕ × ℕ} (hs : s ∈ scan lo hi r a i m q) : s.2 = r ∧ s.1 ≤ i + q.length := by
  induction q generalizing a i m with
  | nil => simp [scan] at hs
  | cons x q ih =>
    rw [scan] at hs
    dsimp at hs
    split at hs
    · rcases List.mem_cons.mp hs with rfl|h
      · simp
      · have := ih _ _ h
        rw [List.length_cons]
        omega
    · have := ih _ _ hs
      rw [List.length_cons]
      omega

theorem slot (lo hi : ℕ) {s : ℕ × ℕ} (hq : Bounded q.length q) (hs : s ∈ slots lo hi q) :
    s.1 ≤ q.length ∧ s.2 ≤ q.length ∧ (s.1,gap q.length s.2) ∈ slots lo hi (q.map (pt q.length)) := by
  obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨he,hs1⟩ := scan_rank lo hi 0 0 hs
  have hb : r ≤ q.length := Nat.le_of_lt_succ (List.mem_range.mp hr)
  refine ⟨by simpa using hs1, by omega, List.mem_flatMap.mpr ⟨gap q.length r,?_,?_⟩⟩
  · simp [gap]
  · have hm := scans lo hi 0 0 hb (a := []) (by simp [Bounded]) hq
    rw [List.map_nil] at hm
    rw [hm]
    exact List.mem_map_of_mem hs

end Myers.Word.Mirror
