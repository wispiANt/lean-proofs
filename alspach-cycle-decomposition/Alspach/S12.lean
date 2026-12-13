module

public import Alspach.Circulant

@[expose] public section

namespace Alspach

variable {n : ℕ} [NeZero n]

-- Label distance-one edges by their source, and distance-two edges by their midpoint.
private def edge (n : ℕ) (t d : ℕ) : Sym2 (ZMod n) :=
  let a := (t : ZMod n) - (if d = 1 then 0 else 1)
  s(a, a + (d : ZMod n))

private theorem cast_in_interval {a b lo : ℕ} (ha : lo ≤ a) (hb : lo ≤ b)
    (ha' : a < lo + n) (hb' : b < lo + n) (h : (a : ZMod n) = b) : a = b := by
  have hh : ((a - lo : ℕ) : ZMod n) = ((b - lo : ℕ) : ZMod n) := by
    rw [Nat.cast_sub ha, Nat.cast_sub hb, h]
  have := eq_of_natCast_eq (n := n) (by omega) (by omega) hh
  omega

private theorem edge_key (hn : 5 ≤ n) {a b d f : ℕ}
    (ha : 0 < a) (ha' : a ≤ n) (hb : 0 < b) (hb' : b ≤ n)
    (hd : d = 1 ∨ d = 2) (hf : f = 1 ∨ f = 2)
    (h : edge n a d = edge n b f) : a = b ∧ d = f := by
  have hd' : 1 ≤ d ∧ 2 * d < n := by omega
  have hf' : 1 ≤ f ∧ 2 * f < n := by omega
  have hdf : d = f := diff_unique ⟨hd'.1, hd'.2.le⟩ ⟨hf'.1, hf'.2.le⟩ h
  subst f
  unfold edge at h
  rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h₁, h₂⟩
  · exact ⟨cast_in_interval (n := n) (a := a) (b := b) (lo := 1) ha hb (by omega) (by omega)
      (by linear_combination h), rfl⟩
  · have hz : ((2 * d : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
      push_cast
      linear_combination h₂ - h₁
    rw [ZMod.natCast_eq_natCast_iff', Nat.zero_mod, Nat.mod_eq_of_lt hd'.2] at hz
    omega

private theorem edge_mem (hn : 5 ≤ n) {t d : ℕ} (hd : d = 1 ∨ d = 2) :
    edge n t d ∈ circulant n {1, 2} := by
  have hne : (d : ZMod n) ≠ 0 := by
    intro h
    have hh := eq_of_natCast_eq (n := n) (s := d) (t := 0) (by omega) (by omega) (by simpa using h)
    omega
  unfold edge
  apply mk_mem_circulant.2
  exact ⟨fun h => hne (by linear_combination -h), d, by simpa using hd, Or.inl rfl⟩

-- Each block owns distance labels in (x, x+m]. The two colors partition these labels.
private def block (ham : Bool) (x m : ℕ) (e : Sym2 (ZMod n)) : Prop :=
  ∃ t d : ℕ, x < t ∧ t ≤ x + m ∧ (d = 1 ∨ d = 2) ∧
    (ham = false ↔ if d = 1 then t = x + 1 ∨ t = x + m - 1
                    else x + 2 ≤ t ∧ t ≤ x + m - 1) ∧ e = edge n t d

private theorem block_mem (hn : 5 ≤ n) {ham : Bool} {x m : ℕ} {e : Sym2 (ZMod n)}
    (h : block ham x m e) : e ∈ circulant n {1, 2} := by
  obtain ⟨t, d, _, _, hd, _, rfl⟩ := h
  exact edge_mem hn hd

private theorem block_separate (hn : 5 ≤ n) {h₁ h₂ : Bool} {x m y k : ℕ}
    (hx : x + m ≤ n) (hy : y + k ≤ n)
    (hs : x + m ≤ y ∨ y + k ≤ x ∨ (x = y ∧ m = k ∧ h₁ ≠ h₂))
    {e : Sym2 (ZMod n)} (ha : block h₁ x m e) (hb : block h₂ y k e) : False := by
  obtain ⟨a, d, ha, ha', hd, hc, rfl⟩ := ha
  obtain ⟨b, f, hb, hb', hf, hc', he⟩ := hb
  obtain ⟨rfl, rfl⟩ := edge_key hn (by omega) (by omega) (by omega) (by omega) hd hf he
  rcases hs with h | h | ⟨rfl, rfl, h⟩
  · omega
  · omega
  · cases h₁ <;> cases h₂ <;> simp_all

omit [NeZero n] in
private theorem edge_one (t : ℕ) :
    edge n t 1 = s((t : ZMod n), (t : ZMod n) + 1) := by simp [edge]

omit [NeZero n] in
private theorem edge_two (t : ℕ) :
    edge n t 2 = s((t : ZMod n) - 1, (t : ZMod n) + 1) := by
  simp only [edge, Nat.reduceEqDiff, ite_false, Nat.cast_ofNat]
  congr 1
  ring

omit [NeZero n] in
private theorem block_one {ham : Bool} {x m t : ℕ} (h₀ : x < t) (h₁ : t ≤ x+m)
    (h : ham = false ↔ t = x+1 ∨ t = x+m-1) :
    block (n := n) ham x m s((t : ZMod n), (t : ZMod n) + 1) :=
  ⟨t, 1, h₀, h₁, Or.inl rfl, by simpa using h, (edge_one t).symm⟩

omit [NeZero n] in
private theorem block_two {ham : Bool} {x m t : ℕ} (h₀ : x < t) (h₁ : t ≤ x+m)
    (h : ham = false ↔ x+2 ≤ t ∧ t ≤ x+m-1) :
    block (n := n) ham x m s((t : ZMod n) - 1, (t : ZMod n) + 1) :=
  ⟨t, 2, h₀, h₁, Or.inr rfl, by simpa using h, (edge_two t).symm⟩

-- Bryant's X_i, with all vertex labels shifted by one.
private def zig (m i : ℕ) : ℕ :=
  if i < (m+1)/2 then 2*i else 2*(m-1-i)+1

private def small (n x m : ℕ) : List (ZMod n) :=
  List.ofFn fun i : Fin m => ((x + 1 + zig m i : ℕ) : ZMod n)

private theorem zig_lt {m i : ℕ} (hi : i < m) : zig m i < m := by
  unfold zig
  split <;> omega

omit [NeZero n] in
private theorem small_len (x m : ℕ) : (small n x m).length = m := by simp [small]

private theorem small_cycle {x m : ℕ} (hm : 3 ≤ m) (hx : x + m ≤ n) :
    IsCycleList (small n x m) := by
  refine ⟨?_, by simpa [small_len]⟩
  unfold small
  apply List.nodup_ofFn.mpr
  intro i j h
  apply Fin.ext
  have hi := zig_lt i.isLt
  have hj := zig_lt j.isLt
  have hh := cast_in_interval (lo := 1) (by omega) (by omega) (by omega) (by omega) h
  change (i : ℕ) = (j : ℕ)
  unfold zig at hh
  split at hh <;> split at hh <;> omega

omit [NeZero n] in
private theorem small_get {x m i : ℕ} (hi : i < (small n x m).length) :
    (small n x m)[i] = ((x+1+zig m i : ℕ) : ZMod n) := by
  exact List.getElem_ofFn (f := fun j : Fin m => ((x+1+zig m j : ℕ) : ZMod n)) hi

omit [NeZero n] in
private theorem small_edges {x m : ℕ} (hm : 3 ≤ m) {e : Sym2 (ZMod n)}
    (he : e ∈ cycleEdges (small n x m)) : block false x m e := by
  obtain ⟨i, hi, rfl⟩ := mem_cycleEdges.1 he
  simp only [small_get]
  simp only [small_len] at hi ⊢
  by_cases hlast : i + 1 = m
  · have hmod : (i+1)%m = 0 := by rw [hlast, Nat.mod_self]
    have hz : zig m i = 1 := by unfold zig; split <;> omega
    have hz' : zig m 0 = 0 := by unfold zig; split <;> omega
    rw [hmod, hz, hz']
    rw [Nat.add_zero, Sym2.eq_swap]
    have hb := block_one (n := n) (ham := false) (x := x) (m := m) (t := x+1)
      (by omega) (by omega) (by simp)
    convert hb using 2
    push_cast
    ring
  · have hnxt : i+1 < m := by omega
    rw [Nat.mod_eq_of_lt hnxt]
    unfold zig
    split <;> split
    · let t := x+2+2*i
      have h₁ : x+1+2*i = t-1 := by dsimp [t]; omega
      have h₂ : x+1+2*(i+1) = t+1 := by dsimp [t]; omega
      rw [h₁, h₂]
      have hb := block_two (n := n) (ham := false) (x := x) (m := m) (t := t)
        (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [t]; simp; omega)
      simpa only [Nat.cast_sub (show 1 ≤ t by dsimp [t]; omega), Nat.cast_add, Nat.cast_one]
        using hb
    · let t := x+m-1
      have hp : (x+1+2*i = t ∧ x+1+(2*(m-1-(i+1))+1) = t+1) ∨
          (x+1+2*i = t+1 ∧ x+1+(2*(m-1-(i+1))+1) = t) := by dsimp [t]; omega
      have hb := block_one (n := n) (ham := false) (x := x) (m := m) (t := t)
        (by dsimp [t]; omega) (by dsimp [t]; omega) (by simp [t])
      rcases hp with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
      · simpa only [ha,hb',Nat.cast_add,Nat.cast_one] using hb
      · rw [ha,hb',Sym2.eq_swap,Nat.cast_add,Nat.cast_one]; exact hb
    · omega
    · let t := x+1+2*(m-1-i)
      have h₁ : x+1+(2*(m-1-i)+1) = t+1 := by dsimp [t]; omega
      have h₂ : x+1+(2*(m-1-(i+1))+1) = t-1 := by dsimp [t]; omega
      rw [h₁, h₂, Sym2.eq_swap]
      have hb := block_two (n := n) (ham := false) (x := x) (m := m) (t := t)
        (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [t]; simp; omega)
      simpa only [Nat.cast_sub (show 1 ≤ t by dsimp [t]; omega), Nat.cast_add, Nat.cast_one]
        using hb

private def walk {α : Type*} (a : α) : List α → List (Sym2 α)
  | [] => []
  | b :: l => s(a, b) :: walk b l

private theorem last_append {α : Type*} (a : α) (l r : List α) :
    (l ++ r).getLastD a = r.getLastD (l.getLastD a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simpa only [List.cons_append, List.getLastD_cons] using ih b

private theorem walk_append {α : Type*} (a : α) (l r : List α) :
    walk a (l ++ r) = walk a l ++ walk (l.getLastD a) r := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [List.cons_append, walk, walk, List.getLastD_cons, ih]; rfl

private theorem walk_zip_close {α : Type*} (a z : α) (l : List α) :
    walk a (l ++ [z]) = ((a :: l).zip (l ++ [z])).map (fun p => s(p.1, p.2)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [walk, ih]

private theorem cycle_mem_walk {α : Type*} [DecidableEq α] {a : α} {l : List α}
    (hl : l.getLastD a = a) {e : Sym2 α} (he : e ∈ cycleEdges l) : e ∈ walk a l := by
  cases l with
  | nil => simp [cycleEdges] at he
  | cons b l =>
    rw [List.getLastD_cons] at hl
    have hrot : (b :: l).rotate 1 = l ++ [b] := by
      rw [List.rotate_eq_drop_append_take (by simp)]
      simp
    rw [cycleEdges, hrot, ← walk_zip_close, walk_append, hl] at he
    simpa [walk, or_comm] using he

-- Follow the complementary Hamilton cycle, cutting the walk at each block boundary.
private def segment (x m : ℕ) : List ℕ :=
  List.range' (x+2) (m-2) ++ [x+m+1, x+m]

private theorem segment_perm {x m : ℕ} (hm : 3 ≤ m) :
    (segment x m).Perm (List.range' (x+2) m) := by
  have hr : List.range' (x+2) m = List.range' (x+2) (m-2) ++ [x+m, x+m+1] := by
    calc
      _ = List.range' (x+2) ((m-2)+2) := by congr 1; omega
      _ = _ := by
        rw [← List.range'_append]
        simp [List.range'_succ, show x + 2 + (m - 2) = x + m by omega]
  rw [hr]
  exact List.Perm.append_left _ (List.Perm.swap _ _ [])

private theorem last_range (a k : ℕ) :
    (List.range' (a+1) k).getLastD a = a+k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [List.range'_succ, List.getLastD_cons, ih]; omega

omit [NeZero n] in
private theorem walk_range {x m a k : ℕ} (ha : x+2 ≤ a) (hk : a+k ≤ x+m-1)
    {e : Sym2 (ZMod n)}
    (he : e ∈ walk (a : ZMod n) ((List.range' (a+1) k).map (fun t : ℕ => (t : ZMod n)))) :
    block true x m e := by
  induction k generalizing a with
  | zero => simp [walk] at he
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, walk, List.mem_cons] at he
    rcases he with rfl | he
    · rw [Nat.cast_add, Nat.cast_one]
      exact block_one (by omega) (by omega) (by simp; omega)
    · exact ih (a := a+1) (by omega) (by omega) he

omit [NeZero n] in
private theorem segment_edges {x m : ℕ} (hm : 3 ≤ m) {e : Sym2 (ZMod n)}
    (he : e ∈ walk (x : ZMod n) ((segment x m).map (fun t : ℕ => (t : ZMod n)))) :
    block true x m e := by
  have hlen : m-2 = (m-3)+1 := by omega
  have hlast : x+2+(m-3) = x+m-1 := by omega
  unfold segment at he
  rw [hlen, List.range'_succ, List.cons_append, List.map_cons, walk, List.mem_cons] at he
  rcases he with rfl | he
  · have h := block_two (n := n) (ham := true) (x := x) (m := m) (t := x+1)
      (by omega) (by omega) (by simp)
    convert h using 2 <;> push_cast <;> ring
  · rw [List.map_append, walk_append, List.getLastD_map, last_range, hlast,
      List.mem_append] at he
    rcases he with he | he
    · exact walk_range (by omega) (by omega) he
    · simp only [List.map_cons, List.map_nil, walk, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · have h := block_two (n := n) (ham := true) (x := x) (m := m) (t := x+m)
          (by omega) (by omega) (by simp; omega)
        rw [Nat.cast_sub (by omega : 1 ≤ x+m), Nat.cast_add, Nat.cast_one]
        simpa only [Nat.cast_add, Nat.cast_one] using h
      · rw [Sym2.eq_swap]
        simpa only [Nat.cast_add, Nat.cast_one] using
          (block_one (n := n) (ham := true) (x := x) (m := m) (t := x+m)
            (by omega) (by omega) (by simp; omega))

private def blocks (x : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | m :: ms => (x,m) :: blocks (x+m) ms

private theorem block_bounds {x : ℕ} {ms : List ℕ} {p : ℕ × ℕ}
    (hp : p ∈ blocks x ms) : x ≤ p.1 ∧ p.1+p.2 ≤ x+ms.sum := by
  induction ms generalizing x with
  | nil => simp [blocks] at hp
  | cons m ms ih =>
    simp only [blocks, List.mem_cons, List.sum_cons] at hp ⊢
    rcases hp with rfl | hp
    · simp
    · obtain ⟨h₁, h₂⟩ := ih hp
      omega

private theorem blocks_order (x : ℕ) (ms : List ℕ) :
    (blocks x ms).Pairwise (fun p q => p.1+p.2 ≤ q.1) := by
  induction ms generalizing x with
  | nil => simp [blocks]
  | cons m ms ih =>
    rw [blocks, List.pairwise_cons]
    exact ⟨fun _ hq => (block_bounds hq).1, ih _⟩

private def route (x : ℕ) (ms : List ℕ) : List ℕ :=
  (blocks x ms).flatMap fun p => segment p.1 p.2

private theorem route_perm {ms : List ℕ} (hs : ∀ m ∈ ms, 3 ≤ m) (x : ℕ) :
    (route x ms).Perm (List.range' (x+2) ms.sum) := by
  induction ms generalizing x with
  | nil => simp [route, blocks]
  | cons m ms ih =>
    have hh := hs m (by simp)
    have ht : ∀ k ∈ ms, 3 ≤ k := fun k hk => hs k (List.mem_cons_of_mem _ hk)
    change (segment x m ++ route (x+m) ms).Perm (List.range' (x+2) (m+ms.sum))
    rw [← List.range'_append, show x+2+1*m = x+m+2 by omega]
    exact (segment_perm hh).append (ih ht _)

private theorem route_last (x : ℕ) (ms : List ℕ) :
    (route x ms).getLastD x = x+ms.sum := by
  induction ms generalizing x with
  | nil => simp [route, blocks]
  | cons m ms ih =>
    change (segment x m ++ route (x+m) ms).getLastD x = x+(m+ms.sum)
    rw [last_append, show (segment x m).getLastD x = x+m by simp [segment], ih]
    omega

omit [NeZero n] in
private theorem route_edges {x : ℕ} {ms : List ℕ} (hs : ∀ m ∈ ms, 3 ≤ m) {e : Sym2 (ZMod n)}
    (he : e ∈ walk (x : ZMod n) ((route x ms).map (fun t : ℕ => (t : ZMod n)))) :
    ∃ p ∈ blocks x ms, block true p.1 p.2 e := by
  induction ms generalizing x with
  | nil => simp [route, blocks, walk] at he
  | cons m ms ih =>
    change e ∈ walk (x : ZMod n) ((segment x m ++ route (x+m) ms).map _) at he
    rw [List.map_append, walk_append, List.getLastD_map,
      show (segment x m).getLastD x = x+m by simp [segment], List.mem_append] at he
    rcases he with he | he
    · exact ⟨(x,m), by simp [blocks], segment_edges (hs _ (by simp)) he⟩
    · obtain ⟨p, hp, hp'⟩ := ih (fun k hk => hs k (List.mem_cons_of_mem _ hk)) he
      exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩

private theorem compare_blocks {x : ℕ} {ms : List ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ blocks x ms) (hq : q ∈ blocks x ms) :
    p.1+p.2 ≤ q.1 ∨ q.1+q.2 ≤ p.1 ∨ p = q := by
  induction ms generalizing x with
  | nil => simp [blocks] at hp
  | cons m ms ih =>
    simp only [blocks, List.mem_cons] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (block_bounds hq).1
    · exact Or.inr (Or.inl (block_bounds hp).1)
    · exact ih hp hq

private theorem block_sizes {x : ℕ} {ms : List ℕ} {p : ℕ × ℕ}
    (hp : p ∈ blocks x ms) : p.2 ∈ ms := by
  induction ms generalizing x with
  | nil => simp [blocks] at hp
  | cons m ms ih =>
    simp only [blocks, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · exact Or.inl rfl
    · exact Or.inr (ih hp)

omit [NeZero n] in
omit [NeZero n] in
private theorem small_lengths (x : ℕ) (ms : List ℕ) :
    ((blocks x ms).map (fun p => small n p.1 p.2)).map List.length = ms := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    change (small n x m).length :: _ = m :: ms
    rw [small_len, ih]

/-- Bryant–Horsley–Pettersson, arXiv:1204.3709, p. 6, Lemma 8:
if `n ≥ 5`, `M = (m₁, …, mₜ, n)`, `3 ≤ mᵢ ≤ n`, and `∑ M = 2n`,
then `⟨{1,2}⟩ₙ` has an `(M)`-decomposition.
The construction is Bryant (2004), Lemma 2.3, p. 149. -/
theorem circulant_one_two_decomp (hn : 5 ≤ n) (ms : List ℕ)
    (hm : ∀ m ∈ ms, 3 ≤ m ∧ m ≤ n) (hsum : (ms ++ [n]).sum = 2*n) :
    ∃ cs, IsDecomp (circulant n {1, 2}) cs ∧ cs.map List.length = ms ++ [n] := by
  have hsum' : ms.sum = n := by simp [List.sum_append] at hsum; omega
  have hmin : ∀ m ∈ ms, 3 ≤ m := fun m h => (hm m h).1
  let B := blocks 0 ms
  let X : List (List (ZMod n)) := B.map (fun p => small n p.1 p.2)
  let H : List (ZMod n) := (route 0 ms).map (fun t : ℕ => (t : ZMod n))
  have hB : ∀ p ∈ B, p.1+p.2 ≤ n := by
    intro p hp
    have := (block_bounds hp).2
    omega
  have hX : ∀ p ∈ B, IsCycleList (small n p.1 p.2) :=
    fun p hp => small_cycle (hmin _ (block_sizes hp)) (hB p hp)
  have hXe : ∀ p ∈ B, ∀ e ∈ cycleEdges (small n p.1 p.2), block false p.1 p.2 e :=
    fun _ hp _ he => small_edges (hmin _ (block_sizes hp)) he
  have hp : (route 0 ms).Perm (List.range' 2 n) := by
    simpa [hsum'] using route_perm hmin 0
  have hHlen : H.length = n := by simpa [H] using hp.length_eq
  have hH : IsCycleList H := by
    refine ⟨?_, by simpa [hHlen] using (show 3 ≤ n by omega)⟩
    apply List.Nodup.map_on _ ((List.nodup_range' 1).perm hp.symm)
    intro a ha b hb hab
    obtain ⟨i, hi, ha⟩ := List.mem_range'.1 (hp.mem_iff.1 ha)
    obtain ⟨j, hj, hb⟩ := List.mem_range'.1 (hp.mem_iff.1 hb)
    exact cast_in_interval (lo := 2) (by omega) (by omega) (by omega) (by omega) hab
  have hHe : ∀ e ∈ cycleEdges H, ∃ p ∈ B, block true p.1 p.2 e := by
    intro e he
    have hl' : H.getLastD ((0 : ℕ) : ZMod n) = 0 := by
      dsimp only [H]
      rw [List.getLastD_map, route_last, Nat.zero_add, hsum', ZMod.natCast_self]
    have hl : H.getLastD (0 : ZMod n) = 0 := by simpa only [Nat.cast_zero] using hl'
    apply route_edges (x := 0) hmin
    simpa only [Nat.cast_zero] using cycle_mem_walk hl he
  have hdX : (edgesOf X).Nodup := by
    change ((B.map _).flatMap cycleEdges).Nodup
    rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun p h => nodup_cycleEdges (hX p h), ?_⟩
    have horder := blocks_order 0 ms
    have hb' : B.Pairwise (fun p q => p ∈ B ∧ q ∈ B ∧ p.1+p.2 ≤ q.1) := by
      exact List.pairwise_iff_getElem.2 (fun i j hi hj hij =>
        ⟨List.getElem_mem hi, List.getElem_mem hj, List.pairwise_iff_getElem.1 horder i j hi hj hij⟩)
    apply hb'.imp
    intro p q hh e hep heq
    exact block_separate hn (hB p hh.1) (hB q hh.2.1) (Or.inl hh.2.2)
      (hXe p hh.1 e hep) (hXe q hh.2.1 e heq)
  have hXe' : ∀ e ∈ edgesOf X, ∃ p ∈ B, block false p.1 p.2 e := by
    intro e he
    obtain ⟨c, hc, he⟩ := mem_edgesOf.1 he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact ⟨p, hp, hXe p hp e he⟩
  have hXH : ∀ e ∈ edgesOf X, e ∉ cycleEdges H := by
    intro e hx hh
    obtain ⟨p, hp, hx⟩ := hXe' e hx
    obtain ⟨q, hq, hh⟩ := hHe e hh
    apply block_separate hn (hB p hp) (hB q hq) _ hx hh
    rcases compare_blocks hp hq with h | h | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨rfl,rfl,by decide⟩)
  have hel : edgesOf (X ++ [H]) = edgesOf X ++ cycleEdges H := by simp [edgesOf]
  have hpack : IsPacking (circulant n {1, 2}) (X ++ [H]) := by
    constructor
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
        exact hX p hp
      · simpa using (List.mem_singleton.1 hc ▸ hH)
    · rw [hel, List.nodup_append]
      refine ⟨hdX, nodup_cycleEdges hH, ?_⟩
      intro a ha b hb hab
      subst b
      exact hXH a ha hb
    · intro e he
      rw [hel, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨_, _, h⟩ := hXe' e he
        exact block_mem hn h
      · obtain ⟨_, _, h⟩ := hHe e he
        exact block_mem hn h
  have hlengths : (X ++ [H]).map List.length = ms ++ [n] := by
    rw [List.map_append, small_lengths 0 ms]
    simp [hHlen]
  have hcard : (circulant n {1, 2}).card = 2*n := by
    rw [card_circulant]
    · simp; omega
    · intro d hd
      simp at hd
      omega
  have hc := hpack.sum_add_card_leave
  rw [hlengths, hsum, hcard] at hc
  have hz : (leave (circulant n {1, 2}) (X ++ [H])).card = 0 := by omega
  exact ⟨X ++ [H], isDecomp_iff_leave_eq_empty.2 ⟨hpack, Finset.card_eq_zero.1 hz⟩, hlengths⟩

end Alspach
