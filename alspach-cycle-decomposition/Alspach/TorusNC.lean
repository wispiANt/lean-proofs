module

public import Alspach.BM42C

@[expose] public section

/-!
# `C_s × C_3` into two Hamilton cycles when `3 ∣ s` (BM Lemma 2.2, `r = 3`, non-cyclic case)

For `3 ∣ s` the colour `(x + i) mod 3` of a vertex `(x, i) ∈ ZMod s × ZMod 3` is well defined,
and both unit steps `(1, 0)` (right) and `(0, 1)` (up) raise it by one.
* `pR`: from colour `0` step right, otherwise up. After `n` steps it is at
  `((n + 2) / 3, n - (n + 2) / 3)`.
* `pU`: from colour `0` step up, otherwise right: `(n - (n + 2) / 3, (n + 2) / 3)`.
At every vertex the two cycles leave in different directions, so they share no edge; each visits
all `3s` vertices (`s` odd for `pU`), so by counting they decompose the torus.
All proofs are index arithmetic (`omega` on `n / 3`, `n % 3`); nothing is enumerated.
-/

namespace Alspach
namespace TorusNC

open Finset BM42

variable {s : ℕ} [NeZero s]

/-! ## Closed walks given by a function on `ℕ` -/

theorem cycleEdges_range {V : Type*} [DecidableEq V] (f : ℕ → V) {N : ℕ} (hf : f N = f 0) :
    cycleEdges ((List.range N).map f) = (List.range N).map (fun n => s(f n, f (n + 1))) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < N := by simpa using h2
    rw [getElem_cycleEdges]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [succ_mod_eq hi]
    split_ifs with h
    · rw [h, hf]
    · rfl

/-! ## The two walks -/

/-- Right from colour `0`, up otherwise. -/
def pR (s : ℕ) (n : ℕ) : TV s :=
  ((((n + 2) / 3 : ℕ) : ZMod s), (((n - (n + 2) / 3 : ℕ)) : ZMod 3))

/-- Up from colour `0`, right otherwise. -/
def pU (s : ℕ) (n : ℕ) : TV s :=
  ((((n - (n + 2) / 3 : ℕ)) : ZMod s), (((n + 2) / 3 : ℕ) : ZMod 3))

/-- The step of `pR` after `n` moves. -/
def dR (s : ℕ) (n : ℕ) : TV s := if n % 3 = 0 then (1, 0) else (0, 1)

/-- The step of `pU` after `n` moves. -/
def dU (s : ℕ) (n : ℕ) : TV s := if n % 3 = 0 then (0, 1) else (1, 0)

theorem pR_succ (n : ℕ) : pR s (n + 1) = pR s n + dR s n := by
  unfold pR dR
  split_ifs with h
  · rw [show (n + 1 + 2) / 3 = (n + 2) / 3 + 1 by omega,
      show n + 1 - ((n + 2) / 3 + 1) = n - (n + 2) / 3 by omega]
    refine Prod.ext ?_ ?_
    · show _ = _ + 1; push_cast; rfl
    · show _ = _ + 0; rw [add_zero]
  · rw [show (n + 1 + 2) / 3 = (n + 2) / 3 by omega,
      show n + 1 - (n + 2) / 3 = n - (n + 2) / 3 + 1 by omega]
    refine Prod.ext ?_ ?_
    · show _ = _ + 0; rw [add_zero]
    · show _ = _ + 1; push_cast; rfl

theorem pU_succ (n : ℕ) : pU s (n + 1) = pU s n + dU s n := by
  unfold pU dU
  split_ifs with h
  · rw [show (n + 1 + 2) / 3 = (n + 2) / 3 + 1 by omega,
      show n + 1 - ((n + 2) / 3 + 1) = n - (n + 2) / 3 by omega]
    refine Prod.ext ?_ ?_
    · show _ = _ + 0; rw [add_zero]
    · show _ = _ + 1; push_cast; rfl
  · rw [show (n + 1 + 2) / 3 = (n + 2) / 3 by omega,
      show n + 1 - (n + 2) / 3 = n - (n + 2) / 3 + 1 by omega]
    refine Prod.ext ?_ ?_
    · show _ = _ + 1; push_cast; rfl
    · show _ = _ + 0; rw [add_zero]

theorem cast_eq_zero {m k : ℕ} [NeZero m] (h : m ∣ k) : ((k : ℕ) : ZMod m) = 0 :=
  (CharP.cast_eq_zero_iff (ZMod m) m k).2 h

theorem pR_wrap (h3 : 3 ∣ s) : pR s (3 * s) = pR s 0 := by
  unfold pR
  rw [show (3 * s + 2) / 3 = s by omega, show 3 * s - s = 2 * s by omega]
  refine Prod.ext ?_ ?_
  · show ((s : ℕ) : ZMod s) = (((0 + 2) / 3 : ℕ) : ZMod s)
    rw [cast_eq_zero (dvd_refl s), show (0 + 2) / 3 = 0 by norm_num, Nat.cast_zero]
  · show ((2 * s : ℕ) : ZMod 3) = ((0 - (0 + 2) / 3 : ℕ) : ZMod 3)
    rw [cast_eq_zero (Dvd.dvd.mul_left h3 2), show 0 - (0 + 2) / 3 = 0 by norm_num, Nat.cast_zero]

theorem pU_wrap (h3 : 3 ∣ s) : pU s (3 * s) = pU s 0 := by
  unfold pU
  rw [show (3 * s + 2) / 3 = s by omega, show 3 * s - s = 2 * s by omega]
  refine Prod.ext ?_ ?_
  · show ((2 * s : ℕ) : ZMod s) = ((0 - (0 + 2) / 3 : ℕ) : ZMod s)
    rw [cast_eq_zero (Dvd.intro_left 2 rfl), show 0 - (0 + 2) / 3 = 0 by norm_num, Nat.cast_zero]
  · show ((s : ℕ) : ZMod 3) = (((0 + 2) / 3 : ℕ) : ZMod 3)
    rw [cast_eq_zero h3, show (0 + 2) / 3 = 0 by norm_num, Nat.cast_zero]

/-! ## Index arithmetic -/

theorem mod_cases {x : ℕ} (h : x < 2 * s) : x % s = x ∨ (s ≤ x ∧ x % s = x - s) := by
  by_cases hx : x < s
  · exact Or.inl (Nat.mod_eq_of_lt hx)
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem natCast_eq {m a b : ℕ} [NeZero m] (h : ((a : ℕ) : ZMod m) = ((b : ℕ) : ZMod m)) :
    a % m = b % m :=
  (ZMod.natCast_eq_natCast_iff' a b m).1 h

theorem pR_inj (h3 : s % 3 = 0) {n m : ℕ} (hn : n < 3 * s) (hm : m < 3 * s)
    (h : pR s n = pR s m) : n = m := by
  have h1 := natCast_eq (congrArg Prod.fst h)
  have h2 := natCast_eq (congrArg Prod.snd h)
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  rcases mod_cases (s := s) (x := (n + 2) / 3) (by omega) with e1 | ⟨_, e1⟩ <;>
  rcases mod_cases (s := s) (x := (m + 2) / 3) (by omega) with e2 | ⟨_, e2⟩ <;>
  rw [e1, e2] at h1 <;> omega

theorem pU_inj (h2s : s % 2 = 1) (h3 : s % 3 = 0) {n m : ℕ} (hn : n < 3 * s) (hm : m < 3 * s)
    (h : pU s n = pU s m) : n = m := by
  have h1 := natCast_eq (congrArg Prod.fst h)
  have h2 := natCast_eq (congrArg Prod.snd h)
  rcases mod_cases (s := s) (x := n - (n + 2) / 3) (by omega) with e1 | ⟨_, e1⟩ <;>
  rcases mod_cases (s := s) (x := m - (m + 2) / 3) (by omega) with e2 | ⟨_, e2⟩ <;>
  rw [e1, e2] at h1 <;> omega

/-- A vertex visited by both walks has the same colour in both: `n ≡ m (mod 3)`. -/
theorem pR_eq_pU (h3 : s % 3 = 0) {n m : ℕ} (h : pR s n = pU s m) : n % 3 = m % 3 := by
  have h1 := congrArg (· % 3) (natCast_eq (congrArg Prod.fst h))
  have h2 := natCast_eq (congrArg Prod.snd h)
  simp only [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h3)] at h1
  omega

/-! ## Edges -/

theorem dR_cases (n : ℕ) : dR s n = (1, 0) ∨ dR s n = (0, 1) := by
  unfold dR; split_ifs <;> simp

theorem dU_cases (n : ℕ) : dU s n = (1, 0) ∨ dU s n = (0, 1) := by
  unfold dU; split_ifs <;> simp

theorem step_mem (u d : TV s) (hd : d = (1, 0) ∨ d = (0, 1)) : s(u, u + d) ∈ torus s := by
  rcases hd with rfl | rfl
  · have e : u + (1, 0) = (u.1 + 1, u.2) := Prod.ext rfl (add_zero _)
    rw [e]; exact hor_mem u.1 u.2
  · have e : u + (0, 1) = (u.1, u.2 + 1) := Prod.ext (add_zero _) rfl
    rw [e]; exact ver_mem u.1 u.2

theorem two_ne_zero' (hs3 : 3 ≤ s) : (2 : ZMod s) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod s) = 0 := by rw [Nat.cast_ofNat]; exact h
  have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff (ZMod s) s 2).1 h')
  omega

/-- Two unit steps give the same edge only from the same tail in the same direction. -/
theorem step_inj (hs3 : 3 ≤ s) {u v d e : TV s} (hd : d = (1, 0) ∨ d = (0, 1))
    (he : e = (1, 0) ∨ e = (0, 1)) (h : s(u, u + d) = s(v, v + e)) : u = v ∧ d = e := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; exact ⟨rfl, add_left_cancel h2⟩
  · exfalso
    have h0 : e + d = 0 := by
      have : v + (e + d) = v + 0 := by rw [← add_assoc, ← h1, h2, add_zero]
      exact add_left_cancel this
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl
    · exact two_ne_zero' hs3 (by
        have := congrArg Prod.fst h0
        simpa [one_add_one_eq_two] using this)
    all_goals
      have hh := congrArg Prod.snd h0
      simp only [Prod.snd_add, Prod.snd_zero] at hh
      revert hh
      decide

/-! ## The decomposition -/

/-- The first Hamilton cycle. -/
def H1 (s : ℕ) [NeZero s] : List (TV s) := (List.range (3 * s)).map (pR s)

/-- The second Hamilton cycle. -/
def H2 (s : ℕ) [NeZero s] : List (TV s) := (List.range (3 * s)).map (pU s)

theorem edges_H1 (h3 : 3 ∣ s) :
    cycleEdges (H1 s) = (List.range (3 * s)).map (fun n => s(pR s n, pR s n + dR s n)) := by
  unfold H1
  rw [cycleEdges_range _ (pR_wrap h3)]
  simp only [pR_succ]

theorem edges_H2 (h3 : 3 ∣ s) :
    cycleEdges (H2 s) = (List.range (3 * s)).map (fun n => s(pU s n, pU s n + dU s n)) := by
  unfold H2
  rw [cycleEdges_range _ (pU_wrap h3)]
  simp only [pU_succ]

theorem cyc_H1 (hs3 : 3 ≤ s) (h3 : s % 3 = 0) : IsCycleList (H1 s) := by
  refine isCycleList_iff.2 ⟨?_, by simp only [H1, List.length_map, List.length_range]; omega⟩
  exact List.Nodup.map_on (fun n hn m hm h => pR_inj h3 (List.mem_range.1 hn)
    (List.mem_range.1 hm) h) List.nodup_range

theorem cyc_H2 (hs : s % 2 = 1) (hs3 : 3 ≤ s) (h3 : s % 3 = 0) : IsCycleList (H2 s) := by
  refine isCycleList_iff.2 ⟨?_, by simp only [H2, List.length_map, List.length_range]; omega⟩
  exact List.Nodup.map_on (fun n hn m hm h => pU_inj hs h3 (List.mem_range.1 hn)
    (List.mem_range.1 hm) h) List.nodup_range

/-- **BM Lemma 2.2, `r = 3`, `3 ∣ s`**: `C_s × C_3` decomposes into two Hamilton cycles. -/
theorem torusHam_three_dvd (hs : s % 2 = 1) (hs3 : 3 ≤ s) (h3 : s % 3 = 0) : TorusHam s := by
  have hd : 3 ∣ s := Nat.dvd_of_mod_eq_zero h3
  have c1 := cyc_H1 hs3 h3
  have c2 := cyc_H2 hs hs3 h3
  have hE : edgesOf [H1 s, H2 s] = cycleEdges (H1 s) ++ cycleEdges (H2 s) := by
    rw [edgesOf_cons, edgesOf_cons, edgesOf_nil, List.append_nil]
  have hdis : ∀ a ∈ cycleEdges (H1 s), ∀ b ∈ cycleEdges (H2 s), a ≠ b := by
    intro a ha b hb hab
    rw [edges_H1 hd] at ha
    rw [edges_H2 hd] at hb
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hb
    obtain ⟨hv, hdir⟩ := step_inj hs3 (dR_cases n) (dU_cases m) hab
    have hr := pR_eq_pU h3 hv
    unfold dR dU at hdir
    rw [hr] at hdir
    split_ifs at hdir
    all_goals
      have hh := congrArg Prod.snd hdir
      simp only [Prod.snd_add, Prod.snd_zero] at hh
      revert hh
      decide
  have hnd : (edgesOf [H1 s, H2 s]).Nodup := by
    rw [hE, List.nodup_append]
    refine ⟨nodup_cycleEdges c1, nodup_cycleEdges c2, ?_⟩
    exact hdis
  have hsub : ∀ e ∈ edgesOf [H1 s, H2 s], e ∈ torus s := by
    intro e he
    rw [hE, List.mem_append] at he
    rcases he with he | he
    · rw [edges_H1 hd] at he
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 he
      exact step_mem _ _ (dR_cases n)
    · rw [edges_H2 hd] at he
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 he
      exact step_mem _ _ (dU_cases n)
  have hlen : (edgesOf [H1 s, H2 s]).length = s * 3 + s * 3 := by
    rw [hE, List.length_append, length_cycleEdges, length_cycleEdges]
    simp only [H1, H2, List.length_map, List.length_range]; ring
  have heq : (edgesOf [H1 s, H2 s]).toFinset = torus s := by
    refine Finset.eq_of_subset_of_card_le (fun e he => hsub e (List.mem_toFinset.1 he)) ?_
    rw [List.toFinset_card_of_nodup hnd, hlen]
    exact BM42C.card_torus_le
  refine ⟨H1 s, H2 s, by simp only [H1, List.length_map, List.length_range],
    by simp only [H2, List.length_map, List.length_range], ⟨⟨?_, hnd, hsub⟩, ?_⟩⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1
    · exact c2
  · intro e he
    rw [← heq] at he
    exact List.mem_toFinset.1 he

end TorusNC
end Alspach
