module

public import Alspach.BMFrame

@[expose] public section

/-!
# BMDT: difference triples (Bryant-Maenhaut 2004, Section 2, used in Lemmas 3.5-3.7)

A difference triple `{a, b, a + b}` with `2(a + b) < n` gives the `n` triangles
`(x, x + a, x + a + b)`, `x ∈ ℤ_n`, which decompose `⟨{a, b, a + b}⟩_n` (`dt_decomp`).
A list of triples with pairwise disjoint difference sets decomposes the circulant on their union
(`dts_decomp`); with a pair `{s, t}` handled by `Alspach.bfm` it gives triangles and two Hamilton
cycles (`dt_pair`).
-/

namespace Alspach
namespace BMDT

open Finset BMT BMF

/-- The triangles `(x, x + a, x + a + b)`, `x < n`. -/
def dtL (n a b : ℕ) : List (ℕ × ℕ × ℕ) := (List.range n).map (fun x => (x, x + a, x + a + b))

/-- The difference set `{a, b, a + b}`. -/
def tset (p : ℕ × ℕ) : Finset ℕ := {p.1, p.2, p.1 + p.2}

/-- The union of the difference sets of a list of triples. -/
def dset : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | p :: T => tset p ∪ dset T

/-- All triangles of a list of triples. -/
def dtsL (n : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | p :: T => dtL n p.1 p.2 ++ dtsL n T

/-- A usable triple for `ℤ_n`. -/
def tgood (n : ℕ) (p : ℕ × ℕ) : Prop := 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ 2 * (p.1 + p.2) < n

variable {n : ℕ} [NeZero n]

theorem dt_tok {a b x : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 2 * (a + b) < n) (hx : x < n) :
    tok n (x, x + a, x + a + b) := by
  dsimp only [tok, cg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem card_tset {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    (tset (a, b)).card = 3 :=
  Finset.card_eq_three.2 ⟨a, b, a + b, hab, by omega, by omega, rfl⟩

theorem mem_tset {p : ℕ × ℕ} {s : ℕ} (hs : s ∈ tset p) : s = p.1 ∨ s = p.2 ∨ s = p.1 + p.2 := by
  simpa [tset] using hs

set_option maxHeartbeats 4000000 in
/-- **Difference triple.** `⟨{a, b, a + b}⟩_n` decomposes into the `n` triangles
`(x, x + a, x + a + b)`. -/
theorem dt_decomp {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (hn : 2 * (a + b) < n) :
    IsDecomp (circulant n (tset (a, b))) (tris n (dtL n a b)) := by
  have hok : ∀ t ∈ dtL n a b, tok n t := by
    intro t ht
    simp only [dtL, List.mem_map, List.mem_range] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    exact dt_tok ha hb hn hx
  apply decomp_of_nodup (tris_cycles hok)
  · refine tris_sub (fun t ht => ?_)
    simp only [dtL, List.mem_map, List.mem_range] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    dsimp only
    refine ⟨edge_mod (s := a) (by simp [tset]) ha (by omega) (by omega),
      edge_mod (s := b) (by simp [tset]) hb (by omega) (by omega),
      edge_mod (s := a + b) (by simp [tset]) (by omega) (by omega) (by omega)⟩
  · refine tris_nodup hok (pw_range (fun x y hxy hy => ?_))
    dsimp only [tdisj, nd, cg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rw [tris_sum, card_circulant, card_tset ha hb hab]
    · simp only [dtL, List.length_map, List.length_range]; omega
    · intro s hs
      rcases mem_tset hs with rfl | rfl | rfl <;> (try simp only) <;> omega

theorem mem_dset {T : List (ℕ × ℕ)} {s : ℕ} (hs : s ∈ dset T) : ∃ p ∈ T, s ∈ tset p := by
  induction T with
  | nil => simp [dset] at hs
  | cons p T ih =>
    simp only [dset, Finset.mem_union] at hs
    rcases hs with hs | hs
    · exact ⟨p, List.mem_cons_self, hs⟩
    · obtain ⟨q, hq, hs⟩ := ih hs
      exact ⟨q, List.mem_cons_of_mem _ hq, hs⟩

theorem dset_bound {T : List (ℕ × ℕ)} (hT : ∀ p ∈ T, tgood n p) :
    ∀ s ∈ dset T, 1 ≤ s ∧ 2 * s ≤ n := by
  intro s hs
  obtain ⟨p, hp, hs⟩ := mem_dset hs
  obtain ⟨h1, h2, -, h4⟩ := hT p hp
  rcases mem_tset hs with rfl | rfl | rfl <;> omega

theorem tris_append (L M : List (ℕ × ℕ × ℕ)) : tris n (L ++ M) = tris n L ++ tris n M := by
  simp [tris]

/-- Triples with pairwise disjoint difference sets decompose `⟨⋃ {a, b, a + b}⟩_n` into
`n` triangles each. -/
theorem dts_decomp {T : List (ℕ × ℕ)} (hT : ∀ p ∈ T, tgood n p)
    (hd : T.Pairwise (fun p q => Disjoint (tset p) (tset q))) :
    IsDecomp (circulant n (dset T)) (tris n (dtsL n T)) := by
  induction T with
  | nil => simpa [dset, dtsL, tris] using (isDecomp_nil : IsDecomp (∅ : Finset (Sym2 (ZMod n))) [])
  | cons p T ih =>
    rw [List.pairwise_cons] at hd
    have hp := hT p List.mem_cons_self
    have hT' : ∀ q ∈ T, tgood n q := fun q hq => hT q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2, h3, h4⟩ := hp
    simp only [dset, dtsL]
    rw [tris_append, circulant_union]
    refine (dt_decomp h1 h2 h3 h4).append (ih hT' hd.2) (disjoint_circulant ?_ ?_ (dset_bound hT'))
    · rw [Finset.disjoint_left]
      intro s hs hs'
      obtain ⟨q, hq, hs'⟩ := mem_dset hs'
      exact Finset.disjoint_left.1 (hd.1 q hq) hs hs'
    · intro s hs
      rcases mem_tset hs with rfl | rfl | rfl <;> (try simp only) <;> omega

theorem len_dtsL (T : List (ℕ × ℕ)) : (dtsL n T).length = n * T.length := by
  induction T with
  | nil => simp [dtsL]
  | cons p T ih => simp [dtsL, dtL, ih]; ring

/-- Triples plus a pair `{s, t}` (two Hamilton cycles by `Alspach.bfm`). -/
theorem dt_pair {T : List (ℕ × ℕ)} (hT : ∀ p ∈ T, tgood n p)
    (hd : T.Pairwise (fun p q => Disjoint (tset p) (tset q))) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s ≠ t) (hs2 : 2 * s < n) (ht2 : 2 * t < n) (hg : Nat.gcd (Nat.gcd s t) n = 1)
    (hsep : Disjoint (dset T) {s, t}) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n (dset T ∪ {s, t})) (ts ++ [H1, H2]) ∧ ts.length = n * T.length ∧
      (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  obtain ⟨H1, H2, hH, h1, h2⟩ := bfm (n := n) hs ht hst hs2 ht2 hg
  refine ⟨tris n (dtsL n T), H1, H2, ?_, by rw [tris_length, len_dtsL], tris_len3 _, h1, h2⟩
  rw [circulant_union]
  refine (dts_decomp hT hd).append hH (disjoint_circulant hsep (dset_bound hT) ?_)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> omega

end BMDT
end Alspach
