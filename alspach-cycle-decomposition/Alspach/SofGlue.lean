module

public import Alspach.SofG

@[expose] public section

/-!
# SOF: the exception-aware glue of V §6.1 (arXiv:1204.3709), stated once for every strip

The base lemmas of V §6.1 hold for every list except a few: Lemma 58 (`S = {1,2,3,4,6}`) excludes
a set `E` of counts, Lemma 64 (`S = {1,2,3,4,5,7}`) excludes `J_2 → 4³`, Lemma 76
(`S = {1,…,8}`) excludes `(3⁸)`. Here the exception is a predicate `Ok m ν₃ ν₄ ν₅` on the strip
length `m` and the counts of the list: `BaseX P σ Ok m` is the base lemma at `m` for the lists it
allows. (`Ok m a b c := ¬ Ex a b c` gives Lemma 58; `Ok m a b c := m = 2 → 1 ≤ a` gives Lemma 64,
both by definition.) Every glue step then asks for the rest `M - X` to be allowed at `n - x`.

* `stepBaseX`: the inductive step of a base lemma with exceptions;
* `WinIn k lo hi`, `HasWinP`: the `k`-cycle lies on `{lo, …, hi-1}` (Lemma 59: `{0, …, 12}`,
  Lemma 65: `{0, …, 9}`, Lemma 77: `{n, …, n+9}`); `HasWinP.long` when `hi ≤ lo + n`;
* `glueWinL`: table entry `J_x → X, k` on the LEFT, base lemma on the right (window unchanged);
* `glueWinR`: base lemma on the left, table entry on the RIGHT (window shifted by `n - x`;
  V Lemma 77);
* `glueStarX`: base lemma, then `J_x → X, k∗` on the right;
* `splice_starK`, `stepStarK`: `J_{n-y} → X, j∗` spliced with `J⁺_y → Y, y⁺∗`.
-/

namespace Alspach.JFW.SofGlue

open Alspach.JFW Alspach.JFW.Sof3 Alspach.JFW.SofM Alspach.JFW.SofG

/-- A base lemma at `m` with exceptions: `J_m → Y` for every allowed `Y` (`Ok m ν₃ ν₄ ν₅`). -/
abbrev BaseX (P : Shape) (σ : ℕ) (Ok : ℕ → ℕ → ℕ → ℕ → Prop) (m : ℕ) : Prop :=
  ∀ Y : List ℕ, Small Y → Y.sum = σ * m → Ok m (Y.count 3) (Y.count 4) (Y.count 5) →
    HasDecomp P m Y

/-- The counts of the remainder after splitting off `rep a b c`. -/
theorem count_split {M Y : List ℕ} {a b c : ℕ} (hY : M.Perm (rep a b c ++ Y)) :
    Y.count 3 = M.count 3 - a ∧ Y.count 4 = M.count 4 - b ∧ Y.count 5 = M.count 5 - c := by
  rw [hY.count_eq 3, hY.count_eq 4, hY.count_eq 5]
  refine ⟨?_, ?_, ?_⟩ <;> simp [rep, List.count_append, List.count_replicate] <;> omega

/-- The step of a base lemma with exceptions: split off `J_y → rep a b c`; the rest is allowed. -/
theorem stepBaseX {P : Shape} {σ : ℕ} {Ok : ℕ → ℕ → ℕ → ℕ → Prop} {n y a b c : ℕ} {M : List ℕ}
    (ih : ∀ m < n, BaseX P σ Ok m)
    (hb : HasDecomp P y (rep a b c)) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hM : Small M) (hs : M.sum = 3 * a + 4 * b + 5 * c + σ * (n - y))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5)
    (hx : Ok (n - y) (M.count 3 - a) (M.count 4 - b) (M.count 5 - c)) : HasDecomp P n M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  obtain ⟨c3, c4, c5⟩ := count_split hY
  have hrest := ih (n - y) (by omega) Y hYs (by omega) (by rw [c3, c4, c5]; exact hx)
  have h := hrest.concat hb
  rw [show n - y + y = n by omega] at h
  exact h.perm (List.perm_append_comm.trans hY.symm)

/-! ## The `k`-cycle on `{lo, …, hi-1}` -/

/-- The cycle has length `k` and lies on `{lo, …, hi-1}`. -/
def WinIn (k lo hi : ℕ) (c : List ℕ) : Prop := c.length = k ∧ ∀ v ∈ c, lo ≤ v ∧ v < hi

instance (k lo hi : ℕ) (c : List ℕ) : Decidable (WinIn k lo hi c) := by
  unfold WinIn; infer_instance

theorem WinIn.shift {k lo hi y : ℕ} {c : List ℕ} (h : WinIn k lo hi c) :
    WinIn k (y + lo) (y + hi) (c.map (fun v => y + v)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [h1], fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
  have := h2 u hu; omega

/-- `J_n → M, k` with the `k`-cycle first and on `{lo, …, hi-1}`. -/
def HasWinP (P : Shape) (n k lo hi : ℕ) (M : List ℕ) : Prop :=
  ∃ C rest, IsDecomp (edges P n) (C :: rest) ∧ WinIn k lo hi C ∧ (rest.map List.length).Perm M

theorem HasWinP.long {P : Shape} {n k lo hi : ℕ} {M : List ℕ} (h : HasWinP P n k lo hi M)
    (hn : hi ≤ lo + n) : HasLongP P n k M := by
  obtain ⟨C, rest, h1, ⟨hl, hv⟩, h3⟩ := h
  exact ⟨C, rest, h1, hl, fun i _ hi' hin => by
    have := hv _ hi'; have := hv _ hin; omega, h3⟩

/-- Left placement: a table entry `J_x → X, k` (window `{lo..hi-1}`), then `J_{n-x} → M - X` from
the base lemma shifted by `x`. The window does not move. -/
theorem glueWinL {P : Shape} {σ : ℕ} {Ok : ℕ → ℕ → ℕ → ℕ → Prop} {x k lo hi a b c n : ℕ}
    {cs : List (List ℕ)} {M : List ℕ} (base : BaseX P σ Ok (n - x))
    (hdec : IsDecomp (edges P x) cs) (hside : WinIn k lo hi (cs.headD []))
    (hlen : (cs.tail.map List.length).Perm (rep a b c)) (hne : cs ≠ []) (hxn : x ≤ n)
    (hM : Small M) (hs : M.sum = 3 * a + 4 * b + 5 * c + σ * (n - x))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5)
    (hx : Ok (n - x) (M.count 3 - a) (M.count 4 - b) (M.count 5 - c)) :
    HasWinP P n k lo hi M := by
  obtain ⟨C, rest, rfl⟩ : ∃ C rest, cs = C :: rest := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons C rest => exact ⟨C, rest, rfl⟩
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  obtain ⟨c3, c4, c5⟩ := count_split hY
  obtain ⟨ds, hds, hdl⟩ := base Y hYs (by omega) (by rw [c3, c4, c5]; exact hx)
  obtain ⟨h, -⟩ := Alspach.JFW.concat hdec hds
  rw [show x + (n - x) = n by omega] at h
  refine ⟨C, rest ++ ds.map (List.map (fun v => x + v)), h, hside, ?_⟩
  rw [List.map_append, map_length_map]
  exact (hlen.append hdl).trans hY.symm

/-- The base lemma's `J_{n-x} → M - X`, then the table entry `J_x → X` shifted by `n - x`, its
first cycle `C` put first. Shared by the right placements `glueWinR` and `glueStarX`. -/
theorem glueRight {P : Shape} {σ : ℕ} {Ok : ℕ → ℕ → ℕ → ℕ → Prop} {x a b c n : ℕ}
    {C : List ℕ} {rest : List (List ℕ)} {M : List ℕ} (base : BaseX P σ Ok (n - x))
    (hdec : IsDecomp (edges P x) (C :: rest))
    (hlen : (rest.map List.length).Perm (rep a b c)) (hxn : x ≤ n)
    (hM : Small M) (hs : M.sum = 3 * a + 4 * b + 5 * c + σ * (n - x))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5)
    (hx : Ok (n - x) (M.count 3 - a) (M.count 4 - b) (M.count 5 - c)) :
    ∃ rest', IsDecomp (edges P n) (C.map (fun v => n - x + v) :: rest') ∧
      (rest'.map List.length).Perm M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  obtain ⟨c3, c4, c5⟩ := count_split hY
  obtain ⟨ds, hds, hdl⟩ := base Y hYs (by omega) (by rw [c3, c4, c5]; exact hx)
  obtain ⟨h, -⟩ := Alspach.JFW.concat hds hdec
  rw [show n - x + x = n by omega] at h
  refine ⟨ds ++ rest.map (List.map (fun v => n - x + v)), isDecomp_perm h ?_, ?_⟩
  · rw [List.map_cons]; exact List.perm_middle
  · rw [List.map_append, map_length_map]
    exact (hdl.append hlen).trans (List.perm_append_comm.trans hY.symm)

/-- Right placement (V Lemma 77): `J_{n-x} → M - X` from the base lemma, then a table entry
`J_x → X, k` (window `{lo..hi-1}`) shifted by `n - x`; the window moves to
`{n-x+lo, …, n-x+hi-1}`. -/
theorem glueWinR {P : Shape} {σ : ℕ} {Ok : ℕ → ℕ → ℕ → ℕ → Prop} {x k lo hi a b c n : ℕ}
    {cs : List (List ℕ)} {M : List ℕ} (base : BaseX P σ Ok (n - x))
    (hdec : IsDecomp (edges P x) cs) (hside : WinIn k lo hi (cs.headD []))
    (hlen : (cs.tail.map List.length).Perm (rep a b c)) (hne : cs ≠ []) (hxn : x ≤ n)
    (hM : Small M) (hs : M.sum = 3 * a + 4 * b + 5 * c + σ * (n - x))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5)
    (hx : Ok (n - x) (M.count 3 - a) (M.count 4 - b) (M.count 5 - c)) :
    HasWinP P n k (n - x + lo) (n - x + hi) M := by
  obtain ⟨C, rest, rfl⟩ : ∃ C rest, cs = C :: rest := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons C rest => exact ⟨C, rest, rfl⟩
  obtain ⟨rest', h1, h2⟩ := glueRight base hdec hlen hxn hM hs h3 h4 h5 hx
  exact ⟨_, rest', h1, hside.shift, h2⟩

/-- `J_{n-x} → M - X` from the base lemma, then a table entry `J_x → X, k∗` shifted by `n - x`. -/
theorem glueStarX {P : Shape} {σ : ℕ} {Ok : ℕ → ℕ → ℕ → ℕ → Prop} {x k a b c n : ℕ}
    {cs : List (List ℕ)} {M : List ℕ} (base : BaseX P σ Ok (n - x))
    (hdec : IsDecomp (edges P x) cs) (hside : StarM P x k (cs.headD []))
    (hlen : (cs.tail.map List.length).Perm (rep a b c)) (hne : cs ≠ []) (hxn : x ≤ n)
    (hM : Small M) (hs : M.sum = 3 * a + 4 * b + 5 * c + σ * (n - x))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5)
    (hx : Ok (n - x) (M.count 3 - a) (M.count 4 - b) (M.count 5 - c)) : HasStarP P n k M := by
  obtain ⟨C, rest, rfl⟩ : ∃ C rest, cs = C :: rest := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons C rest => exact ⟨C, rest, rfl⟩
  obtain ⟨rest', h1, h2⟩ := glueRight base hdec hlen hxn hM hs h3 h4 h5 hx
  have hsh := starM_shift (y := n - x) hside
  rw [show n - x + x = n by omega] at hsh
  exact ⟨_, rest', h1, hsh, h2⟩

/-! ## The general `k∗` splice -/

theorem splice_starK {P : Shape} {x y k : ℕ} {X Y : List ℕ} {ds : List (List ℕ)}
    {qs : List ((ℕ × ℕ) × List ℕ)} (hX : HasStarP P x k X) (hP : IsPlusDecompM P y ds qs)
    (hs : PlusStarM P y qs) (hl : (ds.map List.length).Perm Y) :
    HasStarP P (x + y) (k + y) (X ++ Y) := by
  obtain ⟨C, rest, hC, hk, hr⟩ := hX
  obtain ⟨C', h1, h2⟩ := splice_starM hC hk hP hs
  exact ⟨C', _, h1, h2, by rw [List.map_append, map_length_map]; exact hr.append hl⟩

/-- `J_{n-y} → X, j∗` (from `lem`) spliced with `J⁺_y → Y, y⁺∗` gives `J_n → M, (j+y)∗`. -/
theorem stepStarK {P : Shape} {σ n k j y a b c : ℕ} {M : List ℕ} {ds : List (List ℕ)}
    {qs : List ((ℕ × ℕ) × List ℕ)}
    (lem : ∀ Y : List ℕ, Small Y → Y.sum + j = σ * (n - y) → HasStarP P (n - y) j Y)
    (hP : IsPlusDecompM P y ds qs) (hps : PlusStarM P y qs)
    (hl : (ds.map List.length).Perm (rep a b c)) (hjk : j + y = k) (hyn : y ≤ n)
    (hM : Small M) (hs : M.sum + j = 3 * a + 4 * b + 5 * c + σ * (n - y))
    (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5) : HasStarP P n k M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  have hX := lem Y hYs (by omega)
  have h := splice_starK hX hP hps hl
  rw [show n - y + y = n by omega, hjk] at h
  obtain ⟨C, rest, e1, e2, e3⟩ := h
  exact ⟨C, rest, e1, e2, e3.trans (List.perm_append_comm.trans hY.symm)⟩

end Alspach.JFW.SofGlue
