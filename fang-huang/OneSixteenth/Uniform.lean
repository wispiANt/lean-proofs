module
public import OneSixteenth.Uniform.Gap
public import OneSixteenth.CertLate
public import OneSixteenth.Uniform.Rows

@[expose] public section


/-! # The uniform comparison for `n ≥ 60`

`uniform_good_lt`: for `60 ≤ n < 300`, `3 ≤ t ≤ n-4` and `(n,t)` in neither `leftover` nor
`leftover2`, `Base n w`, `FarAlt n w` and the family facts give `Good n t w`. The rows are kernel
checks of explicit dual solutions (Rows/R*.lean). `uniform_good` extends this to every `n ≥ 60`
given `UTail` for `n ≥ 300`. `utail_lt` proves `UTail` from the rows for `60 ≤ n < 500`, and
Uniform/Final.lean adds the analytic bound for `n ≥ 500`. Koegler's sign bound gives the row
`w₁ + 3τ/16 ≤ 4`. -/
namespace FangHuang
open Finset

theorem leftoverCopy_eq : leftoverCopy = leftover := by decide

theorem lk_mem (L : List (ℕ × List ℕ)) (n t : ℕ) (h : t ∈ lk L n) : ∃ ts, (n, ts) ∈ L ∧ t ∈ ts := by
  unfold lk at h
  cases hf : L.find? (fun e => e.1 == n) with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.map_some, Option.getD_some] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    exact ⟨e.2, by rw [← hp]; exact hm, h⟩

theorem not_mem_exAt (n t : ℕ) (hL : ∀ ts, (n, ts) ∈ leftover → t ∉ ts)
    (hL2 : ∀ ts, (n, ts) ∈ leftover2 → t ∉ ts) : t ∉ exAt n := by
  intro h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨ts, h1, h2⟩ := lk_mem _ _ _ h
    rw [leftoverCopy_eq] at h1
    exact hL ts h1 h2
  · obtain ⟨ts, h1, h2⟩ := lk_mem _ _ _ h
    exact hL2 ts h1 h2

/-- The dual solution needed beyond the kernel rows. -/
def UTail (n t : ℕ) : Prop :=
  Nonempty (UDual n (xv (n-2) (t-1)) (yv (n-2) (t-1)) (KK (n-2) (t-1) 2) (Zv (n-2) (t-1))
    (35/1000) (398/100))

theorem utail_lt (n t : ℕ) (h1 : 60 ≤ n) (h2 : n < 500) (h3 : 3 ≤ t) (h4 : t + 4 ≤ n)
    (hL : ∀ ts, (n, ts) ∈ leftover → t ∉ ts) (hL2 : ∀ ts, (n, ts) ∈ leftover2 → t ∉ ts) :
    UTail n t := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  unfold UTail
  rw [show N+2-2 = N by omega]
  exact Fast.finite_dual N t h1 h2 h3 h4 (not_mem_exAt _ _ hL hL2)

/-- **Uniform comparison**, `n ≥ 60`, given `UTail` from `n = 300` on. -/
theorem uniform_good (n t : ℕ) (hn : 60 ≤ n) (h3 : 3 ≤ t) (h4 : t + 4 ≤ n)
    (hL : ∀ ts, (n, ts) ∈ leftover → t ∉ ts) (hL2 : ∀ ts, (n, ts) ∈ leftover2 → t ∉ ts)
    (w : ℕ → ℝ) (hw : Base n w) (ha : FarAlt n w)
    (hτ0 : 0 ≤ ∑ j ∈ range (n+1), (-1:ℝ)^j * w j)
    (hτ1 : ∑ j ∈ range (n+1), (-1:ℝ)^j * w j ≤ 1)
    (hpad : w 1 + 3/16 * ∑ j ∈ range (n+1), (-1:ℝ)^j * w j ≤ 4)
    (htop : (n:ℝ) * w n ≤ w 1)
    (htail : 300 ≤ n → UTail n t) : Good n t w := by
  have hu : UTail n t := by
    rcases lt_or_ge n 300 with h | h
    · exact utail_lt n t hn (by omega) h3 h4 hL hL2
    · exact htail h
  obtain ⟨d⟩ := hu
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, t = q+1 := ⟨t-1, by omega⟩
  rw [show N+2-2 = N by omega, show q+1-1 = q by omega] at d
  obtain ⟨hmax, hgap⟩ := farAlt_rows ha
  exact uniform_compare N q (by omega) (by omega) (by omega) w hw (35/1000) (398/100) hτ0 hτ1 hpad
    hmax (by linarith) (by push_cast at htop; linarith) d

/-- **Uniform comparison** for `60 ≤ n < 300`, unconditional. -/
theorem uniform_good_lt (n t : ℕ) (hn : 60 ≤ n) (h300 : n < 300) (h3 : 3 ≤ t) (h4 : t + 4 ≤ n)
    (hL : ∀ ts, (n, ts) ∈ leftover → t ∉ ts) (hL2 : ∀ ts, (n, ts) ∈ leftover2 → t ∉ ts)
    (w : ℕ → ℝ) (hw : Base n w) (ha : FarAlt n w)
    (hτ0 : 0 ≤ ∑ j ∈ range (n+1), (-1:ℝ)^j * w j)
    (hτ1 : ∑ j ∈ range (n+1), (-1:ℝ)^j * w j ≤ 1)
    (hpad : w 1 + 3/16 * ∑ j ∈ range (n+1), (-1:ℝ)^j * w j ≤ 4)
    (htop : (n:ℝ) * w n ≤ w 1) : Good n t w :=
  uniform_good n t hn h3 h4 hL hL2 w hw ha hτ0 hτ1 hpad htop (fun h => absurd h (by omega))

end FangHuang
