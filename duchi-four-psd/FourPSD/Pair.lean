module

public import FourPSD.PairDef
public import FourPSD.Forms

@[expose] public section

namespace Four.Cert

variable {ι : Type} {V : Type} [AddCommGroup V] [Module ℝ V]
variable (f : ℕ → ℝ) {b : ι → ι → Expr}

theorem diff_good (hb : Good (fun i j => ev f (b i j))) (a : ι) :
    Good (fun i j => ev f (diff b a i j)) := by
  obtain ⟨W, wa, wm, B, v, sym, pos, eq⟩ := hb
  refine ⟨W, wa, wm, B, fun i => v i - v a, sym, pos, ?_⟩
  intro i j
  simp only [diff, map_sub, LinearMap.sub_apply, eq, ev_add, ev_sub]
  ring

variable (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : ι → V)
    (sym : ∀ x y, B x y = B y x) (eq : ∀ i j, B (v i) (v j) = ev f (b i j))

include sym eq in
private theorem offDiag_ev (i : ι) (r : List ℤ) (xs : List ι) :
    ev f (offDiag b i r xs) = 2 * B (v i) (lin r (xs.map v)) := by
  induction r generalizing xs with
  | nil => simp [offDiag, lin]
  | cons t r ih =>
    cases xs with
    | nil => simp [offDiag, lin]
    | cons j xs =>
      simp only [offDiag, ev_add, ev_mul, ih, List.map_cons, lin, map_add, map_smul,
        smul_eq_mul, ← eq, sym (v j) (v i)]
      ring

include sym eq in
private theorem pair_ev (m : Tri) (xs : List ι) :
    ev f (pair m b xs) = val B m (xs.map v) := by
  induction m generalizing xs with
  | nil => simp [pair, val]
  | cons row ss ih =>
    cases row with
    | nil => simp [pair, val]
    | cons t r =>
      cases xs with
      | nil => simp [pair, val]
      | cons i xs =>
        simp only [pair, ev_add, ev_mul, ih, offDiag_ev f B v sym eq,
          List.map_cons, val, eq]

theorem pair_nn {n : ℕ} {m : Tri} (hc : check n 1 m) {b : ι → ι → Expr}
    (hb : Good (fun i j => ev f (b i j))) (xs : List ι) (hl : xs.length = n) :
    0 ≤ ev f (pair m b xs) := by
  obtain ⟨W, wa, wm, T, w, hs, hp, he⟩ := hb
  rw [pair_ev f T w hs he]
  exact sound T hs hp n 1 m (xs.map w) (by decide) hc (by simpa using hl)

end Four.Cert
