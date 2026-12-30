module
public import Rainbow.Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Rainbow
open Classical Finset Real

noncomputable def curve (x : ℝ) (N d : ℕ) : ℝ := (1-8*x)/2 * (d:ℝ)^2 - N*(d:ℝ)

theorem increment {x : ℝ} (hu : x < 1/8) {N d L : ℕ} (hl : L ≤ d) :
    curve x N d - curve x N (d-L) ≤ (1-8*x)*d*L := by
  unfold curve
  rw [Nat.cast_sub hl]
  linarith [mul_nonneg (show 0 ≤ 1-8*x by linarith) (sq_nonneg (L:ℝ)),
    show 0 ≤ (N:ℝ)*L by positivity]

theorem shifted {x : ℝ} (hx : 0 < x) (hu : x < 1/8) :
    ∃ N : ℕ, ∀ d : ℕ, ∃ k, Lower d k ∧ curve x N d ≤ k := by
  obtain ⟨N,hN⟩ := large_cutoff hx
  refine ⟨N,?_⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have top : curve x N d ≤ (d:ℝ)^2/2 := by
      unfold curve
      linarith [mul_nonneg hx.le (sq_nonneg (d:ℝ)),show 0 ≤ (N:ℝ)*d by positivity]
    by_cases low : d ≤ N
    · refine ⟨d,linear d,?_⟩
      unfold curve
      have lo : (d:ℝ) ≤ N := by exact_mod_cast low
      linarith [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α:=ℝ) d),
        mul_nonneg hx.le (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ),Nat.cast_nonneg (α:=ℝ) d]
    obtain ⟨hd,large,big⟩ := hN d (by omega)
    have hd' : 65 ≤ (d:ℝ) := by exact_mod_cast hd
    have pos : 0 < (d:ℝ) := by linarith
    by_cases ex : ∃ t, Witness d t
    · have hk := minimal (by omega) ex
      refine ⟨_,hk,?_⟩
      obtain ⟨I,X,Y,fx,fy,E,R,P,cp,hc,hr,hp⟩ := Nat.find_spec ex
      rw [← cp] at hk ⊢
      by_contra! fail
      have ht : (P.card:ℝ)+1 ≤ (d:ℝ)*d := by nlinarith
      obtain ⟨j,hj,cj⟩ := quadratic d
      have lb := hj.2 E R P hc hr hp
      have lower : (d:ℝ)*d ≤ 64*P.card := by
        exact_mod_cast (show d*d ≤ 64*P.card by omega)
      have light : ∀ y, (R.filter (Hit E P {y})).card ≤ d := by
        intro y
        obtain ⟨m,hm,cm⟩ := ih (d-1) (by omega)
        have h := singleton_bound (by omega) hk hm hc hr hp y
        have hh : ((R.filter (Hit E P {y})).card:ℝ) + m ≤ P.card := by exact_mod_cast h
        have inc := increment (N := N) hu (show 1 ≤ d by omega)
        rw [Nat.cast_one] at inc
        exact_mod_cast (show ((R.filter (Hit E P {y})).card:ℝ) ≤ d by
          linarith [mul_pos hx pos])
      let L := ⌊x*d/1024⌋₊
      have hL : (L:ℝ) ≤ x*d/1024 := Nat.floor_le (by positivity)
      have hL' : x*d/1024 < (L:ℝ)+1 := Nat.lt_floor_add_one _
      have lpos : 0 < L := by exact_mod_cast (show 0 < (L:ℝ) by linarith)
      have le : L ≤ d := by exact_mod_cast (show (L:ℝ) ≤ d by nlinarith)
      obtain ⟨k,hk',ck⟩ := ih (d-L) (by omega)
      have gap : (P.card:ℝ)-k ≤ (1-8*x)*d*L := by linarith [increment (N:=N) hu le]
      have hbar := barrier hx pos (show x*d/2048 ≤ (L:ℝ) by linarith) big ht gap
      rw [show (P.card:ℝ)+1 = (R.card:ℝ) by exact_mod_cast hc.symm] at hbar
      have opt := optimum hk' le hc hr hp light hx (by positivity) hbar
      have gap' : (P.card:ℝ)-k ≤ (d:ℝ)*L := by
        linarith [show 0 ≤ x*d*(L:ℝ) by positivity]
      exact (slope hx hu pos lower hL (by linarith) gap').not_ge opt
    · refine ⟨d*d,⟨fun h => by simp [h],?_⟩,?_⟩
      · intro I X Y fx fy E R P hc hr hp
        exact False.elim (ex ⟨_,I,X,Y,fx,fy,E,R,P,rfl,hc,hr,hp⟩)
      · rw [Nat.cast_mul]; nlinarith

theorem eventually_quadratic : EventuallyQuadratic := by
  intro c hc hc'
  let x := (1-2*c)/16
  have hx : 0 < x := by unfold x; linarith
  have hu : x < 1/8 := by unfold x; linarith
  obtain ⟨N,hN⟩ := shifted hx hu
  obtain ⟨D,hD⟩ := exists_nat_gt ((N:ℝ)/(4*x))
  refine ⟨D,?_⟩
  intro d hd
  obtain ⟨k,hk,ck⟩ := hN d
  refine ⟨k,hk,le_trans ?_ ck⟩
  have hn : (N:ℝ) ≤ d*(4*x) :=
    ((div_lt_iff₀ (by positivity : 0 < 4*x)).mp
      (hD.trans_le (by exact_mod_cast hd : (D:ℝ) ≤ d))).le
  have h := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) d)
  unfold curve
  unfold x at *
  linarith

end Rainbow
