module

public import FH.Mean
public import FH.Order

@[expose] public section

noncomputable section
namespace FH
open Matrix Finset Real
open scoped Matrix
set_option maxHeartbeats 1800000
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (A B : ι → PD n) (s t w : ℝ) {k : ℕ}

def spectrumList (D : ι → PD n) := fun j : n × ι => (D j.2).ev j.1
def target := (total A).sandwich (total B) ((1-t)*w/2) (t*w)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma upper {m : Type} [Fintype m] (D : PD n) {X : Matrix n m ℂ}
    (h : k ≤ Fintype.card n) (e : X * Xᴴ = D.val) :
    Bound k X (exp (logs D.ev k / 2)) := by
  rw [logs,prefix_map _ h]
  exact volume (E := D.basis) (by rw [Iso,conjTranspose_conjTranspose,D.coiso])
    D.ev D.positive (size _ h) (best _ h) (e.trans D.spectral.symm)

omit [Nonempty ι] in
lemma block_upper (h : k ≤ Fintype.card (n × ι)) :
    Bound k (blockDiagonal (Z A B s t)) (exp (logs (spectrumList (C A B s t)) k / 2)) := by
  let D := C A B s t
  let E := blockDiagonal fun i => (D i).basis
  have e : Iso Eᴴ := by
    rw [Iso,conjTranspose_conjTranspose,mul_eq_one_comm]
    exact block_iso fun i => (D i).iso
  rw [logs,prefix_map _ h]
  apply volume e _ (fun i => (D i.2).positive i.1) (size _ h) (best _ h)
  rw [block_square]
  have g := congrArg blockDiagonal (funext fun i => (D i).spectral.symm)
  simpa only [blockDiagonal_mul,blockDiagonal_diagonal,blockDiagonal_conjTranspose,E,
    spectrumList,D] using g

omit [DecidableEq n] [DecidableEq ι] in
lemma card_le : Fintype.card n ≤ Fintype.card (n × ι) := by
  rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_right _ Fintype.card_pos

omit [DecidableEq ι] in
lemma sandwich_bound (h : k ≤ Fintype.card n) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Bound k ((total B).pow (t*w/2*v) * (total A).pow ((1-t)*w/2*v))
      (exp (logs (target A B t w).ev k / 2 * v)) := by
  let R := (total B).pow (t*w/2) * (total A).pow ((1-t)*w/2)
  have e : Rᴴ * R = (target A B t w).val := by
    unfold R
    rw [conjTranspose_mul,PD.herm,PD.herm,Matrix.mul_assoc,
      ← Matrix.mul_assoc ((total B).pow _),PD.plus,add_halves,← Matrix.mul_assoc]
    rfl
  have g := (upper (target A B t w) (X := Rᴴ) h (by rwa [conjTranspose_conjTranspose])).adj
  rw [conjTranspose_conjTranspose] at g
  have q := (Bound.one (n := n) (k := k)).sandwich (total B) (total A) (t*w/2)
    ((1-t)*w/2) (by rw [Matrix.mul_one]; exact g) hv
  rwa [Matrix.mul_one,Real.one_rpow,one_mul,← Real.exp_mul] at q

lemma cancel_product (a b v : ℝ) (ha : a = (1-t)*w*v) (hb : b = t*w*v) :
    let X := (total A).pow (-(1/2)*a) * row (Z A B s t) * bp (T A B s) (-(t/2)*(1/s)*a)
    let Y := (total B).pow (-(1/2)*b) * row (Z A B s t) * bp (T A B s) ((1-t)/2*(1/s)*b)
    let V := (total B).pow (t*w/2*v) * (total A).pow ((1-t)*w/2*v)
    let S := (total A).pow (-(1/2)*a)
    X * Yᴴ * V * S = S * (total (C A B s t)).val := by
  subst a; subst b
  dsimp only
  rw [conjTranspose_mul,conjTranspose_mul,bp_adj,PD.herm]
  simp only [Matrix.mul_assoc]
  rw [PD.plus,show (1-t)*w/2*v+ -(1/2)*((1-t)*w*v) = 0 by ring,PD.pow_zero,Matrix.mul_one,
    PD.plus,show -(1/2)*(t*w*v)+t*w/2*v = 0 by ring,PD.pow_zero,Matrix.mul_one,
    ← Matrix.mul_assoc (bp _ _),bp_add,
    show -(t/2)*(1/s)*((1-t)*w*v)+(1-t)/2*(1/s)*(t*w*v) = 0 by ring,bp_zero,
    Matrix.one_mul,row_square]

/-- The logarithm of the product estimate. -/
theorem core (h : k ≤ Fintype.card n) (hs : 1 ≤ s) (ht : t ∈ Set.Icc (0:ℝ) 1) (hw : 0 < w) :
    logs (total (C A B s t)).ev k ≤
      (1-1/s)*logs (spectrumList (C A B s t)) k + logs (target A B t w).ev k / w := by
  let v := 1/(1+w)
  have vp : 0 < v := by unfold v; positivity
  have hv : v ∈ Set.Icc (0:ℝ) 1 := ⟨vp.le,div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have dw : w*v ≤ 1 := by
    unfold v
    rw [mul_one_div]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  let a := (1-t)*w*v
  let b := t*w*v
  have ha : a ∈ Set.Icc (0:ℝ) 1 := by
    unfold a
    rw [mul_assoc]
    exact ⟨mul_nonneg (sub_nonneg.mpr ht.2) (mul_pos hw vp).le,
      (mul_le_of_le_one_left (mul_pos hw vp).le (sub_le_self _ ht.1)).trans dw⟩
  have hb : b ∈ Set.Icc (0:ℝ) 1 := by
    unfold b
    rw [mul_assoc]
    exact ⟨mul_nonneg ht.1 (mul_pos hw vp).le,(mul_le_of_le_one_left (mul_pos hw vp).le ht.2).trans dw⟩
  have z := upper _ h (row_square A B s t)
  obtain ⟨l,r⟩ := ends A B s t hs (block_upper A B s t (h.trans card_le))
  have x := z.mixed (total A) (T A B s) _ _ l ha
  have y := z.mixed (total B) (T A B s) _ _ r hb
  have f := sandwich_bound A B t w h hv
  have m := (x.mul y.adj (by positivity) (by positivity)).mul f (by positivity) (by positivity)
  have q := (total (C A B s t)).lower h m ((total A).unit _) (cancel_product A B s t w a b v rfl rfl)
  simp only [← Real.exp_mul,← Real.exp_add,Real.exp_le_exp] at q
  apply le_of_mul_le_mul_left _ (mul_pos hw vp)
  rw [mul_add,show w*v*(logs (target A B t w).ev k / w) = v*logs (target A B t w).ev k by
    field_simp]
  unfold a b at q
  linarith only [q]
end FH
