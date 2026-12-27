module

public import Four.SmallLargeBridge
public import UI3.Recover

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1400000
variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
variable {n : ℕ} [NeZero n] {A : Fin n → Mat d ℂ}

lemma undo_clip {D : Matrix m d ℂ} {U : unitaryGroup d ℂ} {x f : d → ℝ}
    (e : Dᴴ * D = spec U x) (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 < x i → 0 < f i) :
    D * spec U f * spec U (fun i => (f i)⁻¹) = D := by
  let H := spec U f * spec U (fun i => (f i)⁻¹)
  have s : Dᴴ * D * H = Dᴴ * D := by
    rw [e,show H = _ from spec_mul U f (fun i => (f i)⁻¹),spec_mul]
    congr 1; funext i
    rcases (hx i).eq_or_lt with g|g
    · rw [← g,zero_mul]
    · rw [mul_inv_cancel₀ (hf i g).ne',mul_one]
  have z : D * (H-1) = 0 := by
    apply gram_zero
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ,
      Matrix.mul_sub,s,Matrix.mul_one,sub_self,Matrix.mul_zero]
    simp [tr]
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at z
  rw [Matrix.mul_assoc]
  exact z

lemma axis_equal (p : Cyclic n) (ha : ∀ j, 0 ≤ A j)
    {U : unitaryGroup d ℂ} {x : d → ℝ} (e : (colMap A)ᴴ * colMap A = spec U x)
    (hx : ∀ j, 0 ≤ x j) {i : d} (hi : 0 < x i)
    {f : d → ℝ} (hf : ∀ j, 0 < x j → 0 < f j)
    (h : let D := colMap A
         let R := spec U f
         let V := spec U (fun j => if i = j then 1 else 0)
         ∀ a : Fin n, a ≠ 0 → p.twist a (D*R*(D*R)ᴴ) * ((x i)⁻¹ • (D*V*Dᴴ)) = (0 : Mat (Fin n × d) ℂ)) :
    ∀ j, A j * spec U (fun l => if i = l then 1 else 0) =
      avg n • (S A * spec U (fun l => if i = l then 1 else 0)) := by
  let D := colMap A
  let R := spec U f
  let G := spec U (fun j => (f j)⁻¹)
  let V := spec U (fun j => if i = j then 1 else 0)
  have v : V*V = V := by
    unfold V
    rw [spec_mul]; congr 1; funext j; split <;> simp
  have l : D*V*(D*V)ᴴ = D*V*Dᴴ := by
    rw [conjTranspose_mul,show Vᴴ = V from spec_adj ..,← Matrix.mul_assoc,
      Matrix.mul_assoc D V,v]
  apply high_equal p ha V
  intro a ne
  let T := (p.unitaryPhase (-a) (d := d)).val
  have adj : Tᴴ = (p.unitaryPhase a).val := by
    have g (j) : p.w (-a) j = star (p.w a j) := by
      rw [p.symm,← zero_sub,p.sub,p.zero,one_mul,p.symm j a]
    simp [T,Cyclic.unitaryPhase,diagonal_conjTranspose,g]
  have u : T * (D*R) * (T * (D*R))ᴴ * (D*V*(D*V)ᴴ) = 0 := by
    have t : p.twist (-a) (D*R*(D*R)ᴴ) * ((x i)⁻¹ • (D*V*Dᴴ)) = 0 :=
      h (-a) (neg_ne_zero.mpr ne)
    rw [Matrix.mul_smul,smul_eq_zero] at t
    have b := t.resolve_left (inv_ne_zero hi.ne')
    rw [p.twist_eq] at b
    rw [l,conjTranspose_mul]
    simpa only [T,Matrix.mul_assoc] using b
  have w := Three.orthogonal _ _ u
  have c : T * (D*R) * G = T * D := by
    rw [Matrix.mul_assoc,show D * R * G = D from undo_clip e hx hf]
  have z : (T * D)ᴴ * (D*V) = 0 := by
    rw [← c,conjTranspose_mul,Matrix.mul_assoc,w,Matrix.mul_zero]
  rw [conjTranspose_mul,adj,Matrix.mul_assoc] at z
  exact z

end
end UI4.Small
