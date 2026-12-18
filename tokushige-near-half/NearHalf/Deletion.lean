module

public import NearHalf.Gain

@[expose] public section

/-! Simultaneous deletion with one embedding for the entire tuple. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n m r t H : ℕ} {p P : ℝ}

def pull (e : Fin m ↪ Fin n) (X : PointSet n) : PointSet m :=
  univ.filter fun i => e i ∈ X

def free (e : Fin m ↪ Fin n) (A : Family m) : Family n :=
  univ.filter fun X => pull e X ∈ A

@[simp] theorem mem_free (e : Fin m ↪ Fin n) (A : Family m) (X : PointSet n) :
    X ∈ free e A ↔ pull e X ∈ A := by simp [free]

theorem free_refl (A : Family n) : free (Function.Embedding.refl _) A = A := by
  have h (X : PointSet n) : pull (Function.Embedding.refl _) X = X := by
    ext; simp [pull]
  ext X; simp [h]

theorem free_comp (e : Fin H ↪ Fin m) (f : Fin m ↪ Fin n) (A : Family H) :
    free (e.trans f) A = free f (free e A) := by
  have h (X : PointSet n) : pull (e.trans f) X = pull e (pull f X) := by
    ext; simp [pull]
  ext X; simp [h]

theorem free_block (e : Fin H ↪ Fin n) (C : PointSet H) (a : ℕ) :
    free e (omissions C a) = omissions (C.map e) a := by
  ext X
  have h : C.map e \ X = (C \ pull e X).map e := by
    ext z
    simp only [mem_sdiff,mem_map,pull,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hx⟩; exact ⟨i,⟨hi,hx⟩,rfl⟩
    · rintro ⟨i,⟨hi,hx⟩,rfl⟩; exact ⟨⟨i,hi,rfl⟩,hx⟩
  simp [omissions,h]

def distMass (p : ℝ) (A B : Family n) :=
  avg p univ (fun X => |ind A X - ind B X|)

theorem dist_self (A : Family n) : distMass p A A = 0 := by
  simp [distMass,avg]

theorem dist_comm (A B : Family n) : distMass p A B = distMass p B A := by
  simp only [distMass,abs_sub_comm (ind A _) (ind B _)]

theorem dist_triangle (hp : 0 < p) (hu : p ≤ 11/20) (A B C : Family n) :
    distMass p A C ≤ distMass p A B + distMass p B C := by
  unfold distMass avg
  rw [← sum_add_distrib]
  have : 0 ≤ 1-p := by linarith
  refine sum_le_sum fun X _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

theorem dist_nested {A B : Family n} (h : A ⊆ B) :
    distMass p B A = μ p B - μ p A := by
  rw [mass,mass,← avg_sub]
  unfold distMass
  congr 1
  funext X
  apply abs_of_nonneg
  by_cases hx : X ∈ A
  · simp [ind,hx,h hx]
  simp [ind,hx]; split <;> norm_num

theorem dist_mix (x : Fin (n+1)) (A B : Family (n+1)) :
    distMass p A B = (1-p)*distMass p (lo x A) (lo x B) +
      p*distMass p (hi x A) (hi x B) := by
  unfold distMass
  rw [bit x]
  simp only [ind,in_lo,in_hi]

theorem sections_free (x : Fin (n+1)) (A : Family n) :
    lo x (free x.succAboveEmb A) = A ∧ hi x (free x.succAboveEmb A) = A := by
  have h (X : PointSet n) : pull x.succAboveEmb (lift x X) = X := by
    ext i; change i ∈ proj x (lift x X) ↔ _; simp
  have k (X : PointSet n) : pull x.succAboveEmb (insert x (lift x X)) = X := by
    ext i; change i ∈ proj x (insert x (lift x X)) ↔ _; simp [Fin.succAbove_ne]
  constructor <;> ext X <;> simp [h,k]

theorem dist_free (x : Fin (n+1)) (A B : Family n) :
    distMass p (free x.succAboveEmb A) (free x.succAboveEmb B) = distMass p A B := by
  rw [dist_mix x,(sections_free x A).1,(sections_free x B).1,
    (sections_free x A).2,(sections_free x B).2]
  ring

theorem cost (hp : 0 < p) (hu : p ≤ 11/20) (x : Fin (n+1))
    {F : Fin r → Family (n+1)} (up : ∀ i, Up (F i)) (j i : Fin r) :
    distMass p (F i) (free x.succAboveEmb (chooseRows x F j i)) ≤ diffMass p x (F i) := by
  have h := nested x (up i)
  have hn := mono_mass hp hu h
  rw [dist_mix x,(sections_free x _).1,(sections_free x _).2]
  unfold chooseRows diffMass
  split
  · rw [dist_self,dist_nested h]
    nlinarith
  rw [dist_self,dist_comm,dist_nested h]
  nlinarith

/-- The error bound is given after multiplying by the positive denominator. -/
theorem deletion (hr : 3 ≤ r) (hp : 9/20 ≤ p) (hu : p ≤ 11/20) (hP : 0 < P)
    (large : 5 < (H:ℝ) * (P / (10*r))^2)
    (hn : H ≤ n) (F : Fin r → Family n) (up : ∀ i, Up (F i))
    (cross : Cross t F) (big : P ≤ productMass p F) :
    ∃ (G : Fin r → Family H) (e : Fin H ↪ Fin n), Cross t G ∧ (∀ i, Up (G i)) ∧
      productMass p F ≤ productMass p G ∧
      ∀ i, 7/50*P*distMass p (F i) (free e (G i)) ≤ productMass p G - productMass p F := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨F,Function.Embedding.refl _,cross,up,le_rfl,fun i => ?_⟩
    rw [free_refl,dist_self,mul_zero,sub_self]
  | succ n hn ih =>
    have pos : 0 < p := by linarith
    have hl : 5 < ((n:ℝ)+1) * (P/(10*r))^2 := large.trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hn) (sq_nonneg _))
    obtain ⟨x,hx⟩ := small_exists hr hp hu hP up big hl
    obtain ⟨j,hj,gain⟩ := improve hr hp hu hP up big hx
    obtain ⟨G,e,hG,uG,hg,err⟩ := ih (chooseRows x F j) (up_rows x up j)
      (cross_rows x cross j) (big.trans hj)
    refine ⟨G,e.trans x.succAboveEmb,hG,uG,hj.trans hg,fun i => ?_⟩
    rw [free_comp]
    have h := dist_triangle pos hu (F i) (free x.succAboveEmb (chooseRows x F j i))
      (free x.succAboveEmb (free e (G i)))
    rw [dist_free] at h
    have b := h.trans (add_le_add_left (cost pos hu x up j i) _)
    linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 7/50*P by positivity),
      gain i,err i]

end NearHalf
