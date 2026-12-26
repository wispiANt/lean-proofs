module

public import CrossBiased.Binomial

@[expose] public section

open Finset
noncomputable section
namespace CrossBiased
variable {n k t s : ℕ} {p q D : ℝ} {A B : Family n} {S : Point n}

def cutoffRow (S : Point n) (k : ℕ) : Family n := univ.filter fun x => k ≤ (x ∩ S).card

theorem cutoff_eq (hk : k ≤ S.card) : cutoffRow S k = row S (S.card-k) :=
  Reverse.as_row (by omega)

theorem cutoff_sum (p : ℝ) (S : Point n) (k : ℕ) (g : ℕ → ℝ) :
    (∑ x ∈ cutoffRow S k, g (x ∩ S).card * atom n p x.card) =
      ∑ i ∈ range (S.card+1), if k ≤ i then g i * bin S.card p i else 0 := by
  let F := fun x : Point n => if k ≤ (x ∩ S).card then g (x ∩ S).card else 0
  trans ∑ x ∈ (univ : Point n).powerset, atom (univ : Point n).card p x.card * F x
  · simp [cutoffRow,F,sum_filter,mul_comm]
  rw [split_cube _ S (subset_univ S)]
  trans ∑ a ∈ S.powerset, atom S.card p a.card * (if k ≤ a.card then g a.card else 0)
  · apply sum_congr rfl
    intro a ha
    congr 1
    have h : ∀ y ∈ ((univ : Point n) \ S).powerset,
        F (a ∪ y) = if k ≤ a.card then g a.card else 0 := by
      intro y hy
      have e : (a ∪ y) ∩ S = a := by
        ext j
        have h₁ : j ∈ a → j ∈ S := @mem_powerset.mp ha j
        have h₂ : j ∈ y → j ∉ S := fun h => (mem_sdiff.mp (mem_powerset.mp hy h)).2
        simp only [mem_inter,mem_union]
        tauto
      simp only [F,e]
    rw [← one_mul (if k ≤ a.card then g a.card else 0),← total_mass (univ \ S) p,sum_mul]
    exact sum_congr rfl fun y hy => by rw [h y hy]
  · rw [sum_powerset_apply_card (fun i => atom S.card p i * (if k ≤ i then g i else 0))]
    apply sum_congr rfl
    intro i _
    rw [nsmul_eq_mul,bin]
    split <;> ring

theorem cutoff_opt (hp : 0 < p) (hp' : p < 1/2) (A : Family n) (S : Point n) (k : ℕ) :
    moment p A S - k*mu p A ≤ moment p (cutoffRow S k) S - k*mu p (cutoffRow S k) := by
  simp only [moment,mu,mul_sum,← sum_sub_distrib]
  let F := fun x : Point n => ((x ∩ S).card : ℝ)*atom n p x.card - k*atom n p x.card
  have e₁ := sum_sdiff (f := F) (show A ∩ cutoffRow S k ⊆ A from inter_subset_left)
  have e₂ := sum_sdiff (f := F) (show A ∩ cutoffRow S k ⊆ cutoffRow S k from inter_subset_right)
  rw [← e₁,← e₂]
  apply add_le_add _ le_rfl
  apply le_trans (b := 0)
  · apply sum_nonpos
    intro x hx
    simp [cutoffRow] at hx
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hx.2.le)
      (atom_pos hp hp' _ _).le)
  · apply sum_nonneg
    intro x hx
    have h := (mem_filter.mp (mem_sdiff.mp hx).1).2
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
      (atom_pos hp hp' _ _).le)

theorem cutoff_ineq (hp : 0 < p) (hp' : p < 1/2) (hk : S.card*p ≤ (k : ℝ)) (r : ℝ) :
    let C := cutoffRow S k
    ((k : ℝ)-S.card*p+p+(8*r+1)/3)*(moment p C S-k*mu p C) ≤
      (p*(S.card-k : ℝ)+4*r^2/3)*mu p C := by
  have h := truncated_ineq hp hp' hk r
  rw [← cutoff_sum p S k (fun i =>
    ((k : ℝ)-S.card*p+p+(8*r+1)/3)*(i-k : ℝ)-p*(S.card-k : ℝ)-4*r^2/3)] at h
  dsimp only
  rw [← sub_nonpos]
  simp only [moment,mu,mul_sum,← sum_sub_distrib]
  apply le_trans _ h
  apply sum_le_sum
  intro i _
  exact le_of_eq (by ring)

theorem one_cutoff (hp : 0 < p) (hp' : p < 1/2) (hD : 2 < D)
    (hx : 0 < mu p A) (hm : (S.card*p+D)*mu p A ≤ moment p A S)
    (hk : S.card*p ≤ (k : ℝ)) (hk' : (k : ℝ) ≤ S.card*p+D/2+1)
    (hg : mu p (cutoffRow S k) ≤ mu p A) :
    7*S.card*D*(D-2) ≤ 3*((S.card : ℝ)-D)^2 := by
  let r := D/2-1
  let c := (k : ℝ)-S.card*p+p+(8*r+1)/3
  have hr : 0 < r := by unfold r; linarith
  have hc : 0 ≤ c := by unfold c; linarith
  have h₁ := cutoff_opt hp hp' A S k
  have h₂ := cutoff_ineq hp hp' hk r
  have h₃ : (k : ℝ) ≤ S.card := by
    have h₄ : moment p A S ≤ (S.card : ℝ)*mu p A := by
      rw [moment,mu,mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_le_card (show x ∩ S ⊆ S from inter_subset_right))
        (atom_pos hp hp' _ _).le
    linarith [le_of_mul_le_mul_right (hm.trans h₄) hx]
  have h₄ : 0 ≤ p*(S.card-k : ℝ)+4*r^2/3 :=
    add_nonneg (mul_nonneg hp.le (sub_nonneg.mpr h₃)) (by positivity)
  have h₅ : c*(S.card*p+D-k) ≤ p*(S.card-k : ℝ)+4*r^2/3 := by
    apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc]
    apply le_trans _ (le_trans h₂ (mul_le_mul_of_nonneg_left hg h₄))
    apply mul_le_mul_of_nonneg_left _ hc
    linarith only [hm,h₁]
  have h₆ : 7*D*(D-2)/12 + D*p ≤ S.card*p*(1-p) := by
    have h₇ := mul_nonneg (sub_nonneg.mpr hk')
      (show 0 ≤ (k : ℝ)-S.card*p+(5*r+1)/3 by linarith)
    unfold c r at h₅
    unfold r at h₇
    linarith only [h₅,h₇]
  linarith only [mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg (α := ℝ) S.card),
    sq_nonneg ((S.card : ℝ)-D-2*S.card*p)]

theorem moment_le (hp : 0 < p) (hp' : p < 1/2) (A : Family n) (S : Point n) :
    moment p A S ≤ (S.card : ℝ)*mu p A := by
  rw [moment,mu,mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card (show x ∩ S ⊆ S from inter_subset_right))
    (atom_pos hp hp' _ _).le

theorem round_pair (hp : 0 < p) (_hq : 0 < q) (hδ : 0 < 1-p-q) (ht : 1 ≤ t)
    (hD : 2 < D) (h₀ : s*(1-p-q) + ((t : ℝ)-1) ≤ D)
    (h₁ : s*p+D ≤ (s : ℝ)) (h₂ : s*q+D ≤ (s : ℝ)) :
    ∃ a b : ℕ, a+b = s+t ∧ a ≤ s ∧ b ≤ s ∧
      s*p ≤ (a : ℝ) ∧ (a : ℝ) ≤ s*p+D/2+1 ∧
      s*q ≤ (b : ℝ) ∧ (b : ℝ) ≤ s*q+D/2+1 := by
  let E := s*(1-p-q)+((t : ℝ)-1)
  have hE : 0 ≤ E := add_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast ht))
  change E ≤ D at h₀
  let a := ⌊s*p+E/2+1⌋₊
  have ha : (a : ℝ) ≤ s*p+E/2+1 := Nat.floor_le (by positivity)
  have ha' : s*p+E/2+1 < (a : ℝ)+1 := Nat.lt_floor_add_one _
  have hsum : s*p + s*q + E + 1 = (s : ℝ)+t := by unfold E; ring
  have has : a ≤ s := by exact_mod_cast (show (a : ℝ) ≤ s by linarith)
  let b := s+t-a
  have hab : a+b = s+t := by unfold b; omega
  have hbe : (a : ℝ)+b = (s : ℝ)+t := by exact_mod_cast hab
  have hbs : b ≤ s := by exact_mod_cast (show (b : ℝ) ≤ s by linarith)
  exact ⟨a,b,hab,has,hbs,by linarith,by linarith,by linarith,by linarith⟩

theorem comparison (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (hD : 2 < D) (h₀ : S.card*(1-p-q)+((t : ℝ)-1) ≤ D)
    (h₁ : (S.card*p+D)*mu p A ≤ moment p A S)
    (h₂ : (S.card*q+D)*mu q B ≤ moment q B S) :
    7*S.card*D*(D-2) ≤ 3*((S.card : ℝ)-D)^2 := by
  have hm := wins_pos hd hw
  obtain ⟨ht,_,hp,hp',hq,hq'⟩ := hd
  have hx := pos_of_mul_pos_left hm (mu_nonneg hq hq' B)
  have hy := pos_of_mul_pos_right hm (mu_nonneg hp hp' A)
  obtain ⟨a,b,hab,ha,hb,hap,hap',hbq,hbq'⟩ := round_pair hp hq (by linarith) ht hD h₀
    (le_of_mul_le_mul_right (h₁.trans (moment_le hp hp' _ _)) hx)
    (le_of_mul_le_mul_right (h₂.trans (moment_le hq hq' _ _)) hy)
  by_cases h : mu p (cutoffRow S a) ≤ mu p A
  · exact one_cutoff hp hp' hD hx h₁ hap hap' h
  apply one_cutoff hq hq' hD hy h₂ hbq hbq'
  by_contra! h'
  have hr : Block t (cutoffRow S a,cutoffRow S b) :=
    ⟨S,S.card-a,S.card-b,by omega,Prod.ext (cutoff_eq ha) (cutoff_eq hb)⟩
  have hle := hw.2.2 (show score p q (cutoffRow S a,cutoffRow S b) ∈ products n t p q from
    ⟨_,block_cross hr,rfl⟩)
  exact ((mul_lt_mul_of_pos_right (lt_of_not_ge h) hy).trans
    (mul_lt_mul_of_pos_left h' (hx.trans (lt_of_not_ge h)))).not_ge hle
end CrossBiased
