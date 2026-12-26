module
public import KSUShift
@[expose] public section
namespace Pin
open Finset KS KSRandom KSLocal
noncomputable section
variable {n : ℕ} {p : ℝ}
local notation "G" => Board n
local notation "V" => Fin n
abbrev Stat (n : ℕ) := Net (Fin n) → Finset (Fin n)
structure Model (n : ℕ) (p : ℝ) where
  X : Stat n
  Y : Stat n
  g : ℕ → ℝ
  b : Fin n → Net (Fin n) → ℝ
  sx : smooth X
  sy : smooth Y
  bound : ∀ k, 0 ≤ g k ∧ g k ≤ 1
  lip : ∀ k l : ℕ, |g k - g l| ≤ p*|(k:ℝ)-l|
  bb : ∀ i E, 0 ≤ b i E ∧ b i E ≤ 1
  dir : ℝ
  unit : |dir| = 1
  total : ∀ E, (∑ i, b i E) = (Y E).card
  pred : ∀ A B i s,
    dir*(g (X (cut A B i s)).card -
      avg p (fun t => b i (graph A B (mix (star i) s t)))) ≤ fee p A B i (cut A B i s)

namespace Model
variable (M : Model n p)
def res (E : Net V) := M.dir * (n * M.g (M.X E).card - (M.Y E).card)
def pos (E : Net V) := max (M.res E) 0
def term (i : V) (E : Net V) :=
  M.dir * (M.g (M.X E).card - M.b i E) * M.pos E
theorem sum_term (E : Net V) : (M.pos E)^2 = ∑ i, M.term i E := by
  unfold term
  rw [← sum_mul,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,M.total]
  change _ = M.res E * M.pos E
  unfold pos
  rcases le_total (M.res E) 0 with h|h
  · simp [max_eq_right h]
  rw [max_eq_left h,sq]

theorem pos_le (E : Net V) : M.pos E ≤ n := by
  apply max_le _ (by positivity)
  refine le_trans (le_abs_self _) ?_
  rw [res,abs_mul,M.unit,one_mul,abs_le]
  have h : ((M.Y E).card:ℝ) ≤ n := by exact_mod_cast (card_le_univ _).trans (Fintype.card_fin n).le
  obtain ⟨a,b⟩ := M.bound (M.X E).card
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (M.Y E).card,
    mul_nonneg (Nat.cast_nonneg n) a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)]

theorem transfer (hp : 0 ≤ p) (i : V) (E : Net V) :
    M.term i E ≤ M.dir * (M.g (M.X (erase E i)).card - M.b i E) * M.pos (erase E i) +
      (6 + 12*n*p)*shift E i := by
  let F := erase E i
  let u := M.g (M.X E).card
  let v := M.g (M.X F).card
  let b := M.b i E
  have d : |u-v| ≤ p*(6*shift E i) :=
    (M.lip _ _).trans (mul_le_mul_of_nonneg_left ((abs_sub_comm _ _).le.trans (M.sx E i)) hp)
  have q : |M.res E - M.res F| ≤ n*(p*(6*shift E i))+6*shift E i := by
    unfold res
    rw [← mul_sub,abs_mul,M.unit,one_mul,sub_sub_sub_comm,← mul_sub]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_sub_comm ((M.Y E).card:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)) (M.sy E i)
  have z : |M.pos E - M.pos F| ≤ n*(p*(6*shift E i))+6*shift E i := by
    unfold pos
    rw [abs_le] at q ⊢
    have := shift_nn E i
    have : 0 ≤ n*(p*(6*shift E i))+6*shift E i := by positivity
    cases max_choice (M.res E) 0 <;> cases max_choice (M.res F) 0 <;>
      constructor <;> linarith [le_max_left (M.res E) 0, le_max_left (M.res F) 0,
        le_max_right (M.res E) 0,le_max_right (M.res F) 0]
  have z1 : M.dir * (u-b) * (M.pos E - M.pos F) ≤ n*(p*(6*shift E i))+6*shift E i := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,M.unit,one_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) z
    rw [abs_le]
    obtain ⟨ua,ub⟩ := M.bound (M.X E).card
    obtain ⟨ba,bb⟩ := M.bb i E
    unfold u b
    constructor <;> linarith
  have z2 : M.dir * (u-v) * M.pos F ≤ p*(6*shift E i)*n := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,M.unit,one_mul,abs_of_nonneg (show 0 ≤ M.pos F from le_max_right _ _)]
    exact mul_le_mul d (M.pos_le _) (le_max_right _ _) ((abs_nonneg _).trans d)
  change M.dir * (u-b) * M.pos E ≤ M.dir * (v-b) * M.pos F + _
  linarith only [z1,z2]

theorem resampled (hp : 0 ≤ p) (hq : p ≤ 1) (A B : Finset V) (i : V) :
    avg p (fun s => M.term i (graph A B s)) ≤
    n*avg p (fun s => fee p A B i (cut A B i s)) +
    (6+12*n*p)*avg p (fun s => shift (graph A B s) i) := by
  rw [← avg_mul (x := 6+12*n*p)]
  refine le_trans (avg_mono hp hq (fun s => M.transfer hp i (graph A B s))) ?_
  rw [avg_add]
  refine add_le_add ?_ le_rfl
  simp_rw [← cut_eq]
  rw [← resample p (star i),← avg_mul]
  apply avg_mono hp hq
  intro s
  have eq (t : G) : cut A B i (mix (star i) s t) = cut A B i s := by
    simp only [cut,graph,ULocal.drop_ustar,ULocal.drop_umix]
  simp_rw [eq]
  rw [avg_mul_right,avg_mul,avg_sub,avg_const,mul_comm (n:ℝ)]
  have e := M.pred A B i s
  have nn : 0 ≤ fee p A B i (cut A B i s) := by
    unfold fee accum
    have := (ind_bounds (i ∈ A ∪ B)).1
    have a := sum_nonneg (s := univ) (fun j _ => shift_nn (cut A B i s) j)
    positivity
  exact mul_le_mul e (M.pos_le _) (le_max_right _ _) nn

def budget (p q m a b n : ℝ) :=
  n*(a+b+n*((a+b+1)*p+p^2*(m/q))) + (6+12*n*p)*m

theorem moment (hp : 0 ≤ p) (hq : p ≤ 1) {q m : ℝ} (hpos : 0 < q)
    (hpow : q ≤ (1-p)^(2*n)) (A B : Finset V)
    (hm : avg p (fun s => accum (graph A B s)) ≤ m) :
    avg p (fun s => (M.pos (graph A B s))^2) ≤ budget p q m A.card B.card n := by
  have c (i : V) : avg p (fun s => accum (cut A B i s)) ≤ m/q := by
    have z : (star i).card ≤ 2*n := by
      have l : star i ⊆ ({i} ×ˢ univ) ∪ (univ ×ˢ {i}) := by
        rintro ⟨x,y⟩ h
        simpa [eq_comm] using h
      simpa [two_mul] using (card_le_card l).trans (card_union_le _ _)
    have a := hpow.trans (pow_le_pow_of_le_one (sub_nonneg.mpr hq) (by linarith : 1-p ≤ 1) z)
    rw [le_div_iff₀ hpos,mul_comm]
    have nn (s : G) : 0 ≤ accum (graph A B s) := sum_nonneg fun j _ => shift_nn _ _
    have u : 0 ≤ avg p (fun s => accum (cut A B i s)) :=
      (avg_const p («V» := V × V) 0).symm.le.trans (avg_mono hp hq fun s => nn (s \ star i))
    refine (mul_le_mul_of_nonneg_right a u).trans (le_trans ?_ hm)
    unfold cut
    rw [← erase_bias p (star i) (fun s => accum (graph A B s))]
    exact avg_mono hp hq fun s => mul_le_of_le_one_left (nn _) (ind_bounds _).2
  have h : (∑ i, avg p (fun s => fee p A B i (cut A B i s))) ≤
      A.card + (B.card:ℝ) + n * (((A.card:ℝ)+B.card+1)*p + p^2*(m/q)) := by
    simp only [fee,avg_add,avg_const,avg_mul]
    have h' : ((A ∪ B).card:ℝ) ≤ A.card + (B.card:ℝ) := by exact_mod_cast card_union_le A B
    simp_rw [add_assoc (ind _)]
    rw [sum_add_distrib,sum_ind]
    apply add_le_add h'
    simpa [mul_add] using sum_le_sum (s := univ) (fun i _ =>
      add_le_add (le_refl (((A.card:ℝ)+B.card+1)*p))
        (mul_le_mul_of_nonneg_left (c i) (sq_nonneg p)))
  simp_rw [M.sum_term]
  rw [avg_sum]
  have r := sum_le_sum (s := univ) fun i _ => M.resampled hp hq A B i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at r
  unfold accum at hm
  rw [avg_sum] at hm
  exact r.trans (add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
    (mul_le_mul_of_nonneg_left hm (by positivity)))
end Model
end
end Pin
