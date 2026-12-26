module
public import KSUPin
@[expose] public section

/-! A simultaneous pinning argument. The three walks independently add
random rows, columns and matched pairs of labels. Averaging each walk
over its first K steps turns its own potential increment into an endpoint
difference. -/
namespace Pin
open Finset KS KSRandom
noncomputable section
variable {n K : ℕ}
private abbrev S (n : ℕ) := Finset (Fin n)
private def step (f : S n → ℝ) (A : S n) := (∑ i, f (insert i A)) / n
private def walk : ℕ → (S n → ℝ) → ℝ
  | 0, f => f ∅
  | j+1, f => walk j (step f)
private def mean (K : ℕ) (f : S n → ℝ) := (∑ j ∈ range K, walk j f) / K

private theorem sum_div {I : Type} (J : Finset I) (f : I → ℝ) (x : ℝ) :
    (∑ i ∈ J, f i) / x = ∑ i ∈ J, f i / x := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

private theorem walk_sub (j : ℕ) (f g : S n → ℝ) :
    walk j (fun A => f A - g A) = walk j f - walk j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    rw [walk,walk,walk,← ih]
    congr 1
    funext A
    simp only [step,sum_sub_distrib,sub_div]

private theorem walk_sum {I : Type} (J : Finset I) (j : ℕ) (f : I → S n → ℝ) :
    walk j (fun A => ∑ i ∈ J, f i A) = ∑ i ∈ J, walk j (f i) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    simp only [walk]
    rw [← ih]
    congr 1
    funext A
    rw [step,sum_comm,sum_div]
    rfl

private theorem walk_div (j : ℕ) (x : ℝ) (f : S n → ℝ) :
    walk j (fun A => f A / x) = walk j f / x := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    simp only [walk]
    rw [← ih]
    congr 1
    funext A
    rw [step,← sum_div,div_right_comm]
    rfl

private theorem walk_const (hn : 0 < n) (j : ℕ) (x : ℝ) :
    walk j (fun _ : S n => x) = x := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : step (fun _ : S n => x) = fun _ => x := by
      funext A
      simp only [step,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_div_cancel_left₀ _ pn.ne']
    rw [walk,e,ih]

private theorem walk_mono (j : ℕ) {f g : S n → ℝ}
    (h : ∀ A : S n, A.card ≤ j → f A ≤ g A) : walk j f ≤ walk j g := by
  induction j generalizing f g with
  | zero => exact h ∅ (by simp)
  | succ j ih =>
    rw [walk,walk]
    apply ih
    intro A a
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => h _ ((card_insert_le _ _).trans (Nat.succ_le_succ a))) (by positivity)

private theorem mean_sub (K : ℕ) (f g : S n → ℝ) :
    mean K (fun A => f A - g A) = mean K f - mean K g := by
  simp only [mean,walk_sub,sum_sub_distrib,sub_div]

private theorem mean_sum {I : Type} (J : Finset I) (K : ℕ) (f : I → S n → ℝ) :
    mean K (fun A => ∑ i ∈ J, f i A) = ∑ i ∈ J, mean K (f i) := by
  simp only [mean,walk_sum]
  rw [sum_comm,sum_div]

private theorem mean_div (K : ℕ) (x : ℝ) (f : S n → ℝ) :
    mean K (fun A => f A / x) = mean K f / x := by
  simp only [mean,walk_div]
  rw [← sum_div,div_right_comm]

private theorem mean_const (hn : 0 < n) (hk : 0 < K) (x : ℝ) :
    mean K (fun _ : S n => x) = x := by
  have pk : (0:ℝ) < K := by exact_mod_cast hk
  simp only [mean,walk_const hn,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ pk.ne']

private theorem mean_mono {f g : S n → ℝ}
    (h : ∀ A : S n, A.card ≤ K → f A ≤ g A) : mean K f ≤ mean K g :=
  div_le_div_of_nonneg_right (sum_le_sum fun j hj =>
    walk_mono _ fun A a => h A (a.trans (mem_range.mp hj).le)) (by positivity)

private theorem pick (hn : 0 < n) (hk : 0 < K) (f : S n → ℝ) :
    ∃ A : S n, A.card ≤ K ∧ f A ≤ mean K f := by
  let J := univ.filter fun A : S n => A.card ≤ K
  obtain ⟨A,hA,b⟩ := exists_min_image J f ⟨∅,by simp [J]⟩
  exact ⟨A,(mem_filter.mp hA).2,le_trans (mean_const hn hk (f A)).symm.le
    (mean_mono fun B h => b B (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

private theorem mean_add (K : ℕ) (f g : S n → ℝ) :
    mean K (fun A => f A + g A) = mean K f + mean K g := by
  have a := mean_sub K (fun A => f A + g A) g
  simp only [add_sub_cancel_right] at a
  linarith

private theorem mean_upper (hn : 0 < n) (hk : 0 < K) {x : ℝ} {f : S n → ℝ}
    (h : ∀ A : S n, f A ≤ x) : mean K f ≤ x :=
  (mean_mono (g := fun _ => x) (fun A _ => h A)).trans_eq (mean_const hn hk x)

private def grad (f : S n → ℝ) (A : S n) := ∑ i, (f (insert i A) - f A)

private theorem endpts (hn : 0 < n) (_hk : 0 < K) {f : S n → ℝ} {u : ℝ}
    (h : ∀ A, f A - f ∅ ≤ u) : mean K (grad f) ≤ n*u/K := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have eq (j : ℕ) : walk j (grad f) = n*(walk (j+1) f - walk j f) := by
    have e : (fun A => (grad f A)/n) = fun A => step f A - f A := by
      funext A
      rw [grad,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,
        mul_div_cancel_left₀ _ pn.ne',step]
    have z := walk_div j n (grad f)
    rw [e,walk_sub,eq_div_iff pn.ne'] at z
    rw [walk,z.symm,mul_comm]
  have b : walk K f ≤ u + f ∅ :=
    le_trans (walk_mono _ (g := fun _ => u + f ∅) (fun A _ => by linarith [h A]))
      (walk_const hn _ _).le
  unfold mean
  simp_rw [eq]
  rw [← mul_sum,sum_range_sub (f := fun i => walk i f),walk]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) pn.le)
    (Nat.cast_nonneg _)

private theorem mean_grad (K : ℕ) (f : S n → S n → ℝ) (A : S n) :
    mean K (fun B => grad (fun U => f U B) A) = grad (fun U => mean K (f U)) A := by
  simp only [grad,mean_sum,mean_sub]

private abbrev Cube (n : ℕ) := S n → S n → S n → ℝ
private def cube (K : ℕ) (f : Cube n) :=
  mean K (fun A => mean K (fun B => mean K (f A B)))

private theorem cube_add (K : ℕ) (f g : Cube n) :
    cube K (fun A B C => f A B C + g A B C) = cube K f + cube K g := by
  simp only [cube,mean_add]

private theorem cube_pick (hn : 0 < n) (hk : 0 < K) (f : Cube n) :
    ∃ A B C : S n, A.card ≤ K ∧ B.card ≤ K ∧ C.card ≤ K ∧ f A B C ≤ cube K f := by
  obtain ⟨A,a,u⟩ := pick hn hk (fun A => mean K (fun B => mean K (f A B)))
  obtain ⟨B,b,v⟩ := pick hn hk (fun B => mean K (f A B))
  obtain ⟨C,c,w⟩ := pick hn hk (f A B)
  exact ⟨A,B,C,a,b,c,w.trans (v.trans u)⟩

private def g1 (f : Cube n) (A B C : S n) := grad (fun a => f a B C) A
private def g2 (f : Cube n) (A B C : S n) := grad (fun b => f A b C) B
private def g3 (f : Cube n) (A B C : S n) := grad (f A B) C

private theorem cube_one (hn : 0 < n) (hk : 0 < K) {f : Cube n} (u : ℝ)
    (b : ∀ A B C, f A B C - f ∅ B C ≤ u) :
    cube K (g1 f) ≤ n*u/K := by
  unfold cube g1
  simp_rw [mean_grad K (fun a c => f a _ c)]
  simp_rw [mean_grad K (fun a b => mean K (f a b))]
  apply endpts hn hk
  intro A
  rw [← mean_sub]
  apply mean_upper hn hk
  intro B
  rw [← mean_sub]
  exact mean_upper hn hk (b A B)

private theorem cube_two (hn : 0 < n) (hk : 0 < K) {f : Cube n} (u : ℝ)
    (b : ∀ A B C, f A B C - f A ∅ C ≤ u) :
    cube K (g2 f) ≤ n*u/K := by
  unfold cube g2
  apply mean_upper hn hk
  intro A
  simp_rw [mean_grad K (f A)]
  apply endpts hn hk
  intro B
  rw [← mean_sub]
  exact mean_upper hn hk (b A B)

private theorem cube_three (hn : 0 < n) (hk : 0 < K) {f : Cube n} (u : ℝ)
    (b : ∀ A B C, f A B C - f A B ∅ ≤ u) :
    cube K (g3 f) ≤ n*u/K :=
  mean_upper hn hk fun A => mean_upper hn hk fun B => endpts hn hk (b A B)

private def state (A B C : S n) (s : Board n) := mask (U.net s) (A ∪ C) (B ∪ C)

private theorem state_row (A B C : S n) (s : Board n) (i : Fin n) :
    rev (state (insert i A) B C s) = dropCol (rev (state A B C s)) i := by
  funext x y
  simp [state,mask,rev,dropCol]
  tauto

private theorem state_col (A B C : S n) (s : Board n) (i : Fin n) :
    state A (insert i B) C s = dropCol (state A B C s) i := by
  funext x y
  simp [state,mask,dropCol]
  tauto

private theorem state_both (A B C : S n) (s : Board n) (i : Fin n) :
    state A B (insert i C) s = erase (state A B C s) i := by
  funext x y
  simp [state,mask,erase,row,rev,dropCol]
  tauto

private def a1 (p : ℝ) (A B C : S n) :=
  avg p (fun s => 6 * pot (rev (state A B C s)))
private def a2 (p : ℝ) (A B C : S n) :=
  avg p (fun s => 6 * pot (state A B C s))
private def a3 (p : ℝ) (A B C : S n) :=
  avg p (fun s => ((wide (state A B C s)).card:ℝ))

private theorem pot_diff (E F : Net (Fin n)) :
    6 * pot E - 6 * pot F ≤ 12*n := by
  have b (A : S n) : (A.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin n)
  unfold pot
  linarith [b (D E),b (Y F),Nat.cast_nonneg (α := ℝ) (D F).card,Nat.cast_nonneg (α := ℝ) (Y E).card]

private theorem avg_le {p v : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (f g : Board n → ℝ) (h : ∀ s, f s - g s ≤ v) :
    avg p f - avg p g ≤ v := by
  rw [← avg_sub]
  exact (avg_mono hp hq (g := fun _ => v) h).trans_eq (avg_const _ _)

private theorem acc {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (A B C : S n) :
    avg p (fun s => accum (state A B C s)) ≤
      g1 (a1 p) A B C + g2 (a2 p) A B C + g3 (a3 p) A B C + 24*n := by
  have eq : (24:ℝ)*n = ∑ _i : Fin n, (24:ℝ) := by simp [mul_comm]
  rw [eq,accum_avg]
  unfold g1 g2 g3 grad
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold a1 a2 a3
  rw [← avg_sub,← avg_sub,← avg_sub,← avg_add,← avg_add,
    ← avg_const (V:=Fin n × Fin n) p 24,← avg_add]
  apply avg_mono hp hq
  intro s
  rw [state_row,state_col,state_both,shift,cost]
  push_cast
  linarith only [loss_le (state A B C s) i,loss_le (rev (state A B C s)) i]
where
  accum_avg : avg p (fun s => accum (state A B C s)) =
      ∑ i, avg p (fun s => shift (state A B C s) i) := avg_sum _ _ _

theorem select {n K : ℕ} (hn : 0 < n) (hk : 0 < K) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    ∃ A B : Finset (Fin n), A.card ≤ 2*K ∧ B.card ≤ 2*K ∧
    avg p (fun s : Board n => accum (mask (U.net s) A B)) ≤ 30*n + 30*(n:ℝ)^2/K := by
  have b1 := cube_one hn hk (f := a1 p) (12*n) (fun A B C =>
    avg_le hp hq _ _ (fun _ => pot_diff _ _))
  have b2 := cube_two hn hk (f := a2 p) (12*n) (fun A B C =>
    avg_le hp hq _ _ (fun _ => pot_diff _ _))
  have b3 := cube_three hn hk (f := a3 p) n (fun A B C =>
    avg_le hp hq _ _ (fun s => (sub_le_self _ (Nat.cast_nonneg _)).trans
      (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin n)))))
  obtain ⟨A,B,C,a,b,c,h⟩ := cube_pick hn hk (fun A B C =>
    g1 (a1 p) A B C + g2 (a2 p) A B C + g3 (a3 p) A B C)
  rw [cube_add,cube_add] at h
  refine ⟨A ∪ C,B ∪ C,(card_union_le _ _).trans (by omega),
    (card_union_le _ _).trans (by omega),(acc hp hq A B C).trans ?_⟩
  have pk : 0 < (K:ℝ) := by exact_mod_cast hk
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp at b1 b2 b3 ⊢
  nlinarith only [b1,b2,b3,mul_le_mul_of_nonneg_right h pk.le,
    mul_pos pn pk,sq_nonneg (n:ℝ)]

#print axioms select
end
end Pin
