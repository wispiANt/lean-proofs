module
public import KSUlocalCrude
@[expose] public section
namespace ULocal
open KS KSRandom Finset KSAttachment
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {p g : ℝ}

/-- Split off many occupied points that see either a rare mark or a
different occupied point in a disjoint sample. -/
def pool (M : Finset I) (N : I → Finset I) (R : Finset I) := (M ∪ R.biUnion N) \ R

theorem split_off (M : Finset I) (N : I → Finset I)
    (sym : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (s C : Finset I) (sub : C ⊆ s)
    (h : ∀ x ∈ C, x ∈ M ∨ ∃ y ∈ s, y ≠ x ∧ y ∈ N x) :
    ∃ R ⊆ s, (C.card:ℝ)/4 ≤ ((pool M N R ∩ s).card:ℝ) := by
  classical
  let f (x : I) (r : Finset I) := ind (x ∈ pool M N (s ∩ r) ∩ s)
  have est (x : I) (hx : x ∈ C) : 1/4 ≤ avg (1/2) (f x) := by
    have xs := sub hx
    rcases h x hx with mark | ⟨y,ys,ne,ny⟩
    · have a : 1/4 ≤ avg (1/2) (fun r => ind (cylinder ∅ {x} r)) := by
        rw [avg_cyl _ _ _ (by simp)]
        norm_num
      refine a.trans (avg_mono (by norm_num) (by norm_num) ?_)
      intro r
      by_cases q : cylinder ∅ {x} r
      · have no : x ∉ r := disjoint_left.mp q.2 (mem_singleton_self _)
        have mem : x ∈ pool M N (s ∩ r) ∩ s := by
          simp [pool,mark,xs,no]
        exact le_of_eq (by unfold f; rw [ind_yes q,ind_yes mem])
      exact (ind_no q).le.trans (ind_bounds _).1
    · have a : 1/4 ≤ avg (1/2) (fun r => ind (cylinder {y} {x} r)) := by
        rw [avg_cyl _ _ _ (by simp [ne])]
        norm_num
      refine a.trans (avg_mono (by norm_num) (by norm_num) ?_)
      intro r
      by_cases q : cylinder {y} {x} r
      · have no : x ∉ r := disjoint_left.mp q.2 (mem_singleton_self _)
        have yr : y ∈ r := q.1 (mem_singleton_self _)
        have mem : x ∈ pool M N (s ∩ r) ∩ s :=
          mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ (mem_biUnion.mpr
            ⟨y,mem_inter.mpr ⟨ys,yr⟩,(sym x y).mp ny⟩),fun e => no (mem_inter.mp e).2⟩,xs⟩
        exact le_of_eq (by unfold f; rw [ind_yes q,ind_yes mem])
      exact (ind_no q).le.trans (ind_bounds _).1
  have b := sum_le_sum est
  rw [sum_const,nsmul_eq_mul,← avg_sum] at b
  obtain ⟨r,_,large⟩ := exists_max_image (univ : Finset (Finset I))
    (fun r => ∑ x ∈ C, f x r) univ_nonempty
  have le := avg_mono (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (fun u => large u (mem_univ _))
  rw [avg_const] at le
  refine ⟨s ∩ r,inter_subset_left,?_⟩
  have eq : ∑ x ∈ C, f x r = ((C.filter (· ∈ pool M N (s ∩ r) ∩ s)).card:ℝ) := by
    simp [f,ind]
  have ht := b.trans le
  rw [eq] at ht
  exact le_trans (by linarith : (C.card:ℝ)/4 ≤ ((C.filter (· ∈ pool M N (s ∩ r) ∩ s)).card:ℝ))
    (Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2))

omit [Fintype I] [DecidableEq I] in
theorem pow_sum_exp (X : Finset I) (hp : 0 ≤ p) :
    ∑ s ∈ X.powerset, p^s.card ≤ Real.exp (X.card*p) := by
  have h := Finset.prod_add_one (f := fun _ : I => p) X
  simp only [prod_const] at h
  rw [← h,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

theorem mass_large_sub (X R : Finset I) (dis : Disjoint R X)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hg : 0 ≤ g) (u : ℝ) :
    mass p (fun s => R ⊆ s ∧ u ≤ ((X ∩ s).card:ℝ)) ≤
      p^R.card * Real.exp (X.card * (p * Real.exp g) - u*g) := by
  let F := fun T s => u ≤ (T.card:ℝ) ∧ cylinder (R ∪ T) ∅ s
  have a := cover hp hq (A := fun s => R ⊆ s ∧ u ≤ ((X ∩ s).card:ℝ))
    (B := fun _ => False) X.powerset F
    (fun s h => .inr ⟨X ∩ s,mem_powerset.mpr inter_subset_left,h.2,union_subset h.1 inter_subset_right,
      disjoint_empty_left _⟩)
  simp only [show mass p (fun _ : Finset I => False) = 0 by simp [mass],zero_add] at a
  refine a.trans ?_
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_sum_exp X (by positivity : 0 ≤ p*Real.exp g))
    (pow_nonneg hp _))
  rw [mul_sum]
  apply sum_le_sum
  intro T ht
  by_cases b : u ≤ (T.card:ℝ)
  swap
  · simp only [F,b,false_and,show mass p (fun _ : Finset I => False) = 0 by simp [mass],zero_mul]
    positivity
  have f : F T = cylinder (R ∪ T) ∅ := by funext s; simp only [F,b,true_and]
  rw [f,cyl _ _ (disjoint_empty_right _),card_union_of_disjoint
    (disjoint_of_subset_right (mem_powerset.mp ht) dis),card_empty,pow_zero,mul_one,pow_add,
    mul_pow,← mul_assoc,← Real.exp_natCast_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right b hg)) (by positivity)

theorem off_bound (M : Finset I) (N : I → Finset I) (B : ℕ)
    (deg : ∀ x, (N x).card ≤ B) (sym : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hg : 0 ≤ g) (small : B*(p*Real.exp g) ≤ 1)
    (u : ℝ) (C : Finset I → Finset I) (sub : ∀ s, C s ⊆ s)
    (h : ∀ s, ∀ x ∈ C s, x ∈ M ∨ ∃ y ∈ s, y ≠ x ∧ y ∈ N x) :
    mass p (fun s => u ≤ ((C s).card : ℝ)) ≤
      Real.exp (M.card * (p * Real.exp g) - u/4*g + (Fintype.card I)*(p*Real.exp 1)) := by
  let F := fun R s => R ⊆ s ∧ u/4 ≤ ((pool M N R ∩ s).card:ℝ)
  have a := cover hp hq (A := fun s => u ≤ ((C s).card : ℝ)) (B := fun _ => False)
    (univ : Finset I).powerset F (by
      intro s hs
      obtain ⟨R,r,b⟩ := split_off M N sym s (C s) (sub s) (h s)
      exact .inr ⟨R,mem_powerset.mpr (subset_univ _),r,(div_le_div_of_nonneg_right hs (by norm_num)).trans b⟩)
  simp only [show mass p (fun _ : Finset I => False) = 0 by simp [mass],zero_add] at a
  refine a.trans ?_
  rw [Real.exp_add,← card_univ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_sum_exp univ
    (by positivity : 0 ≤ p*Real.exp 1)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro R _
  have ds : Disjoint R (pool M N R) := disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 x
  refine (mass_large_sub _ R ds hp hq hg (u/4)).trans ?_
  rw [mul_pow,mul_left_comm (Real.exp _) (p^R.card),← Real.exp_natCast_mul,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have b : (pool M N R).card ≤ M.card + R.card * B := by
    refine (card_le_card sdiff_subset).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le.trans ((sum_le_sum fun x _ => deg x).trans ?_)) _))
    simp
  have b' : ((pool M N R).card:ℝ) ≤ M.card + R.card*(B:ℝ) := by exact_mod_cast b
  linarith only [mul_le_mul_of_nonneg_right b' (show 0 ≤ p * Real.exp g by positivity),
    mul_le_mul_of_nonneg_left small (Nat.cast_nonneg R.card : (0:ℝ) ≤ R.card)]

theorem crude_bound {n B : ℕ} (W T : Finset (Fin n))
    (N : Slots W W → Finset (Slots W W))
    (deg : ∀ x, (N x).card ≤ B*W.card) (sym : ∀ x y, y ∈ N x ↔ x ∈ N y)
    {c δ : ℝ} (hc : 0 < c) (hn : 0 < (n:ℝ)) (hp : c/n < 1) (hg : 0 ≤ g)
    (small : B*W.card*((c/n)*Real.exp g) ≤ 1)
    (thin : T.card*((c/n)*Real.exp g) ≤ 1) :
    mass (c/n) (fun s => δ*W.card ≤ ((crude W T N s).card:ℝ)) ≤
      Real.exp ((W.card:ℝ) * (1 - δ/4*g + c*Real.exp 1)) := by
  let M := univ.filter fun x : Slots W W => x.1.val ∈ T
  have m : M.card ≤ T.card*W.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun x : Slots W W => (x.1.val,x.2.val))
    · exact fun x hx => mem_product.mpr ⟨(mem_filter.mp hx).2,x.2.property⟩
    · exact fun x _ y _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have h : Fintype.card (Slots W W) ≤ n*W.card := by
    unfold Slots
    rw [Fintype.card_prod,Fintype.card_coe]
    exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
  refine (off_bound M N _ deg sym (div_nonneg hc.le hn.le) hp.le hg (by simpa using small)
    (δ*W.card) (crude W T N) (fun _ => filter_subset _ _) ?_).trans ?_
  · intro s x hx
    exact (mem_filter.mp hx).2.imp_left fun a => mem_filter.mpr ⟨mem_univ _,a⟩
  rw [Real.exp_le_exp]
  have m' : (M.card:ℝ) ≤ T.card*(W.card:ℝ) := by exact_mod_cast m
  have h' : (Fintype.card (Slots W W):ℝ) ≤ n*(W.card:ℝ) := by exact_mod_cast h
  have eq : n*(W.card:ℝ)*(c/n*Real.exp 1) = W.card*(c*Real.exp 1) := by field_simp
  linarith only [eq,mul_le_mul_of_nonneg_right m' (show 0 ≤ c/n * Real.exp g by positivity),
    mul_le_mul_of_nonneg_right h' (show 0 ≤ c/n * Real.exp 1 by positivity),
    mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card)]

end
end ULocal
