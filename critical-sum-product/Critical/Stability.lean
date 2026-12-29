module
public import Critical.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Cert
variable {r k n t : ℕ} {ε η δ : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def rounded (ε : ℝ) (X : Cells r k) := fun i => big ε (X i)

theorem rounded_gap (hp : Parameters p) (h : Admissible p t P) (he : 0 < ε) (k : ℕ) :
    root P - (∏ i, μ (1-p i) (rounded ε (P k) i)) ≤ distance p ε (P k) := by
  refine (prod_abs_error (x := fun i => P 0 i ∅) (fun i => ⟨h.cube.1 _ _ _,h.cube.2 _ _ _⟩)
    (fun i => mass_mem (hp.omit i) (rounded ε (P k) i))).trans (sum_le_sum fun i _ => ?_)
  have a := mass_data (hp.omit i) he (f := P k i) fun A => ⟨h.cube.1 _ _ _,h.cube.2 _ _ _⟩
  simp only [sub_sub_cancel] at a
  obtain ⟨b,_,c,_,u,v⟩ := a
  rw [h.law.base k,u,v]
  unfold rounded
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem rounded_valid (hp : Parameters p) (h : Admissible p t P) (he : 0 < ε)
    (a : ∀ i, η ≤ (ε^(1/(1-p i)))^(r-1)) (w : ¬Witness t ε η (P k)) :
    Cross t (fun i => dual (rounded ε (P k) i)) := by
  intro X hx
  rw [show (univ.filter fun x => ∀ i, x ∈ X i) =
      (univ.biUnion fun i => (X i)ᶜ)ᶜ by ext; simp,card_compl,Fintype.card_fin]
  by_contra! b
  have u (i) : ε < P k i (X i)ᶜ := (big_mem _ _).mp (mem_dual.mp (hx i))
  apply w
  refine ⟨fun i => (X i)ᶜ,b,fun i => ⟨(u i).le,?_⟩⟩
  have g := prod_le_prod₀ (s := univ.erase i) (fun _ _ => rpow_nonneg he.le (1/(1-p i)))
    (fun j _ => rpow_le_rpow he.le (u j).le (one_div_pos.mpr (hp.omit i).1).le)
  rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at g
  linarith [section_reverse hp h (A := fun i => (X i)ᶜ) b i,a i]

theorem product_gap (p : Fin r → ℝ) (t k : ℕ) :
    ∃ v < M p t, ∀ B : Fin r → Family k,
      (∏ i, μ (1-p i) (B i)) < M p t → (∏ i, μ (1-p i) (B i)) ≤ v := by
  let f := fun B : Fin r → Family k => ∏ i, μ (1-p i) (B i)
  let S := univ.filter fun B => f B < M p t
  by_cases a : S.Nonempty
  · obtain ⟨B,h,g⟩ := exists_max_image S f a
    exact ⟨_,(mem_filter.mp h).2,fun F l => g F (mem_filter.mpr ⟨mem_univ _,l⟩)⟩
  exact ⟨_,sub_lt_self _ zero_lt_one,fun B l => (a ⟨B,mem_filter.mpr ⟨mem_univ _,l⟩⟩).elim⟩

theorem stability (hp : Parameters p) (a : Phase p t k) (he : 0 < ε)
    (hy : 0 < η) (hd : 0 < δ) (g : Rounding p ε η δ) :
    ∃ u < M p t, ∀ P, Admissible p t P → u < root P →
      let B := rounded ε (P k)
      Cross t (fun i => dual (B i)) ∧ (∏ i, μ (1-p i) (B i)) = Mn p t k ∧
      distance p ε (P k) ≤ (M p t-root P)/δ := by
  let f := fun i => (ε^(1/(1-p i)))^(r-1)
  obtain ⟨j,_,b⟩ := exists_min_image univ f ⟨⟨0,by have := hp.rows; omega⟩,mem_univ _⟩
  obtain ⟨u,_,hu,c⟩ := phase_gap hp a he (lt_min hy (show 0 < f j by unfold f; positivity))
  obtain ⟨v,hv,d⟩ := product_gap p t k
  have y : (M p t+δ*v)/(1+δ) < M p t := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_left hv hd]
  refine ⟨_,max_lt (max_lt (floor_lt hp t) hu) y,fun P h l => ?_⟩
  obtain ⟨z,l'⟩ := max_lt_iff.mp l
  obtain ⟨m,q⟩ := max_lt_iff.mp z
  have w : ¬ Witness t ε (min η (f j)) (P k) := fun b => q.not_ge (c P h b)
  have valid := rounded_valid hp h he (fun i => (min_le_right _ _).trans (b i (mem_univ _))) w
  have est := g h m.le (fun _ => (∅ : Family k)) (by
    refine ⟨fun _ => empty_subset _,fun A x hx => (w ⟨A,x,fun i => ?_⟩).elim⟩
    obtain ⟨s,o⟩ := mem_filter.mp (hx i)
    exact ⟨((big_mem _ _).mp s).le,o.trans (sub_le_sub_left (min_le_left _ _) _)⟩)
  simp only [cost,μ,sum_empty,sum_const_zero,sub_zero] at est
  rw [phase_value hp a] at est
  refine ⟨valid,le_antisymm ?_ ?_,(le_div_iff₀ hd).mpr (by linarith)⟩
  · refine le_trans (le_of_eq (prod_congr rfl fun i _ => ?_)) (score_le_Mn hp valid)
    rw [← mass_dual (p i),dual_dual]
  rw [phase_value hp a]
  by_contra! e
  have t' := (div_lt_iff₀ (by positivity : (0:ℝ) < 1+δ)).mp l'
  have j' := (rounded_gap hp h he k)
  linarith only [est,t',mul_le_mul_of_nonneg_left (d _ e) hd.le,
    mul_le_mul_of_nonneg_left j' hd.le]

def cylinder (n : ℕ) (B : Family k) : Family (k+n) :=
  univ.filter fun X => front n X ∈ B

theorem distance_cylinder (hp : Parameters p) (ε : ℝ) (D : Fin r → Family (k+n)) :
    let X := sections (k:=k) p D
    let B := fun i => cylinder n (rounded ε X i)
    distance p ε X = ∑ i, μ (1-p i) ((D i \ B i) ∪ (B i \ D i)) := by
  intro X B
  refine sum_congr rfl fun i _ => ?_
  rw [mass_split (k:=k)]
  refine sum_congr rfl fun A _ => congrArg (atomMass (1-p i) A * ·) ?_
  have a := sections_mem (k:=k) hp D i A
  have m (Y : PointSet n) : glue A Y ∈ B i ↔ A ∈ big ε (X i) := by
    unfold B cylinder; rw [mem_filter,front_glue]; simp only [mem_univ,true_and,rounded]
  by_cases e : A ∈ big ε (X i)
  · have f : fiber ((D i \ B i) ∪ (B i \ D i)) A = (fiber (D i) A)ᶜ := by
      ext Y
      simp only [mem_fiber,mem_union,Finset.mem_sdiff,m,
        e,mem_compl]
      tauto
    rw [f,ite_eq_left e,abs_of_nonpos (sub_nonpos.mpr a.2),neg_sub,sub_eq_iff_eq_add]
    change 1 = μ _ _ + μ (1-p i) (fiber (D i) A)
    rw [add_comm,μ,μ,sum_add_sum_compl]
    exact (mass_univ _ _).symm
  have f : fiber ((D i \ B i) ∪ (B i \ D i)) A = fiber (D i) A := by
    ext Y
    simp only [mem_fiber,mem_union,Finset.mem_sdiff,m,
      e]
    tauto
  rw [f,ite_eq_right e,sub_zero,abs_of_nonneg a.1]
  rfl

theorem certificate_witness (hp : Parameters p) :
    Certificate p t k ε η ↔
      ∃ l N, k ≤ l ∧ 0 < N ∧ budget p l N < margin p k ε η ∧
        ∃ F : Fin r → Family k, Cross t F ∧
          U p t k l N ε η + budget p l N < score p F := by
  constructor
  · rintro ⟨l,N,h,v,b,z⟩
    obtain ⟨F,f,e⟩ := Mn_realized hp t k
    exact ⟨l,N,h,v,b,F,f,z.trans_eq e.symm⟩
  rintro ⟨l,N,h,v,b,F,f,z⟩
  exact ⟨l,N,h,v,b,z.trans_le (score_le_Mn hp f)⟩
end Critical.Cert
