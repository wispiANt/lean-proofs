module
public import Critical.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert
namespace Critical.TwoRow
variable {r n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n} {S : Finset (Fin r)}
    {q ε η : ℝ}

theorem incidence_lock (U : Family n) (a : Fin n) (q : ℝ) :
    incidence U (wt n q) a = q*μ q (lock a U) := by
  let T := U.filter (fun X => a ∈ X)
  let Z := T.image (fun X => X.erase a)
  have e (X) (hX : X ∈ T) : insert a (X.erase a) = X := insert_erase (mem_filter.mp hX).2
  have w : lock a U = T ∪ Z := by
    ext X
    rw [mem_lock,mem_union]
    constructor
    · intro h
      by_cases f : a ∈ X
      · exact Or.inl (mem_filter.mpr ⟨by rwa [insert_eq_of_mem f] at h,f⟩)
      exact Or.inr (mem_image.mpr ⟨insert a X,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,erase_insert f⟩)
    rintro (b|b)
    · rw [insert_eq_of_mem (mem_filter.mp b).2]; exact (mem_filter.mp b).1
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp b
    rw [e _ hY]
    exact (mem_filter.mp hY).1
  have d : Disjoint T Z := by
    apply disjoint_left.mpr
    intro X hx h
    obtain ⟨Y,_,rfl⟩ := mem_image.mp h
    exact notMem_erase _ _ (mem_filter.mp hx).2
  change μ q T = _
  rw [w,μ,μ,sum_union d,sum_image (show Set.InjOn (fun X : PointSet n => X.erase a) ↑T from
    fun X hx Y hy v => (e X hx).symm.trans ((congrArg (insert a) v).trans (e Y hy))),
    ← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro X hX
  have h := (mem_filter.mp hX).2
  have h₁ := card_pos.mpr ⟨a,h⟩
  have h₂ := card_finset_fin_le X
  rw [card_erase_of_mem h,show n-(X.card-1) = n-X.card+1 by omega,
    pow_succ,show q^X.card = q^(X.card-1)*q by rw [← pow_succ,Nat.sub_add_cancel h₁]]
  ring

theorem allowance_mono (hp : Parameters p) (u : ∀ m, Right (D m)) (S : Finset (Fin r)) :
    Monotone (allowance p S D) := by
  intro a b h
  apply sum_le_sum
  intro m _
  rw [← incidence_lock,← incidence_lock]
  exact incidence_mono (u m) (fun _ => (wt_pos (hp.omit m) _ _).le) h

theorem hit_bound (hq : q ∈ Set.Ioo (0:ℝ) 1) (U : Family n) (A : PointSet n) :
    μ q U ≤ μ q (U ∩ Aᶜ.powerset) + ∑ a ∈ A, q*μ q (lock a U) := by
  let f := fun a => U.filter (fun X => a ∈ X)
  have v : U ⊆ U ∩ Aᶜ.powerset ∪ A.biUnion f := by
    intro X hX
    by_cases e : X ⊆ Aᶜ
    · exact mem_union_left _ (mem_inter.mpr ⟨hX,mem_powerset.mpr e⟩)
    obtain ⟨a,ha,b⟩ := not_subset.mp e
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,by simpa using b,mem_filter.mpr ⟨hX,ha⟩⟩)
  have e (a) : q*μ q (lock a U) = μ q (f a) := (incidence_lock U a q).symm
  simp_rw [e]
  have g : μ q (U ∩ Aᶜ.powerset ∪ A.biUnion f)+μ q ((U ∩ Aᶜ.powerset) ∩ A.biUnion f) =
      μ q (U ∩ Aᶜ.powerset) + μ q (A.biUnion f) := sum_union_inter
  linarith only [mass_mono hq v,g,mass_union_bound hq A f,(mass_mem hq
    ((U ∩ Aᶜ.powerset) ∩ A.biUnion f)).1]

theorem failure_count (hp : Parameters p) (e : share p S = ε) (A : PointSet n)
    (h : ∀ a ∈ A, allowance p S D a ≤ η*ε) :
    A.card*ε*(1-A.card*ε-η) ≤ failures p S D := by
  have y : (∑ m ∈ S, (1-p m)) = ε := e
  have g (m) (hm : m ∈ S) : A.card*(1-p m)*(1-A.card*ε) ≤ (1-μ (1-p m) (D m))+
      ∑ a ∈ A, (1-p m)*μ (1-p m) (lock a (D m)) := by
    have a := (hp.omit m).1
    have b := (share_bound hp hm).trans e.le
    have c := one_add_mul_le_pow (show -2 ≤ p m-1 by linarith [(hp.valid m).1]) A.card
    have f : (1-p m)*A.card*(p m)^A.card ≤ 1-(p m)^A.card := by
      clear c h
      induction A using Finset.induction_on with
      | empty => simp
      | @insert j A hj ih =>
        rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,pow_succ]
        have v := (hp.valid m).1
        linarith only [mul_le_mul_of_nonneg_right ih v.le,mul_nonneg a.le
          (sub_nonneg.mpr ((mul_le_of_le_one_left v.le (pow_le_one₀ v.le (hp.valid m).2.le (n := A.card))).trans (hp.valid m).2.le))]
    have v := hit_bound (hp.omit m) (D m) A
    have w := mass_mono (hp.omit m) (inter_subset_right (s₁ := D m) (s₂ := Aᶜ.powerset))
    rw [Face.free_mass] at w
    rw [show 1+(p m-1)=p m by ring] at c
    have l : 1-A.card*ε ≤ (p m)^A.card := by
      linarith only [c,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)]
    linarith only [v,w,f,mul_le_mul_of_nonneg_left l (mul_nonneg (Nat.cast_nonneg A.card) a.le)]
  have v := sum_le_sum g
  rw [← sum_mul,← mul_sum,y,sum_add_distrib,sum_comm (s := S) (t := A)] at v
  have w := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at w
  unfold allowance at w
  unfold failures
  linarith only [v,w]
end Critical.TwoRow
