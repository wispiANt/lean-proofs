module
public import Disjoint

@[expose] public noncomputable section
namespace Shore
open Set Module exteriorPower
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {n j : ℕ} (e : Basis (Fin n) F V)

def point (i : Fin n) : powersetCard (Fin n) 1 :=
  ⟨{i},Finset.card_singleton i⟩

def mark (j : ℕ) (i : Fin n) : ⋀[F]^j V →ₗ[F] ⋀[F]^(1+j) V :=
  wedge F V 1 j (e.exteriorPower 1 (point i))

lemma point_leads (i : Fin n) :
    Leads (e.exteriorPower 1) wt (e.exteriorPower 1 (point i)) (point i) := by
  constructor
  · rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
    exact one_ne_zero
  · intro k hk
    by_cases h : point i = k
    · rw [h]
    · exact (hk (by rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,
        ite_eq_right h])).elim

lemma killed_contains (i : Fin n) (U : Submodule F (⋀[F]^j V))
    (hu : U ≤ LinearMap.ker (mark e j i))
    (I : powersetCard (Fin n) j) (hi : I ∈ pivots (e.exteriorPower j) wt U) :
    i ∈ I.val := by
  obtain ⟨x,hx,h⟩ := hi
  by_contra hn
  have hd : Disjoint (point i).val I.val := Finset.disjoint_singleton_left.mpr hn
  have hz : mark e j i x = 0 := hu hx
  apply (leads_wedge e (point_leads e i) h hd).1
  unfold mark at hz
  rw [hz,map_zero]

theorem kernel_budget (W : Submodule F (⋀[F]^j V))
    (U : Fin n → Submodule F (⋀[F]^j V))
    (hw : ∀ i, U i ≤ W) (hu : ∀ i, U i ≤ LinearMap.ker (mark e j i)) :
    ∑ i, finrank F (U i) ≤ j * finrank F W := by
  classical
  let P := pivots (e.exteriorPower j) wt W
  have h (i : Fin n) : finrank F (U i) ≤ ∑ I : P, if i ∈ I.val.val then 1 else 0 := by
    rw [← card_pivots (e.exteriorPower j) wt wt_injective, Finset.sum_boole,
      Nat.cast_id, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    let f : ↥(pivots (e.exteriorPower j) wt (U i)) →
        ↥(Finset.univ.filter fun I : P => i ∈ I.val.val) := fun I =>
      ⟨⟨I.val,pivots_mono _ _ (hw i) I.property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,killed_contains e i _ (hu i) _ I.property⟩⟩
    exact Nat.card_le_card_of_injective f fun _ _ h' =>
      Subtype.ext (congrArg (fun x => x.val.val) h')
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_comm, ← card_pivots (e.exteriorPower j) wt wt_injective,
    Nat.card_eq_fintype_card,mul_comm]
  have a (I : P) : ∑ i : Fin n, (if i ∈ I.val.val then 1 else 0 : ℕ) = j := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    exact I.val.property
  simp_rw [a]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem rank_split {Z : Type*} [AddCommGroup Z] [Module F Z]
    (W : Submodule F V) [Module.Finite F W] (f : V →ₗ[F] Z) :
    finrank F (W.map f) +
      finrank F (LinearMap.range (W.subtype.domRestrict (LinearMap.ker (f.domRestrict W)))) =
      finrank F W := by
  have hin : Function.Injective (W.subtype.domRestrict (LinearMap.ker (f.domRestrict W))) :=
    fun _ _ hxy => Subtype.ext (Subtype.ext hxy)
  have a := LinearMap.finrank_range_of_inj hin
  have b := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict W f] at b
  exact (congrArg (finrank F (W.map f) + ·) a).trans b

theorem image_budget (W : Submodule F (⋀[F]^j V)) :
    (n-j) * finrank F W ≤ ∑ i, finrank F (W.map (mark e j i)) := by
  let _ : Module.Finite F (⋀[F]^j V) := Module.Finite.of_basis (e.exteriorPower j)
  let f := fun i => (mark e j i).domRestrict W
  let U := fun i => LinearMap.range (W.subtype.domRestrict (LinearMap.ker (f i)))
  have h := kernel_budget e W U (fun i _ ⟨x,hx⟩ => hx ▸ x.val.property)
    (fun i _ ⟨x,hx⟩ => hx ▸ (show mark e j i x.val.val = 0 from x.property))
  have eq (i : Fin n) : finrank F (W.map (mark e j i)) + finrank F (U i) = finrank F W := by
    exact rank_split W (mark e j i)
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at ht
  rw [Nat.sub_mul]
  omega

/-- Cross-multiplied comparison of the sums of projected and child ranks.
When k < n, the projected sum divided by choose(n,k+1) is at least the
child sum divided by choose(n,k). -/
theorem marked_comparison {k : ℕ} (b : Basis (Fin (n+1)) F V)
    (W : Submodule F (⋀[F]^(k+1) V))
    (Q : Fin (n+1) → Submodule F (⋀[F]^(k+1) V))
    (hw : ∀ i, Q i ≤ W) (hu : ∀ i, Q i ≤ LinearMap.ker (mark b (k+1) i)) :
    n.choose (k+1) * ∑ i, finrank F (Q i) ≤
      n.choose k * ∑ i, finrank F (W.map (mark b (k+1) i)) := by
  refine (Nat.mul_le_mul_left _ (kernel_budget b W Q hw hu)).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ (image_budget b W))
  rw [← Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.add_sub_add_right, Nat.mul_assoc]

end Shore
