module
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section
open Module Set
namespace Shore

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
  (b : Basis ι F V) (w : ι → ℕ)

/-- The coordinate of largest weight among nonzero coordinates. -/
def Leads (x : V) (i : ι) : Prop :=
  b.coord i x ≠ 0 ∧ ∀ j, b.coord j x ≠ 0 → w j ≤ w i

def pivots (S : Submodule F V) : Set ι := {i | ∃ x ∈ S, Leads b w x i}

theorem pivots_mono {S T : Submodule F V} (h : S ≤ T) :
    pivots b w S ⊆ pivots b w T := by
  rintro i ⟨x,hx,hi⟩
  exact ⟨x,h hx,hi⟩

variable [Fintype ι]
theorem leads_exists {x : V} (hx : x ≠ 0) : ∃ i, Leads b w x i := by
  classical
  have hn : (Finset.univ.filter fun i => b.coord i x ≠ 0).Nonempty := by
    by_contra h
    apply hx
    apply b.repr.injective
    ext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ w hn
  exact ⟨i,(Finset.mem_filter.mp hi).2, fun j hj =>
    hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

theorem card_pivots (hw : Function.Injective w) (S : Submodule F V) :
    Nat.card (pivots b w S) = finrank F S := by
  classical
  let P := ↥(pivots b w S)
  let : Fintype P := Fintype.ofFinite _
  let : Module.Finite F V := Module.Finite.of_basis b
  change Nat.card P = _
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · have he : ∀ i : P, ∃ x : S, Leads b w x.val i.val := by
      rintro ⟨i,x,hx,hi⟩
      exact ⟨⟨x,hx⟩,hi⟩
    choose v hv using he
    suffices LinearIndependent F v from this.fintype_card_le_finrank
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hi
    obtain ⟨k,hk,hm⟩ := Finset.exists_max_image
      (Finset.univ.filter fun j => g j ≠ 0) (fun j : P => w j.val)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have h := congrArg ((b.coord k.val).comp S.subtype) hg
    rw [map_sum, map_zero, Finset.sum_eq_single k] at h
    · rw [map_smul, smul_eq_mul] at h
      exact mul_ne_zero (Finset.mem_filter.mp hk).2 (hv k).1 h
    · intro j _ hj
      rw [map_smul, smul_eq_mul]
      by_cases hgj : g j = 0
      · rw [hgj, zero_mul]
      apply mul_eq_zero.mpr
      right
      by_contra hn
      exact hj (Subtype.ext (hw (le_antisymm
        (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgj⟩)) ((hv j).2 _ hn))))
    · simp
  · let f : S →ₗ[F] (P → F) := LinearMap.pi fun i => (b.coord i.val).comp S.subtype
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra h
      obtain ⟨i,hi⟩ := leads_exists b w (x := x.val) (fun e => h (Subtype.ext e))
      exact hi.1 (congrFun hx ⟨i,x.val,x.property,hi⟩)
    simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hf

section Weights
open Finset

private lemma small (s : Finset ℕ) (n : ℕ) (h : ∀ i ∈ s, i < n) :
    ∑ i ∈ s, 2^i < (2:ℕ)^n := by
  have e : ∑ i ∈ range n, 2^i + 1 = (2:ℕ)^n := by
    clear h
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; omega
  have hle : ∑ i ∈ s, (2:ℕ)^i ≤ ∑ i ∈ range n, 2^i :=
    sum_le_sum_of_subset fun i hi => mem_range.mpr (h i hi)
  omega

private lemma binary_inj : Function.Injective (fun s : Finset ℕ => ∑ i ∈ s, (2:ℕ)^i) := by
  intro s t he
  have aux (u v : Finset ℕ) (hd : Disjoint u v)
      (h : ∑ i ∈ u, (2:ℕ)^i = ∑ i ∈ v, 2^i) : u = ∅ := by
    by_contra hu
    obtain ⟨k,hk,hm⟩ := (u ∪ v).exists_max_image id
      ((nonempty_iff_ne_empty.mpr hu).mono subset_union_left)
    have step (a c : Finset ℕ) (d : Disjoint a c) (ha : k ∈ a)
        (hc : c ⊆ u ∪ v) : ∑ i ∈ c, (2:ℕ)^i < ∑ i ∈ a, 2^i := by
      refine lt_of_lt_of_le (small c k ?_) (single_le_sum (f := fun i => (2:ℕ)^i)
        (fun _ _ => Nat.zero_le _) ha)
      intro i hi
      exact lt_of_le_of_ne (hm i (hc hi)) (fun e => disjoint_left.mp d ha (e ▸ hi))
    rcases mem_union.mp hk with hk|hk
    · exact (step u v hd hk subset_union_right).ne h.symm
    · exact (step v u hd.symm hk subset_union_left).ne h
  have eq : ∑ i ∈ s \ t, (2:ℕ)^i = ∑ i ∈ t \ s, 2^i := by
    have hs := sum_sdiff (f := fun i => (2:ℕ)^i) (show s ∩ t ⊆ s from Finset.inter_subset_left)
    have ht := sum_sdiff (f := fun i => (2:ℕ)^i) (show s ∩ t ⊆ t from Finset.inter_subset_right)
    simp only [sdiff_inter_self_left, sdiff_inter_self_right] at hs ht
    exact Nat.add_right_cancel (hs.trans (he.trans ht.symm))
  have hd : Disjoint (s \ t) (t \ s) := by
    exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (aux _ _ hd eq))
    (sdiff_eq_empty_iff_subset.mp (aux _ _ hd.symm eq.symm))

variable {n p q : ℕ}
def wt (I : powersetCard (Fin n) p) : ℕ := ∑ i ∈ I.val, 2^i.val

theorem wt_injective : Function.Injective (wt (n := n) (p := p)) := by
  intro I J h
  have hi : Function.Injective (@Fin.val n) := Fin.val_injective
  apply Subtype.ext
  apply Finset.image_injective hi
  apply binary_inj
  dsimp only
  rw [sum_image hi.injOn, sum_image hi.injOn]
  exact h

end Weights

variable {n p q : ℕ} (e : Basis (Fin n) F V)
  {I : powersetCard (Fin n) p} {J : powersetCard (Fin n) q}
open exteriorPower

lemma basis_wedge (h : Disjoint I.val J.val) :
    ∃ c : F, c ≠ 0 ∧ wedge F V p q (e.exteriorPower p I) (e.exteriorPower q J) =
      c • e.exteriorPower (p+q) (powersetCard.disjUnion h) := by
  let u := (powersetCard.permOfDisjoint h).sign
  have he : wedge F V p q (e.exteriorPower p I) (e.exteriorPower q J) =
      u • e.exteriorPower (p+q) (powersetCard.disjUnion h) := by
    apply Subtype.ext
    rw [SetLike.val_smul_of_tower]
    simp_rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
      ← ExteriorAlgebra.basis_eq_coe_basis, ExteriorAlgebra.basis_mul_of_disjoint e I J h]
    rfl
  rcases Int.units_eq_one_or u with hu|hu
  · exact ⟨1,one_ne_zero,by rw [he,hu,one_smul,one_smul]⟩
  · refine ⟨-(1:F),neg_ne_zero.mpr one_ne_zero,?_⟩
    rw [he,hu,Units.neg_smul,one_smul]
    exact (neg_one_smul F _).symm

lemma wt_union (h : Disjoint I.val J.val) :
    wt (powersetCard.disjUnion h) = wt I + wt J := by
  unfold wt
  rw [powersetCard.coe_disjUnion, Finset.sum_disjUnion]

theorem leads_wedge {x : ⋀[F]^p V} {y : ⋀[F]^q V}
    (hx : Leads (e.exteriorPower p) wt x I)
    (hy : Leads (e.exteriorPower q) wt y J)
    (h : Disjoint I.val J.val) :
    Leads (e.exteriorPower (p+q)) wt (wedge F V p q x y) (powersetCard.disjUnion h) := by
  classical
  let a := e.exteriorPower p
  let b := e.exteriorPower q
  let d := e.exteriorPower (p+q)
  let z := powersetCard.disjUnion h
  let W := wedge F V p q
  have calcCoord (k : powersetCard (Fin n) (p+q)) (hk : wt z ≤ wt k) :
      d.coord k (W x y) = a.repr x I * (b.repr y J * d.coord k (W (a I) (b J))) := by
    let t := fun i j => a.repr x i * (b.repr y j * d.coord k (W (a i) (b j)))
    have onlyIJ (i j) (ht : t i j ≠ 0) : i = I ∧ j = J := by
      have hi := hx.2 i (fun he => ht (mul_eq_zero.mpr (.inl he)))
      have hj := hy.2 j (fun he => ht (mul_eq_zero.mpr (.inr (mul_eq_zero.mpr (.inl he)))))
      have hc : d.coord k (W (a i) (b j)) ≠ 0 := fun he =>
        ht (mul_eq_zero.mpr (.inr (mul_eq_zero.mpr (.inr he))))
      by_cases hd : Disjoint i.val j.val
      · obtain ⟨c,_,he⟩ := basis_wedge e hd
        change W (a i) (b j) = c • d (powersetCard.disjUnion hd) at he
        have heq : powersetCard.disjUnion hd = k := by
          by_contra hn
          apply hc
          rw [he, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
            ite_eq_right hn, smul_zero]
        rw [← heq, wt_union h, wt_union hd] at hk
        exact ⟨wt_injective (by omega), wt_injective (by omega)⟩
      · apply False.elim
        apply hc
        change d.coord k (wedge F V p q (e.exteriorPower p i) (e.exteriorPower q j)) = 0
        rw [wedge_apply_of_not_disjoint e hd, map_zero]
    calc
      _ = d.coord k (W (∑ i, a.repr x i • a i) (∑ j, b.repr y j • b j)) := by
        rw [a.sum_repr, b.sum_repr]
      _ = ∑ i, ∑ j, t i j := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          Finset.smul_sum, smul_eq_mul, t]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = t I J := by
        rw [Finset.sum_eq_single I]
        · exact Finset.sum_eq_single J (fun j _ hj => by
            by_contra hn; exact hj (onlyIJ I j hn).2) (by simp)
        · intro i _ hi
          apply Finset.sum_eq_zero
          intro j _
          by_contra hn
          exact hi (onlyIJ i j hn).1
        · simp
  obtain ⟨c,hc,he⟩ := basis_wedge e h
  change W (a I) (b J) = c • d z at he
  constructor
  · rw [calcCoord z le_rfl, he, map_smul, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    exact mul_ne_zero hx.1 (mul_ne_zero hy.1 hc)
  · intro k hk
    by_contra! hn
    apply hk
    rw [calcCoord k hn.le, he, map_smul, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, ite_eq_right (ne_of_apply_ne wt hn.ne), smul_zero, mul_zero, mul_zero]

end Shore
