module
public import AsymmetricCovering.PrefixPack
public import AsymmetricCovering.OuterFinite

/-! Reindex each outer witness separately before applying the parity lift. -/
@[expose] public section
namespace AsymmetricCovering.Prefix
open Finset
open scoped Classical symmDiff
noncomputable section
variable {D K : Type} [Fintype D] [DecidableEq D] [CommRing K] [DecidableEq K]
  [Fintype K] {t R : ℕ}

def check (f : Word t → K) (v : D → K) (x : Blocks D t) (j : Fin R) : K :=
  ∑ i, f (x i) * v i ^ j.val

def centers (A : Finset (Finset D)) (f : Word t → K) (v : D → K) (s : Fin R → K) :=
  univ.filter fun y => shape y ∈ A ∧ check f v y = s

def hit (A : Finset (Finset D)) (f : Word t → K) (v : D → K) (R : ℕ) (x : Blocks D t) :=
  univ.filter fun s : Fin R → K => ∃ y ∈ centers A f v s, reaches x y R

theorem hit_count (A : Finset (Finset D)) (f : Word t → K) (v : D → K)
    (hv : ∀ i j, i ≠ j → IsUnit (v j - v i)) (R : ℕ) (x : Blocks D t)
    (hx : ¬ Liu.missed A R (shape x)) :
    ∃ S : Finset D, S.card = R ∧ ∏ i ∈ S, (upLabels f (x i)).card ≤ (hit A f v R x).card := by
  unfold Liu.missed at hx
  obtain ⟨a,ha,hr⟩ := not_not.mp hx
  let S := shape x ∆ a
  refine ⟨S,hr,?_⟩
  let e : Fin R ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hr : Fintype.card ↥S = R)).symm
  let U := {d : D // d ∉ S}
  let k := Fintype.card U
  let E : Fin R ⊕ Fin k ≃ D :=
    (Equiv.sumCongr e (Fintype.equivFin U).symm).trans (Equiv.sumCompl (· ∈ S))
  let B : Set ((Fin R ⊕ Fin k) → ℕ) := {p | univ.filter (fun d => p (E.symm d) = 1) ∈ A}
  have he (i : Fin R) : E (.inl i) ∈ S := (e i).property
  have hn (i : Fin k) : E (.inr i) ∉ S := ((Fintype.equivFin U).symm i).property
  have ha' : Sum.elim (fun i => 1 - parity (x ∘ E) (.inl i))
      (fun i => parity (x ∘ E) (.inr i)) ∈ B := by
    suffices (univ.filter fun d => Sum.elim (fun i => 1 - parity (x ∘ E) (.inl i))
      (fun i => parity (x ∘ E) (.inr i)) (E.symm d) = 1) = a from by simpa only [B,Set.mem_ofPred_eq,this] using ha
    rw [Finset.ext_iff]
    intro d
    obtain ⟨i,rfl⟩ := E.surjective d
    cases i with
    | inl i =>
      have hh := he i
      simp only [S,mem_symmDiff,shape,mem_filter,mem_univ,true_and] at hh
      rw [mem_filter]
      simp only [mem_univ,true_and,Equiv.symm_apply_apply,Sum.elim_inl,parity,
        Function.comp_apply]
      by_cases hd : E (.inl i) ∈ a <;> simp [hd] at hh ⊢ <;> omega
    | inr i =>
      have hh := hn i
      simp only [S,mem_symmDiff,shape,mem_filter,mem_univ,true_and] at hh
      rw [mem_filter]
      simp only [mem_univ,true_and,Equiv.symm_apply_apply,Sum.elim_inr,parity,
        Function.comp_apply]
      tauto
  have hprod : (∏ i ∈ S, (upLabels f (x i)).card) =
      ∏ i : Fin R, (upLabels f ((x ∘ E) (.inl i))).card := by
    rw [← prod_attach]
    exact (Equiv.prod_comp e (fun d => (upLabels f (x d.val)).card)).symm
  rw [hprod]
  apply parity_lift f (v ∘ E) _ _ B ha'
  · intro y hy hs hd
    let z := y ∘ E.symm
    have ha'' : shape z ∈ A := hy
    have heq : check (R := R) f v z = syndrome f (v ∘ E) y := by
      funext j
      exact (Fintype.sum_equiv E _ _ fun i => by simp [z]).symm
    refine mem_filter.mpr ⟨mem_univ _,z,mem_filter.mpr ⟨mem_univ _,ha'',heq⟩,?_,?_⟩
    · intro d
      simpa [z] using hs (E.symm d)
    · rw [← hd]
      exact (Fintype.sum_equiv E _ _ fun i => by simp [z]).symm
  · intro i j hij
    exact hv _ _ (E.injective.ne (fun h => hij.ne (Sum.inl.inj h)))

end
end AsymmetricCovering.Prefix
