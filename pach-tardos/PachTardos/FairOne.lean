module

public import PachTardos.Ignore

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

lemma fair_bound (hp : capped p) (hn : 1 ≤ n) (hc : cross 1 A B) :
    mass p A * mass p B ≤ 1/4 := by
  obtain ⟨X,Y,h⟩ := winner_exists p hn
  have hh (D : Family n) (hd : LST.Increasing D) : mass p D ≤ LST.μ (1/2) D := by
    rw [← uniform]
    exact monotone_mass (interior hp) (fun _ => by norm_num) (fun j => (hp.2 j).2) hd
  have h1 := hh X (h.increasing hp hn)
  have h2 := hh Y (h.symm.increasing hp hn)
  exact (h.maximal _ _ hc).trans ((mul_le_mul h1 h2 (h.symm.positive hp hn).le
    ((h.positive hp hn).le.trans h1)).trans (LST.endpoint n X Y h.feasible).1)

lemma fair_eq (hp : capped p) (hn : 1 ≤ n) :
    cross 1 A A ∧ mass p A = 1/2 ↔
    LST.Increasing A ∧ A = LST.dual A ∧ Depends (fair p) A := by
  constructor
  · rintro ⟨hc,he⟩
    have h : Winner p 1 A A := ⟨hc,fun X Y hxy => by rw [he]; linarith [fair_bound hp hn hxy]⟩
    have hi := h.increasing hp hn
    have h1 : mass p A ≤ LST.μ (1/2) A := by
      rw [← uniform]
      exact monotone_mass (interior hp) (fun _ => by norm_num) (fun j => (hp.2 j).2) hi
    obtain ⟨hl,hh⟩ := LST.endpoint n A A hc
    have hv : LST.μ (1/2) A = 1/2 := by nlinarith
    exact ⟨hi,(hh.mp (by rw [hv];norm_num)).2.2,fair_depends hp hi (he.trans hv.symm)⟩
  · rintro ⟨hi,hd,hf⟩
    have hc := LST.cross_dual hi
    rw [← hd] at hc
    refine ⟨hc,?_⟩
    have hh := LST.dual_sum A
    rw [← hd] at hh
    rw [hf.mass_eq (q := fun _ => 1/2) (fun _ h => mem_fair.mp h),uniform]
    linarith

lemma fair_shape (hp : capped p) (hn : 1 ≤ n) (hf : fair p ≠ ∅) :
    cross 1 A A ∧ mass p A = 1/2 ↔ shape p 1 A := by
  rw [fair_eq hp hn,shape,if_pos rfl,if_neg hf]
  constructor
  · rintro ⟨hi,hd,hh⟩
    refine ⟨A ∩ (fair p).powerset,inter_subset_right,?_,?_,?_⟩
    · ext X
      simp [cylinder,inter_subset_right]
      exact hh X
    · intro X hx Y hy hs
      exact mem_inter.mpr ⟨hi _ (mem_inter.mp hx).1 _ hs,mem_powerset.mpr hy⟩
    intro X hx
    have hX : X ∈ A ↔ Xᶜ ∉ A := (show X ∈ A ↔ X ∈ LST.dual A by rw [← hd]).trans LST.mem_dual
    have he : Xᶜ ∩ fair p = fair p \ X := by ext;simp [and_comm]
    simp only [mem_inter,mem_powerset,hx,sdiff_subset,and_true]
    rw [hX,hh Xᶜ,he]
  rintro ⟨D,_,rfl,hi,hd⟩
  refine ⟨?_,?_,depends_cylinder _ _⟩
  · intro X hx Y hs
    exact mem_filter.mpr ⟨mem_univ _,hi _ (mem_filter.mp hx).2 _ inter_subset_right
      (inter_subset_inter hs Subset.rfl)⟩
  ext X
  have he : Xᶜ ∩ fair p = fair p \ (X ∩ fair p) := by ext; simp;tauto
  simp only [LST.mem_dual,cylinder,mem_filter,mem_univ,true_and,he]
  exact hd _ inter_subset_right

lemma one_value (hp : capped p) (hi : top p a) (hc : cross 1 A A) :
    mass p A ≤ p a := by
  rcases (hp.2 a).2.eq_or_lt with e | e
  · have hh := fair_bound hp (by have := a.isLt; omega) hc
    rw [e]
    nlinarith
  nlinarith [(star_bound hp hi e hc).1,(hp.2 a).1]

lemma one_shape (hp : capped p) (hi : top p a) :
    cross 1 A A ∧ mass p A = p a ↔ shape p 1 A := by
  by_cases hf : fair p = ∅
  · have hl : p a < 1/2 :=
      lt_of_le_of_ne (hp.2 a).2 fun h => (fair_top hp hi).mpr h hf
    rw [shape,if_pos rfl,if_pos hf]
    constructor
    · rintro ⟨hc,he⟩
      obtain ⟨j,hj,hA,_⟩ := (star_bound hp hi hl hc).2 (by rw [he,sq])
      exact ⟨j,hj,hA⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨star_cross _,by rw [star_mass]; exact le_antisymm (hi j) (hj a)⟩
  rw [(fair_top hp hi).mp hf]
  exact fair_shape hp (by have := a.isLt;omega) hf
end PT
