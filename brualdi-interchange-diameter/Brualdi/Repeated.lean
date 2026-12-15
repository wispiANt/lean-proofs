module

public import Brualdi.Blowup
public import Brualdi.Antipodal

@[expose] public section

namespace BipartiteFeedback

/-- Replace each row by b copies and each column by d copies. -/
def repeatBoard {r c : ℕ} (A : Board r c) (b d : ℕ) : Board (r*b) (c*d) :=
  fun i x => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm x).1

/-- A decomposition transports along any bijections of row and column labels. -/
theorem reindex_decomposition {R C R' C' : Type}
    [DecidableEq R] [DecidableEq C] [DecidableEq R'] [DecidableEq C']
    (A : R → C → ℤ) (e : R' ≃ R) (f : C' ≃ C)
    (h : A ∈ AddSubmonoid.closure (alternatingRects A)) :
    (fun i x => A (e i) (f x)) ∈
      AddSubmonoid.closure (alternatingRects (fun i x => A (e i) (f x))) := by
  let K := AddSubmonoid.closure (alternatingRects (fun i x => A (e i) (f x)))
  refine AddSubmonoid.closure_induction
    (motive := fun M _ => (fun i x => M (e i) (f x)) ∈ K)
    ?_ K.zero_mem (fun _ _ _ _ u v => K.add_mem u v) h
  rintro M ⟨i,j,x,y,hix,hiy,hjx,hjy,rfl⟩
  apply AddSubmonoid.subset_closure
  refine ⟨e.symm i, e.symm j, f.symm x, f.symm y,
    by simpa using hix, by simpa using hiy, by simpa using hjx, by simpa using hjy, ?_⟩
  funext a t
  obtain ⟨u, rfl⟩ := e.symm.surjective a
  obtain ⟨v, rfl⟩ := f.symm.surjective t
  simp [signRect, signCell]

private theorem repeat_sign_sum {I : Type} [Fintype I] (f g : I → Bool)
    (anti : ∀ i, f i ≠ g i)
    (h : ∑ i, (f i).toNat = ∑ i, (g i).toNat) :
    ∑ i, (if f i then (1 : ℤ) else -1) = 0 := by
  have eq (i : I) : (if f i then (1 : ℤ) else -1) =
      ((f i).toNat : ℤ) - (g i).toNat := by
    have hi := anti i
    cases e : f i <;> cases u : g i <;> simp_all
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, h, sub_self]

private theorem repeat_cover {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (S : R → C → ℤ) (sign : ∀ i x, S i x = 1 ∨ S i x = -1)
    (row : ∀ i, ∑ x, S i x = 0) (col : ∀ x, ∑ i, S i x = 0)
    (k t : ℕ) (hr : Fintype.card R = 2 * (k+1))
    (ht : k*(k-1) ≤ t ∨ ∃ u v : ℕ, t = u*k + v*(k+1)) :
    t • S ∈ AddSubmonoid.closure (alternatingRects S) := by
  rcases ht with ht | ⟨u,v,rfl⟩
  · exact eventual_covers S sign row col k hr t ht
  obtain ⟨h₁,h₂⟩ := consecutive_covers S sign row col k hr
  let K := AddSubmonoid.closure (alternatingRects S)
  rw [add_smul, mul_smul, mul_smul]
  exact K.add_mem (K.nsmul_mem h₁ u) (K.nsmul_mem h₂ v)

/-- Either base dimension can supply the two consecutive cover multiplicities.
All sufficiently large products of repetition counts work. -/
theorem repeated_antipodal (r c k b d : ℕ)
    (hr : r = 2 * (k+1) ∨ c = 2 * (k+1))
    (ht : k*(k-1) ≤ b*d ∨ ∃ u v : ℕ, b*d = u*k + v*(k+1))
    (A B : Board r c) (anti : ∀ i x, A i x ≠ B i x) (hm : SameMargins A B) :
    ∃ n, SwitchPath (repeatBoard A b d) (repeatBoard B b d) n ∧
      4*n = (r*b)*(c*d) ∧
      ∀ j, SwitchPath (repeatBoard A b d) (repeatBoard B b d) j → n ≤ j := by
  let S := fun i x => if A i x then (1 : ℤ) else -1
  have sign (i x) : S i x = 1 ∨ S i x = -1 := by
    unfold S
    split <;> simp
  have row (i) : ∑ x, S i x = 0 :=
    repeat_sign_sum (A i) (B i) (anti i) (hm.1 i)
  have col (x) : ∑ i, S i x = 0 :=
    repeat_sign_sum (fun i => A i x) (fun i => B i x) (fun i => anti i x) (hm.2 x)
  have cov : (b*d) • S ∈ AddSubmonoid.closure (alternatingRects S) := by
    rcases hr with hr | hc
    · exact repeat_cover S sign row col k (b*d) (by simpa using hr) ht
    · have h := repeat_cover (fun x i => S i x) (fun x i => sign i x) col row k
        (b*d) (by simpa using hc) ht
      exact transpose_cover _ h
  have lift := product_lift S sign b d cov
  have anti' (i x) : repeatBoard A b d i x ≠ repeatBoard B b d i x := anti _ _
  obtain ⟨n, p, hn⟩ := (antipodal_iff _ _ anti').mpr
    (reindex_decomposition _ finProdFinEquiv.symm finProdFinEquiv.symm lift)
  have he := Nat.le_antisymm hn (antipodal_lower anti' p)
  refine ⟨n, p, he, ?_⟩
  intro j q
  have := antipodal_lower anti' q
  omega

end BipartiteFeedback
