module

public import ThreeWise.Unshift

@[expose] public section

open Finset
namespace ThreeWise
variable {n u : ℕ} {E F G : Family n}

theorem extreme_ready (hu : u < n) (h : Admissible u E F G)
    (hp : E.card*F.card*G.card = M n u) : Ready E := by
  have hh := product_bound hu (E := closure E) (F := F) (G := G)
    ⟨⟨_,(ready_closure h.1).2⟩,h.2.1,h.2.2.1,fun X hx Y hy Z hz => by
      obtain ⟨A,ha,hs⟩ := mem_closure.mp hx
      exact (card_le_card (union_subset_union (union_subset_union hs (Subset.refl Y))
        (Subset.refl Z))).trans (h.2.2.2 A ha Y hy Z hz)⟩
  have le : (closure E).card ≤ E.card := by
    by_contra! lt
    have ht := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right lt (card_pos.mpr h.2.1)) (card_pos.mpr h.2.2.1)
    omega
  exact (eq_of_subset_of_card_le (sub_closure E) le).symm ▸ ready_closure h.1

theorem Admissible.rotate (h : Admissible u E F G) : Admissible u F G E :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.rotate⟩

theorem product_equality (hu : u < n) (h : Admissible u E F G)
    (hp : E.card*F.card*G.card = M n u) :
    Canonical u E F G ∧ (Right E → Right F → Right G → ShiftForm u E F G) := by
  have he := extreme_ready hu h hp
  have hf := extreme_ready hu h.rotate (by simpa [mul_assoc,mul_comm,mul_left_comm] using hp)
  have hg := extreme_ready hu h.rotate.rotate (by simpa [mul_assoc,mul_comm,mul_left_comm] using hp)
  refine ⟨?_,fun re rf rg => (shifted_product hu ⟨re,he.1,he.2⟩ ⟨rf,hf.1,hf.2⟩ ⟨rg,hg.1,hg.2⟩ h.2.2.2).2.mp hp⟩
  refine reduce_three (u := u) (fun A B C => A.card*B.card*C.card = M n u → Canonical u A B C)
    ?_ ?_ he hf hg h.2.2.2 hp
  · intro A B C ha hb hc hh eq
    exact ((shifted_product hu ha hb hc hh).2.mp eq).canonical
  · intro A B C ha hb hc hh x y _ ih eq
    obtain ⟨l,a,b,c,hp',hv,V,heq,e,f,g⟩ := ih (by simpa using eq)
    have hs := (mem_params.mp hp').1
    obtain ⟨W,hw,e',f',g'⟩ := unshift hh ha.1 hb.1 hc.1 (by omega) hu e f g
    exact ⟨l,a,b,c,hp',hv,W,hw.trans heq,e',f',g'⟩

/-- The complete three-family bound, attainment, and all equality cases. -/
theorem theorem2 : Theorem2 := by
  intro n u hu
  refine ⟨product_attainment hu,?_⟩
  intro E F G h
  exact ⟨product_bound hu h,⟨fun eq => (product_equality hu h eq).1,
    fun hc => (canonical_attains hu hc).2⟩,
    fun he hf hg eq => (product_equality hu h eq).2 he hf hg⟩

end ThreeWise
