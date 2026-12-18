module

public import ThreeWise.Shift

@[expose] public section

open Finset
namespace ThreeWise
variable {n u : ℕ} {E F G : Family n} {x y : Fin n}

def weight (E : Family n) := ∑ X ∈ E, ∑ i ∈ X, (n-i.val)

private theorem decreases (E : Family n) (h : x < y) :
    weight (compress x y E) ≤ weight E ∧
      (weight (compress x y E) = weight E → compress x y E = E) := by
  have ht (X : Finset (Fin n)) :
      move E x y X = X ∨
        (∑ i ∈ move E x y X, (n-i.val)) < ∑ i ∈ X, (n-i.val) := by
    unfold move
    split
    · next he =>
      right
      rw [sw_eq he.1 he.2.1,sum_insert (by simp [he.2.1]),
        ← sum_erase_add _ _ he.1]
      omega
    exact Or.inl rfl
  have hh (X : Finset (Fin n)) (_ : X ∈ E) :
      (∑ i ∈ move E x y X, (n-i.val)) ≤ ∑ i ∈ X, (n-i.val) := by
    rcases ht X with he|he
    · rw [he]
    exact he.le
  unfold weight compress
  rw [sum_image (move_inj _ _ _)]
  refine ⟨sum_le_sum hh,fun he => ?_⟩
  have eq (X : Finset (Fin n)) (hx : X ∈ E) : move E x y X = X := by
    exact (ht X).resolve_right (fun hlt => (sum_lt_sum hh ⟨X,hx,hlt⟩).ne he)
  exact (image_congr eq).trans (by simp)

theorem fixed_right (h : ∀ x y : Fin n, x < y → compress x y E = E) : Right E := by
  intro X hx i hi j hij hj
  by_contra he
  have ht : X ∈ compress i j E := by rwa [h i j hij]
  exact he (by rw [← sw_eq hi hj]; exact ((compress_mem.mp ht).2.1 hi).2)

def Ready (E : Family n) := Down E ∧ ∅ ∈ E

theorem Ready.preserve (h : Ready E) (x y : Fin n) : Ready (compress x y E) :=
  ⟨compress_down h.1 _ _,compress_empty h.2 _ _⟩

theorem reduce_three (P : Family n → Family n → Family n → Prop)
    (base : ∀ E F G, Normal E → Normal F → Normal G → Cross u E F G → P E F G)
    (back : ∀ E F G, Ready E → Ready F → Ready G → Cross u E F G →
      ∀ x y : Fin n, x < y → P (compress x y E) (compress x y F) (compress x y G) → P E F G)
    (he : Ready E) (hf : Ready F) (hg : Ready G) (hc : Cross u E F G) : P E F G := by
  suffices ∀ m, ∀ E F G, Ready E → Ready F → Ready G → Cross u E F G →
      weight E+weight F+weight G < m → P E F G from
    this _ E F G he hf hg hc (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro A B C ha hb hd hh hm
    by_cases hs : ∀ x y : Fin n, x < y →
        compress x y A = A ∧ compress x y B = B ∧ compress x y C = C
    · exact base A B C ⟨fixed_right fun x y h => (hs x y h).1,ha.1,ha.2⟩
        ⟨fixed_right fun x y h => (hs x y h).2.1,hb.1,hb.2⟩
        ⟨fixed_right fun x y h => (hs x y h).2.2,hd.1,hd.2⟩ hh
    push Not at hs
    obtain ⟨x,y,hxy,bad⟩ := hs
    refine back A B C ha hb hd hh x y hxy (ih _ _ _ (ha.preserve _ _) (hb.preserve _ _)
      (hd.preserve _ _) (compress_cross hh x y) ?_)
    obtain ⟨la,ea⟩ := decreases A hxy
    obtain ⟨lb,eb⟩ := decreases B hxy
    obtain ⟨lc,ec⟩ := decreases C hxy
    by_contra! ht
    exact bad (ea (by omega)) (eb (by omega)) (ec (by omega))

def closure (E : Family n) := E.biUnion Finset.powerset

@[simp] theorem mem_closure {X : Finset (Fin n)} : X ∈ closure E ↔ ∃ Y ∈ E, X ⊆ Y := by
  simp [closure]

theorem sub_closure (E : Family n) : E ⊆ closure E :=
  fun X hx => mem_closure.mpr ⟨X,hx,Subset.refl _⟩

theorem ready_closure (he : E.Nonempty) : Ready (closure E) := by
  obtain ⟨A,ha⟩ := he
  refine ⟨?_,mem_closure.mpr ⟨A,ha,empty_subset _⟩⟩
  intro X hx Y hy
  obtain ⟨Z,hz,hs⟩ := mem_closure.mp hx
  exact mem_closure.mpr ⟨Z,hz,hy.trans hs⟩

theorem cross_closure (hc : Cross u E F G) : Cross u (closure E) (closure F) (closure G) := by
  intro X hx Y hy Z hz
  obtain ⟨A,ha,hx⟩ := mem_closure.mp hx
  obtain ⟨B,hb,hy⟩ := mem_closure.mp hy
  obtain ⟨C,hc',hz⟩ := mem_closure.mp hz
  exact (card_le_card (union_subset_union (union_subset_union hx hy) hz)).trans (hc A ha B hb C hc')

theorem product_bound (hu : u < n) (h : Admissible u E F G) :
    E.card*F.card*G.card ≤ M n u := by
  have sub (A : Family n) := card_le_card (sub_closure A)
  refine (Nat.mul_le_mul (Nat.mul_le_mul (sub E) (sub F)) (sub G)).trans ?_
  refine reduce_three (u := u) (fun A B C => A.card*B.card*C.card ≤ M n u) ?_ ?_
    (ready_closure h.1) (ready_closure h.2.1) (ready_closure h.2.2.1) (cross_closure h.2.2.2)
  · exact fun _ _ _ ha hb hc hh => (shifted_product hu ha hb hc hh).1
  · intro A B C _ _ _ _ x y _ hh
    simpa using hh

end ThreeWise
