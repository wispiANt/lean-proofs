module
public import CrossMany.Inactive
public import CrossMany.Disjoint
@[expose] public section
noncomputable section
open EF Finset Unequal
namespace CrossMany.Prefix
variable {r m k a l : ℕ} {E : Family m} {x X : PointSet m} {c : ℝ}
local notation "S₀" => suffix m k

open scoped Classical in
def choices (E : Family m) (a k l r : ℕ) (c : ℝ) (x : PointSet m) : Finset ℤ :=
  insert (-((r*l:ℕ):ℤ)) ((E.filter (fun X => X.card ≤ a+l ∧ Slim c k X ∧ X ∩ suffix m k = x)).image
    (fun X => (X.card:ℤ)-a))

def proposal (E : Family m) (a k l r : ℕ) (c : ℝ) (x : PointSet m) : ℤ :=
  (choices E a k l r c x).max' ⟨_,mem_insert_self _ _⟩

theorem floor_le : -((r*l:ℕ):ℤ) ≤ proposal E a k l r c x :=
  le_max' _ _ (mem_insert_self _ _)

theorem accepted (hx : X ∈ E) (sz : X.card ≤ a+l) (h : Slim c k X)
    (p : X ∩ S₀ = x) : (X.card:ℤ)-a ≤ proposal E a k l r c x := by
  classical
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr ⟨X,mem_filter.mpr ⟨hx,sz,h,p⟩,rfl⟩)

theorem witness (E : Family m) (a k l r : ℕ) (c : ℝ) (x : PointSet m) :
    proposal E a k l r c x = -((r*l:ℕ):ℤ) ∨
    ∃ X ∈ E, X.card ≤ a+l ∧ Slim c k X ∧ X ∩ suffix m k = x ∧
      (X.card:ℤ)-a = proposal E a k l r c x := by
  classical
  have e : proposal E a k l r c x ∈ choices E a k l r c x := max'_mem _ _
  rcases mem_insert.mp e with h|g
  · exact .inl h
  obtain ⟨Y,u,v⟩ := mem_image.mp g
  obtain ⟨h,s,t,p⟩ := mem_filter.mp u
  exact .inr ⟨Y,h,s,t,p,v⟩

theorem proposal_le : proposal E a k l r c x ≤ (l:ℤ) := by
  rcases witness E a k l r c x with h|⟨X,_,u,_,_,v⟩ <;> omega

theorem proposal_height (hr : Right E) (hd : Downward E) (km : k ≤ m) (room : k+r*l < a) :
    Heights.Height S₀ (proposal E a k l r c) := by
  intro x sub i hi
  by_cases mem : i ∈ x
  · rw [insert_eq_of_mem mem]; omega
  constructor
  · rcases witness E a k l r c x with h|⟨X,hx,sz,t,p,e⟩
    · rw [h]; exact floor_le
    have f := floor_le (E := E) (a := a) (k := k) (l := l) (r := r) (c := c) (x := x)
    have u : (X \ S₀).Nonempty := by
      have y := card_inter_add_card_sdiff X S₀
      have z := (card_le_card (inter_subset_right (s₁ := X) (s₂ := S₀))).trans_eq (card_suffix km)
      exact card_pos.mp (by omega)
    obtain ⟨j,hj⟩ := u
    obtain ⟨jX,js⟩ := mem_sdiff.mp hj
    have ji : j < i := by simp only [mem_suffix] at hi js; omega
    have ix : i ∉ X := fun v => mem (p ▸ mem_inter.mpr ⟨v,hi⟩)
    let Y := insert i (X.erase j)
    have y : Y ∈ E := hr X hx j jX i ji ix
    have cy : Y.card = X.card := by
      unfold Y
      rw [card_insert_of_notMem (by simp [ix]),card_erase_of_mem jX]
      omega
    have slim : Slim c k Y := by
      apply slim_subset t
      intro q hq
      obtain ⟨v,w⟩ := mem_sdiff.mp hq
      rcases mem_insert.mp v with rfl|g
      · contradiction
      exact (mem_erase.mp g).2
    have pat : Y ∩ S₀ = insert i x := by
      rw [← p]
      ext q
      simp only [Y,mem_inter,mem_insert,mem_erase]
      grind
    have g := accepted (r := r) y (by omega : Y.card ≤ a+l) slim pat
    omega
  rcases witness E a k l r c (insert i x) with h|⟨X,hx,sz,t,p,e⟩
  · have := floor_le (E := E) (a := a) (k := k) (l := l) (r := r) (c := c) (x := x)
    omega
  have ix : i ∈ X := (mem_inter.mp (p.symm ▸ mem_insert_self i x : i ∈ X ∩ S₀)).1
  have pat : X.erase i ∩ S₀ = x := by
    ext q
    have e' := Finset.ext_iff.mp p q
    simp only [mem_inter,mem_insert,mem_erase] at e' ⊢
    grind
  have g := accepted (a := a) (l := l) (r := r) (hd X hx (X.erase i) (erase_subset _ _))
    ((card_le_card (erase_subset _ _)).trans sz)
    (slim_subset t (sdiff_subset.trans (erase_subset _ _))) pat
  rw [card_erase_of_mem ix] at g
  omega
end CrossMany.Prefix

namespace CrossMany
open Prefix
variable {r n t k : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε s : ℝ}
    {a : Fin r → ℕ}
local notation "ℓ" => H r ε ^ 3
local notation "Y" => suffix (n+1) k
local notation "act" => ActiveRow (H r ε) (n+1)

open scoped Classical in
def heights (p : Fin r → ℝ) (θ ε : ℝ) (a : Fin r → ℕ) (G : Fin r → Family (n+1))
    (k : ℕ) (i : Fin r) (x : PointSet (n+1)) : ℤ :=
  if ActiveRow (H r ε) (n+1) (a i) then
    proposal (G i) (a i) k (H r ε^3) r (line p θ ε i) x else 0

local notation "D" => heights p θ ε a G k

theorem heights_range (i : Fin r) (x : PointSet (n+1)) :
    -((r*ℓ:ℕ):ℤ) ≤ D i x ∧ D i x ≤ ((ℓ:ℕ):ℤ) := by
  unfold heights
  split
  · exact ⟨floor_le,proposal_le⟩
  omega

namespace Deep
variable (h : Deep r ε p θ t n G a s)
include h
theorem height (hk : k ≤ H r ε^18) (i : Fin r) : Heights.Height Y (D i) := by
  by_cases hi : act (a i)
  · have z : D i = proposal (G i) (a i) k ℓ r (line p θ ε i) := by funext x; simp only [heights,hi,ite_true]
    rw [z]
    exact proposal_height (h.obs.right i) (h.obs.down i) (h.prefix_lt hk).le (h.room hk i hi)
  intro x _ j _; simp [heights,hi]

theorem feasible (hk : k ≤ H r ε^18) : Heights.Feasible Y D := by
  classical
  intro X sub dis
  by_cases low : ∃ i, D i (X i) = -((r*ℓ:ℕ):ℤ)
  · obtain ⟨i,e⟩ := low
    rw [← add_sum_erase _ _ (mem_univ i),e]
    have u := sum_le_sum (s := univ.erase i) fun j _ =>
      (heights_range (p := p) (θ := θ) (ε := ε) (a := a) (G := G) (k := k) j (X j)).2
    have v : ((univ.erase i).card:ℤ) ≤ r := by exact_mod_cast card_finset_fin_le (univ.erase i)
    rw [sum_const,nsmul_eq_mul] at u
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right v (Int.natCast_nonneg ℓ)]
  push Not at low
  have ex (i) : ∃ Z ∈ G i, Slim (line p θ ε i) k Z ∧ Z ∩ Y ⊆ X i ∧
      (Z.card:ℤ)-a i = D i (X i) := by
    by_cases hi : act (a i)
    · specialize low i
      simp only [heights,hi,ite_true] at low ⊢
      obtain ⟨Z,hz,_,sl,pat,e⟩ := (witness (G i) (a i) k ℓ r (line p θ ε i) (X i)).resolve_left low
      exact ⟨Z,hz,sl,pat.subset,e⟩
    obtain ⟨Z,hz,sz,sl,pat⟩ := h.inactive hk i hi
    exact ⟨Z,hz,sl,by rw [pat]; exact empty_subset _,by simp [sz,heights,hi]⟩
  choose Z mem sl pat eq using ex
  have b := slim_budget h.obs.right h.obs.union mem
    (h.slack.trans (sub_le_self _ (one_div_pos.mpr h.pos).le)) sl
    (fun i j ne => (dis i j ne).mono (pat i) (pat j))
  rw [← h.exhaust.1] at b
  simp_rw [← eq,sum_sub_distrib,sub_nonpos]
  exact_mod_cast b
end Deep
end CrossMany
