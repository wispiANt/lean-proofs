module

public import CrossBiased.Exchange

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace CrossBiased
variable {n t d L : ℕ} {R : Rows n} {p q : ℝ} {A B : Family n}
    {f : Heights d} {X Z : Point d}

def parts (t L : ℕ) (f : Heights d) :=
  (univ.filter (Recorded t L f)).image (component t L f)

theorem component_eq (h : X ∈ component t L f Z) :
    component t L f X = component t L f Z := by
  have hr := (mem_filter.mp h).2
  have hs : Symmetric (adj t L f) := by
    rintro _ _ ⟨a,b,c,e⟩
    exact ⟨b,a,c.symm,by rwa [add_comm]⟩
  letI : Std.Symm (adj t L f) := ⟨fun _ _ h => hs h⟩
  have h' := symm_of _ hr
  ext Y
  simp only [component,mem_filter]
  exact and_congr_right fun _ => ⟨fun h => hr.trans h,fun h => h'.trans h⟩

theorem parts_disjoint (t L : ℕ) (f : Heights d) :
    (↑(parts t L f) : Set (Family d)).PairwiseDisjoint id := by
  intro D hD E hE hne
  apply disjoint_left.mpr
  intro X hx hy
  obtain ⟨U,_,rfl⟩ := mem_image.mp hD
  obtain ⟨V,_,rfl⟩ := mem_image.mp hE
  exact hne ((component_eq hx).symm.trans (component_eq hy))

theorem parts_pos (h : Recorded t L f Z) : 0 < components t L f := by
  rw [component_count]
  exact card_pos.mpr ((show (univ.filter (Recorded t L f)).Nonempty from
    ⟨Z,mem_filter.mpr ⟨mem_univ _,h⟩⟩).image _)

theorem sliced_exchange {S : Point n} {i : Fin n}
    (hd : Domain n t p q) (hw : Wins t p q (A,B)) (hs : Core S A)
    (hi : i ∈ active (A,B)) (g : Family d → Family n) (key : Point n → Point d)
    (sub : ∀ D ∈ parts t L f, ∀ x ∈ g D, x ∈ A ∧ key x ∈ D ∧ i ∉ x ∧
      ∀ j ∈ S, j ∈ x → insert i (x.erase j) ∉ A)
    (cost : ∀ Z, Recorded t L f Z →
      ((t : ℝ)-1)*mu p A ≤ moment p (g (component t L f Z)) S) :
    (S.card : ℝ)*(1-q)*mu p A + (components t L f : ℝ)*(((t : ℝ)-1)*mu p A)
      ≤ moment p A S := by
  let P := parts t L f
  have hdis : (P : Set (Family d)).PairwiseDisjoint g := by
    intro D hD E hE hne
    exact disjoint_left.mpr (fun x hx hy => disjoint_left.mp
      (parts_disjoint t L f hD hE hne) (sub _ hD x hx).2.1 (sub _ hE x hy).2.1)
  have hsum : (components t L f : ℝ)*(((t : ℝ)-1)*mu p A) ≤ moment p (P.biUnion g) S := by
    rw [show components t L f = P.card from component_count _ _ _,← nsmul_eq_mul,
      ← sum_const,moment,sum_biUnion hdis]
    apply sum_le_sum
    intro D hD
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hD
    exact cost Z (mem_filter.mp hZ).2
  apply le_trans (add_le_add le_rfl hsum)
  apply exchange_total hd hw hs hi
  · intro x hx
    obtain ⟨D,hD,hx⟩ := mem_biUnion.mp hx
    exact (sub D hD x hx).1
  · intro x hx
    obtain ⟨D,hD,hx⟩ := mem_biUnion.mp hx
    exact (sub D hD x hx).2.2

theorem lost_mass (hd : Domain n t p q) (A B : Family n) :
    mu p A - mu p B ≤ mu p (A \ B) := by
  have h : A ⊆ (A \ B) ∪ B := by rw [sdiff_union_self_eq_union]; exact subset_union_left
  rw [sub_le_iff_le_add,mu,mu,mu,← sum_union disjoint_sdiff.symm]
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (atom_pos hd.2.2.1 hd.2.2.2.1 _ _).le)

theorem layer_moment (p : ℝ) (A : Family n) (S : Point n) (k : ℕ)
    (h : ∀ x ∈ A, (x ∩ S).card + k = S.card) :
    moment p A S = ((S.card : ℝ)-k)*mu p A := by
  rw [moment,mu,mul_sum]
  apply sum_congr rfl
  intro x hx
  congr 1
  exact eq_sub_iff_add_eq.mpr (by exact_mod_cast h x hx)

namespace Representation
variable (r : Representation t R)

def lossA (D : Family r.d) := R.1 \ (layout t r.S r.e (CrossBiased.lower r.f D)).1
def lossB (a : Fin r.d) (D : Family r.d) := R.2 \ (layout t r.S r.e (raise r.f a D)).2

theorem memA (x : Point n) : x ∈ R.1 ↔
    (r.S.card : ℤ) - r.f (traceOn r.e x) ≤ (x ∩ r.S).card := by
  rw [congrArg Prod.fst r.rows]
  simp [layout]

theorem memB (x : Point n) : x ∈ R.2 ↔
    (t : ℤ) + r.f (traceOn r.e x)ᶜ ≤ (x ∩ r.S).card := by
  rw [congrArg Prod.snd r.rows]
  simp [layout]

theorem lostA {D : Family r.d} {x : Point n} (h : x ∈ r.lossA D) :
    traceOn r.e x ∈ D ∧ ((x ∩ r.S).card : ℤ) = r.S.card - r.f (traceOn r.e x) := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp h
  rw [r.memA] at hx
  have hn := mt (fun h => mem_filter.mpr ⟨mem_univ _, h⟩) hn
  simp only [CrossBiased.lower] at hn
  split at hn
  · exact ⟨by assumption,by omega⟩
  · contradiction

theorem lostB {D : Family r.d} {x : Point n} {a : Fin r.d} (h : x ∈ r.lossB a D) :
    (a ∈ (traceOn r.e x)ᶜ ∧ ((traceOn r.e x)ᶜ).erase a ∈ D) ∧
      ((x ∩ r.S).card : ℤ) = t + r.f (traceOn r.e x)ᶜ := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp h
  rw [r.memB] at hx
  have hn := mt (fun h => mem_filter.mpr ⟨mem_univ _, h⟩) hn
  simp only [raise] at hn
  split at hn
  · exact ⟨by assumption,by omega⟩
  · contradiction

theorem exchange {j : Fin n} {x : Point n} (a : Fin r.d) (hj : j ∈ r.S) (hx : j ∈ x) :
    let z := insert (r.e a) (x.erase j)
    traceOn r.e z = insert a (traceOn r.e x) ∧
    (z ∩ r.S).card + 1 = (x ∩ r.S).card := by
  constructor
  · ext i
    have hij : r.e i ≠ j := fun h => r.outside i (h.symm ▸ hj)
    simp [traceOn,hij]
  · rw [insert_inter_of_notMem (r.outside a),erase_inter]
    exact card_erase_add_one (mem_inter.mpr ⟨hx,hj⟩)

theorem lossA_sub {a : Fin r.d} (ha : a.val = 0)
    (D : Family r.d) (hD : D ∈ parts t r.S.card r.f) (x : Point n) (hx : x ∈ r.lossA D) :
    x ∈ R.1 ∧ traceOn r.e x ∈ D ∧ r.e a ∉ x ∧
      ∀ j ∈ r.S, j ∈ x → insert (r.e a) (x.erase j) ∉ R.1 := by
  obtain ⟨Z,_,rfl⟩ := mem_image.mp hD
  obtain ⟨h₁,h₂⟩ := r.lostA hx
  obtain ⟨hn,he,_⟩ := recorded_at ha (component_height h₁).1
  refine ⟨(mem_sdiff.mp hx).1,h₁,by simpa [traceOn] using hn,?_⟩
  intro j hj hjx
  obtain ⟨hu,hv⟩ := r.exchange a hj hjx
  rw [r.memA,hu,← he]
  omega

theorem lossB_sub {a : Fin r.d} (ha : a.val = 0)
    (D : Family r.d) (hD : D ∈ parts t r.S.card r.f) (x : Point n) (hx : x ∈ r.lossB a D) :
    x ∈ R.2 ∧ ((traceOn r.e x)ᶜ).erase a ∈ D ∧ r.e a ∉ x ∧
      ∀ j ∈ r.S, j ∈ x → insert (r.e a) (x.erase j) ∉ R.2 := by
  obtain ⟨Z,_,rfl⟩ := mem_image.mp hD
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := r.lostB hx
  have he := (recorded_at ha (component_height h₁).1).2.1
  rw [insert_erase h₀] at he
  refine ⟨(mem_sdiff.mp hx).1,h₁,by simpa [traceOn] using h₀,?_⟩
  intro j hj hjx
  obtain ⟨hu,hv⟩ := r.exchange a hj hjx
  have e : (insert a (traceOn r.e x))ᶜ = ((traceOn r.e x)ᶜ).erase a := by
    ext i; simp
  rw [r.memB,hu,e,he]
  omega
end Representation
end CrossBiased
