module

public import CrossBiased.Costs

@[expose] public section

open Finset
namespace CrossBiased
variable {n t L k l : ℕ} {R : Rows n} {p q : ℝ}

theorem eliminate_cost {x y A B : ℝ} (ht : 1 ≤ t) (he : L = t+k+l) (hb : 0 < B)
    (h₁ : ((L : ℝ)-k)*A*(y-B) ≤ (k+1 : ℝ)*x*B)
    (h₂ : ((L : ℝ)-l)*B*(x-A) ≤ (l+1 : ℝ)*y*A) :
    ((t : ℝ)-1)*x ≤ ((L : ℝ)-k)*A := by
  have e : (L : ℝ) = t+k+l := by exact_mod_cast he
  have hp : 0 < (L : ℝ)+1 := by positivity
  have hc : 0 ≤ (L : ℝ)-k := sub_nonneg.mpr (by exact_mod_cast (show k ≤ L by omega))
  apply le_of_mul_le_mul_left _ (mul_pos hp hb)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (l : ℝ)+1 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hc
  rw [e] at h₃ h₄ ⊢
  linarith only [h₃,h₄]

theorem rel_cost {x y A B z : ℝ}
    (hg : ((k : ℝ)+1)*(z-x) = ((L : ℝ)-k)*A)
    (h : z*(y-B) ≤ x*y) :
    ((L : ℝ)-k)*A*(y-B) ≤ (k+1 : ℝ)*x*B := by
  rw [← hg]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (k : ℝ)+1 by positivity)]

theorem price_lower (hd : Domain n t p q) (hw : Wins t p q R)
    (r : Representation t R) {Z : Point r.d} (hz : Recorded t r.S.card r.f Z)
    {a : Fin r.d} (ha : a.val = 0) (hk : r.f Z = k) (he : r.S.card = t+k+l) :
    let D := component t r.S.card r.f Z
    ((t : ℝ)-1)*mu p R.1 ≤ ((r.S.card : ℝ)-k)*leftCost p r.S.card k D ∧
    ((t : ℝ)-1)*mu q R.2 ≤ ((r.S.card : ℝ)-l)*rightCost q r.S.card l D a := by
  intro D
  have h : FlatSet r.f D a k := by
    refine ⟨fun _ hx => (recorded_at ha (component_height hx).1).1,
      fun _ hx => (component_height hx).2.symm.trans hk,fun _ hx => ?_⟩
    exact (recorded_at ha (component_height hx).1).2.1.symm.trans
      ((component_height hx).2.symm.trans hk)
  have ht := hd.1
  have b : Bias p q := ⟨hd.2.2.1,hd.2.2.2.2.1,hd.2.2.2.1,hd.2.2.2.2.2⟩
  have hD : D.Nonempty := by
    classical
    exact ⟨Z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,.refl⟩⟩
  obtain ⟨hA,hB⟩ := costs_pos b hD (show k ≤ r.S.card by omega) (show l ≤ r.S.card by omega) a
  have h₁ : mu p R.1 = weightSum r.S.card p r.f :=
    (congrArg (mu p) (congrArg Prod.fst r.rows)).trans (layout_weights _ _ r.outside t p q _).1
  have h₂ : mu q R.2 = secondSum t r.S.card q r.f :=
    (congrArg (mu q) (congrArg Prod.snd r.rows)).trans (layout_weights _ _ r.outside t p q _).2
  have opt (g : Heights r.d) (hg : Edges g) :
      weightSum r.S.card p g * secondSum t r.S.card q g ≤
        weightSum r.S.card p r.f * secondSum t r.S.card q r.f := by
    have hu := hw.2.2 (show score p q (layout t r.S r.e g) ∈ products n t p q from
      ⟨_,layout_cross t _ _ r.outside _ hg,rfl⟩)
    obtain ⟨hx,hy⟩ := layout_weights _ _ r.outside t p q g
    rwa [score,score,hx,hy,h₁,h₂] at hu
  have hR := opt _ (raise_edges (t := t) (L := r.S.card) ha r.edges r.earlier Z)
  have hL := opt _ (lower_edges (t := t) (L := r.S.card) ha r.edges r.earlier Z)
  have flip {x y z : ℝ} (e : x-y = z) : y = x-z := by linarith
  rw [flip (right_loss (q := q) h he)] at hR
  rw [flip (left_loss (p := p) (L := r.S.card) h),mul_comm,
    mul_comm (weightSum _ _ r.f)] at hL
  have h₃ := rel_cost (left_gain b.hp (show k < r.S.card by omega) h) hR
  have h₄ := rel_cost (right_gain b.hq (show l < r.S.card by omega) h he) hL
  rw [h₁,h₂]
  exact ⟨eliminate_cost ht he hB h₃ h₄,eliminate_cost ht (by omega) hA h₄ h₃⟩
end CrossBiased

namespace CrossBiased
open Finset
variable {n t k l : ℕ} {R : Rows n} {p q : ℝ} {A B C : Family n} {i : Fin n}

theorem retained (hd : Domain n t p q) (hw : Wins t p q (A,B))
    (hi : i ∈ active (A,B)) (hc : ∀ x ∈ A, i ∈ x → x ∈ C) :
    mu p A - mu p C ≤ q * mu p A := by
  have h := posterior hd hw hi
  have sub : on i A ⊆ on i C := fun _ hx =>
    mem_on.mpr (hc _ (mem_on.mp hx) (mem_insert_self _ _))
  have hp := hd.2.2.1
  have hp' := hd.2.2.2.1
  have hm : mu p (on i A) ≤ mu p (on i C) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (atom_pos hp hp' _ _).le)
  have hle : (1-q)*mu p A ≤ mu p C := by
    rw [section_mass i C p]
    exact h.trans ((mul_le_mul_of_nonneg_left hm hp.le).trans
      (le_add_of_nonneg_left (mul_nonneg (by linarith) (mu_nonneg hp hp' _))))
  linarith

theorem price_upper (hd : Domain n t p q) (hw : Wins t p q R)
    (r : Representation t R) {Z : Point r.d}
    {a : Fin r.d} (ha : a.val = 0) (hk : r.f Z = k) (he : r.S.card = t+k+l) :
    let D := component t r.S.card r.f Z
    leftCost p r.S.card k D ≤ q * mu p R.1 ∧ rightCost q r.S.card l D a ≤ p * mu q R.2 := by
  intro D
  have h : FlatSet r.f D a k := by
    refine ⟨fun _ hx => (recorded_at ha (component_height hx).1).1,
      fun _ hx => (component_height hx).2.symm.trans hk,fun _ hx => ?_⟩
    exact (recorded_at ha (component_height hx).1).2.1.symm.trans
      ((component_height hx).2.symm.trans hk)
  have hi : r.e a ∈ active R := by
    have hm : r.e a ∈ univ.map r.e := mem_map.mpr ⟨_,mem_univ _,rfl⟩
    rw [r.tail] at hm
    exact (mem_sdiff.mp hm).1
  have hi' : r.e a ∈ active (R.2,R.1) := by
    obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,x,fun e => hx e.symm⟩
  have H := layout_weights r.S r.e r.outside t p q
  constructor
  · rw [← left_loss h,← (H r.f).1,← (H (lower r.f D)).1,← congrArg Prod.fst r.rows]
    apply retained hd hw hi
    intro x hx hx'
    rw [congrArg Prod.fst r.rows] at hx
    have hn : traceOn r.e x ∉ D :=
      fun hX => h.absent _ hX (mem_filter.mpr ⟨mem_univ _,hx'⟩)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa only [layout,mem_filter,mem_univ,true_and,lower,if_neg hn] using hx
  · rw [← right_loss h he,← (H r.f).2,← (H (raise r.f a D)).2,← congrArg Prod.snd r.rows]
    apply retained hd.symm (wins_symm hw) hi'
    intro x hx hx'
    rw [congrArg Prod.snd r.rows] at hx
    have hn : a ∉ (traceOn r.e x)ᶜ := by simp [traceOn,hx']
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa only [layout,mem_filter,mem_univ,true_and,raise,hn,false_and,if_false] using hx

theorem budget_floor {x A : ℝ} (hp : p < 1/2) (hx : 0 < x)
    (hl : ((t : ℝ)-1)*x ≤ ((t : ℝ)+k)*A) (hu : A ≤ p*x) (ht : 1 ≤ t) :
    t-1 ≤ k := by
  have hs : (0 : ℝ) < t := by exact_mod_cast ht
  have h := hl.trans_lt (mul_lt_mul_of_pos_left (hu.trans_lt
    (mul_lt_mul_of_pos_right hp hx)) (by positivity))
  have he : (t : ℝ)-1 < ((t : ℝ)+k)*(1/2) := by
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [h]
  have h' : (t : ℝ) < (k : ℝ)+2 := by linarith
  have : t < k+2 := by exact_mod_cast h'
  omega

theorem recorded_window (hd : Domain n t p q) (hw : Wins t p q R)
    (r : Representation t R) {Z : Point r.d} (hz : Recorded t r.S.card r.f Z) :
    (t : ℤ)-1 ≤ r.f Z ∧ r.f Z ≤ (r.S.card : ℤ)-t-(t-1 : ℤ) := by
  obtain ⟨h₁,h₂⟩ := recorded_range hd hw r hz
  let k := (r.f Z).toNat
  let l := r.S.card-t-k
  have hk : r.f Z = k := by unfold k; omega
  have he : r.S.card = t+k+l := by unfold l; omega
  obtain ⟨a,ha,_⟩ := hz
  have hz' : Recorded t r.S.card r.f Z := ⟨a,ha,by assumption⟩
  obtain ⟨hx,hy⟩ := price_lower hd hw r hz' ha hk he
  obtain ⟨hu,hv⟩ := price_upper hd hw r ha hk he
  have hpos := wins_pos hd hw
  obtain ⟨ht,_,hp,hp',hq,hq'⟩ := hd
  have x := pos_of_mul_pos_left hpos (mu_nonneg hq hq' R.2)
  have y := pos_of_mul_pos_right hpos (mu_nonneg hp hp' R.1)
  rw [show (r.S.card : ℝ)-k = (t : ℝ)+l by rw [he]; push_cast; ring] at hx
  rw [show (r.S.card : ℝ)-l = (t : ℝ)+k by rw [he]; push_cast; ring] at hy
  have := budget_floor hq' x hx hu ht
  have := budget_floor hp' y hy hv ht
  omega
end CrossBiased

namespace CrossBiased
variable {n t : ℕ} {R : Rows n} {p q : ℝ}

theorem core_minimum (hd : Domain n t p q) (hw : Wins t p q R)
    (r : Representation t R) : 3*t-2 ≤ r.S.card ∧ 3*t ≤ (active R).card := by
  obtain ⟨Z,hz⟩ := r.flat
  have := recorded_window hd hw r hz
  have := r.two_tail
  have := r.support
  omega

theorem short_block (hd : Domain n t p q) (hn : n < 3*t) :
    ∃ w, IsGreatest (blocks n t p q) w ∧ IsGreatest (products n t p q) w ∧
      ∀ T : Rows n, Wins t p q T ↔ Block t T ∧ score p q T = w := by
  by_cases ht : t = 1
  · subst t
    exact ⟨_,star_maximum hd⟩
  apply block_of_shifted hd (by have := hd.1; omega)
  rintro ⟨A,B⟩ ha hb hw
  by_contra h
  obtain ⟨r⟩ := represent_nonblock hd hw ha hb h
  exact hn.not_ge ((core_minimum hd hw r).2.trans (card_finset_fin_le _))

theorem array_of_cutoffs (hd : Domain n t p q) (hw : Wins t p q R)
    (r : Representation t R)
    (hm : ((active R).card : ℝ) < 3/(7*(1-p-q)^2))
    (hcut : ∀ s : ℕ, r.S.card ≤ s → s ≤ (active R).card →
      s*(1-p-q) + (components t r.S.card r.f : ℝ)*((t : ℝ)-1) ≤
        3*s/(Real.sqrt (21*s+7)-4)) :
    Seed t p q (score p q R) R ∧ score p q R ∈ table n t p q := by
  apply r.seed
  obtain ⟨hl,ha⟩ := core_minimum hd hw r
  have hs := r.support
  have ht := r.two_tail
  refine ⟨by omega,hs.le.trans (card_finset_fin_le _),?_,hl,by omega,r.lower,r.upper,
    r.edges,r.earlier,r.flat,fun _ h => recorded_window hd hw r h,?_⟩
  · simpa only [hs] using hm
  · exact fun s hu hv => hcut s hu (hv.trans hs.le)
end CrossBiased
