module

public import CrossUniform.Cutoff

@[expose] public section

open Finset
namespace CrossUniform.Orders
variable {n M N h v a b : ℕ} {P Q : ℕ → Fin n} {R : ℚ}

structure Block (M h v : ℕ) (P : ℕ → Fin n) (R : ℚ) : Prop where
  labels : Distinct M P
  size : M = 2*v+1+h
  rate : 1 < R
  critical : R*(v*(v+1 : ℚ)) ≤ ((M:ℚ)-v)*(M-v-1)
  single : h = 0 → v = 0

def covered (a : ℕ) (D : Finset (Fin n) → Prop) (X : Finset (Fin n)) :=
  ∃ Y ⊆ X, Y.card = a ∧ D Y

theorem covered_up (a : ℕ) (D : Finset (Fin n) → Prop) : Up (covered a D) := by
  rintro X Y h ⟨U,hu,he⟩
  exact ⟨U,hu.trans h,he⟩

theorem covered_shift {D : Finset (Fin n) → Prop} (hd : Favors M P D) (a : ℕ) :
    Favors M P (covered a D) := by
  apply shadow_favors (T := fun X => X.card = a ∧ D X)
  intro i j hij hj X hi hx hh
  have h := hh.1
  rw [card_insert_of_notMem hx] at h
  exact ⟨by rwa [card_insert_of_notMem hi],hd i j hij hj X hi hx hh.2⟩

theorem covered_iff {D : Finset (Fin n) → Prop} {X : Finset (Fin n)} (hx : X.card = a) :
    covered a D X ↔ D X := by
  constructor
  · rintro ⟨Y,hy,he,h⟩
    rwa [← eq_of_subset_of_card_le hy (hx.le.trans he.ge)]
  exact fun h => ⟨_,Subset.rfl,hx,h⟩

theorem hit_iff {X Y : Finset (Fin n)} {D E : Finset (Fin n) → Prop} (he : D X ↔ E Y) :
    hit D X = hit E Y := by unfold hit;split <;> split <;> grind

variable {z : Code M → ℚ} {T : Finset (Fin n) → Prop}

def Shape (M : ℕ) (P : ℕ → Fin n) (a : ℕ) (T : Finset (Fin n) → Prop) :=
  (∀ X, Seed (ground M P) a X → (T X ↔ P 0 ∈ X)) ∨
  (∀ X, Seed (ground M P) a X → (T X ↔ P 0 ∈ X ∧ P 1 ∈ X))

def TightForm (M v : ℕ) (P : ℕ → Fin n) (R : ℚ) (a : ℕ) (T : Finset (Fin n) → Prop) :=
  ¬ ConstantOn M P T a → 0 < v ∧ (a = v ∨ a = v+1) ∧
    R*(v*(v+1 : ℚ)) = ((M:ℚ)-v)*(M-v-1) ∧ (a = v+1 → Shape M P a T)

set_option maxHeartbeats 600000 in
theorem Block.compare (bl : Block M h v P R) (hz : Tilt M P R z)
    (hg : Favors M P T) (hb : b ≤ M) (ha : a = 0 ∨ b = a+h) :
    let f := test M P T a
    let g := test M P (covered a T) b
    let x := mean M (fun i => z i*f i)
    let y := mean M (fun i => z i*mean M g)
    x ≤ y ∧ (x = y → TightForm M v P R a T) := by
  intro f g x y
  have hs := bl.size
  have hm : a ≤ M := by omega
  have hconst (hc : ConstantOn M P T a) :
      x ≤ y ∧ (x = y → TightForm M v P R a T) := by
    refine ⟨mean_le ?_,fun _ hn => (hn hc).elim⟩
    intro i hi
    have hpos : 0 ≤ z i := by
      obtain ⟨D,c,_,_,hpos,hz⟩ := hz
      rw [hz i hi]
      exact mul_nonneg hpos.le (pow_nonneg (by linarith [bl.rate]) _)
    apply mul_le_mul_of_nonneg_left _ hpos
    rw [← mean_const M (f i)]
    apply mean_le
    intro j hj
    apply hit_le
    intro h
    have seed (o : Code M) (ho : o ∈ space M) : Seed (ground M P) a (pref M P o a) :=
      ⟨by rw [ground,← pref_full _ _ o ho]; exact pref_mono o ho hm le_rfl,pref_card bl.labels o ho a hm⟩
    exact ⟨pref M P j a,pref_mono j hj (by omega) hb,(seed j hj).2,hc _ _ (seed i hi) (seed j hj) h⟩
  rcases ha with he|he
  · apply hconst
    intro X Y hx hy
    rw [card_eq_zero.mp (hx.2.trans he),card_eq_zero.mp (hy.2.trans he)]
    exact id
  subst b
  by_cases hh : h = 0
  · apply hconst
    have hv := bl.single hh
    intro X Y hx hy
    by_cases he : a = 0
    · rw [card_eq_zero.mp (hx.2.trans he),card_eq_zero.mp (hy.2.trans he)]
      exact id
    have heq : (ground M P).card = a := by rw [ground_card bl.labels];omega
    rw [eq_of_subset_of_card_le hx.1 (heq.le.trans hx.2.ge),
        eq_of_subset_of_card_le hy.1 (heq.le.trans hy.2.ge)]
    exact id
  obtain ⟨D,c,hd,hf,hc,hz⟩ := hz
  let U := covered a T
  let W (i : ℕ) := R^i
  have hw := geometric_weights hs bl.rate bl.critical
  have hu := covered_up a T
  have hv := covered_shift hg a
  have hpos : 0 < h := Nat.pos_of_ne_zero hh
  have h1 := domination hpos hb bl.labels hd hf hu hv hw
  have ident : y-x = c*loss M P D U W a h / (space M).card := by
    unfold y x mean
    rw [← sub_div,← sum_sub_distrib,loss,slack,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro o ho
    have eq : f o = test M P U a o := hit_iff (covered_iff (pref_card bl.labels o ho a hm)).symm
    have eg : (∑ i ∈ space M, g i) / (space M).card = density M P U (a+h) :=
      mean_test bl.labels U _ hb
    rw [hz o ho,eg,eq,weight]
    ring
  refine ⟨sub_nonneg.mp ((div_nonneg (mul_nonneg hc.le h1) (space_pos M).le).trans ident.ge),?_⟩
  intro he hn
  have hloss : loss M P D U W a h = 0 := by
    apply (mul_eq_zero.mp (show c*loss M P D U W a h = 0 from
      (div_eq_zero_iff.mp (by rw [← ident,he,sub_self])).resolve_right (space_pos M).ne')).resolve_left hc.ne'
  have hnu : ¬ ConstantOn M P U a := by
    intro h
    apply hn
    intro X Y hx hy hx'
    exact (covered_iff hy.2).mp (h X Y hx hy ((covered_iff hx.2).mpr hx'))
  obtain ⟨vp,va,vc⟩ := exp_tight hs bl.rate bl.critical
    (rigidity hpos hb bl.labels hd hf hu hv hw hloss hnu)
  refine ⟨vp,va,vc,?_⟩
  intro ea
  subst a
  obtain ⟨m,em⟩ : ∃ m, M = m+2 := ⟨M-2,by omega⟩
  clear hs
  subst M
  rcases star_or_pair hpos bl.size hb bl.rate bl.critical bl.labels hd hf hu hv hloss hnu with h|h
  · exact Or.inl fun X hx => (covered_iff hx.2).symm.trans (h X hx)
  · exact Or.inr fun X hx => (covered_iff hx.2).symm.trans (h X hx)

variable {h' v' a' b' : ℕ} {D : Finset (Fin n) → Finset (Fin n) → Prop}

def outer (D : Finset (Fin n) → Finset (Fin n) → Prop) (b : ℕ)
    (Y X : Finset (Fin n)) := covered b (D X) Y

theorem outer_shift (hd : TestPair M N P Q D) (Y : Finset (Fin n)) :
    Favors M P (outer D b Y) := by
  rintro i j hij hj X hi hx ⟨Z,hz,hc,h⟩
  exact ⟨Z,hz,hc,hd.left Z i j hij hj X hi hx h⟩

/-- The two comparisons for a displacement. Zero requests allow arbitrary
enlargement, including less than the nominal gap. -/
theorem two_orders {I : Code M → Code N → ℤ} {s r : ℕ}
    (bl : Block M h v P R) (br : Block N h' v' Q R)
    (hd : TestPair M N P Q D) (hi : Last M N P Q s r D I)
    (ha : a = 0 ∨ a' = a+h) (ha' : a' ≤ M)
    (hb : b = 0 ∨ b' = b+h') (hb' : b' ≤ N) :
    let z := fun o p => R^(I o p)
    let F := fun o => test N Q (D (pref M P o a)) b
    let H := fun o p => test M P (covered a (outer D b (pref N Q p b'))) a' o
    let x := joint M N (fun i j => z i j * F i j)
    let y := joint M N z * joint M N H
    x ≤ y ∧ (x = y →
      (∀ o ∈ space M, TightForm N v' Q R b (D (pref M P o a))) ∧
      (∀ p ∈ space N, TightForm M v P R a (outer D b (pref N Q p b')))) := by
  intro z F H x y
  let G := fun o => test N Q (covered b (D (pref M P o a))) b'
  have hr : 0 < R := by linarith [bl.rate]
  have first (o) (ho : o ∈ space M) := br.compare
    (hi.flip.tilt hd.flip br.labels hr o ho) (hd.right (pref M P o a)) hb' hb
  have step := replace_twice z F G H (fun o ho => (first o ho).1)
    (fun p hp u _ => (bl.compare (hi.tilt hd bl.labels hr p hp)
      (outer_shift (b := b) hd (pref N Q u b')) ha' ha).1)
  refine ⟨step.1,fun he => ⟨fun o ho => (first o ho).2 ((step.2 he).1 o ho),?_⟩⟩
  intro p hp
  exact (bl.compare (hi.tilt hd bl.labels hr p hp)
    (outer_shift (b := b) hd (pref N Q p b')) ha' ha).2 ((step.2 he).2 p hp p hp)

end CrossUniform.Orders
