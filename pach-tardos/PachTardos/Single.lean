module

public import PachTardos.Induct

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

lemma wins_exists (p : Prob n) (ht : t ≤ n) : ∃ s, wins p t s := by
  let L := (range (n+1)).filter fun s => t+2*s ≤ n
  obtain ⟨s,hs,hh⟩ := exists_max_image L (G p t) ⟨0,by simp [L,ht]⟩
  exact ⟨s,(mem_filter.mp hs).2,fun r hr => hh r (mem_filter.mpr ⟨mem_range.mpr (by omega),hr⟩)⟩

lemma wins.eq (hs : wins p t s) (hr : wins p t r) : G p t s = G p t r :=
  le_antisymm (hr.2 s hs.1) (hs.2 r hr.1)

lemma first_univ : first n n = univ := by ext j; simp

lemma single_bound (hp : capped p) (ht : 2 ≤ t) (hw : wins p t s)
    (hc : cross t A A) : mass p A ≤ G p t s := by
  have hn : t ≤ n := by have := hw.1;omega
  have hs : Solo (first n n) (n-t) (omits A) := by
    rw [first_univ]
    exact ⟨omits_ground _,(cross_omits hn).mp hc⟩
  obtain ⟨r,hr,he⟩ := (classify hp ht hn le_rfl).bound hp le_rfl hs
  rw [first_univ] at he
  rw [mass_eq hp]
  exact he.trans (hw.2 r hr)

lemma peak_omits (hp : capped p) (ht : t ≤ n) (hc : cross t A A)
    (hm : ∀ X, cross t X X → mass p X ≤ mass p A) :
    Peak p univ (n-t) (omits A) := by
  refine ⟨⟨omits_ground A,(cross_omits ht).mp hc⟩,?_⟩
  intro X hx
  have he := hm (omits X) (by rw [cross_omits ht,omits_twice];exact hx.budget)
  rw [mass_eq hp,mass_eq hp,omits_twice] at he
  exact le_of_mul_le_mul_left he (scale_pos hp)

lemma multi_peak (hp : capped p) (ht : 2 ≤ t) (hw : wins p t s)
    (hc : cross t A A) (he : mass p A = G p t s) :
    Peak p univ (n-t) (omits A) :=
  peak_omits hp (by have := hw.1;omega) hc (fun _ h => (single_bound hp ht hw h).trans he.ge)

def SingleModel (p : Prob n) (t : ℕ) (A : Family n) :=
  ∃ k I, wins p t k ∧ PT.best p I (t+2*k) ∧ A = cut I k

lemma single_shifted (hp : capped p) (ht : 2 ≤ t) (hw : wins p t s)
    (hc : cross t A A) (he : mass p A = G p t s) (hs : LST.Shifted A) :
    SingleModel p t A := by
  have hn : t ≤ n := by have := hw.1;omega
  have hh : Ready p (first n n) (n-t) (omits A) := by
    rw [first_univ]
    exact ⟨multi_peak hp ht hw hc he,omits_shift hs⟩
  obtain ⟨k,hk,hh'⟩ := classify hp ht hn le_rfl _ hh
  rw [first_univ] at hh'
  have hx := cut_of_cylinder hh'
  have hv : G p t k = G p t s := by rw [← he,hx];rfl
  exact ⟨k,_,⟨hk,fun j hj => (hw.2 j hj).trans hv.ge⟩,first_best hp.1 hk,hx⟩

theorem single_model (hp : capped p) (ht : 2 ≤ t) (hw : wins p t s)
    (hc : cross t A A) (he : mass p A = G p t s) : SingleModel p t A := by
  have ha := omits_increasing ((multi_peak hp ht hw hc he).down hp)
  refine LST.shift_induction (t := t) (fun X Y => X = Y → mass p X = G p t s → SingleModel p t X)
    ?_ ?_ ha ha hc rfl he
  · rintro X _ _ _ h hX _ rfl hv
    exact single_shifted hp ht hw h hv hX
  rintro X _ hx _ h i j hij ih rfl hv
  obtain ⟨hl,hshift⟩ := shift_ineq hp hij X
  have h1 := single_bound hp ht hw (A := LST.shift i j X) (LST.Cross.shifted h i j)
  have he' := le_antisymm h1 (hv.ge.trans hl)
  have hh := ih rfl he'
  rcases hshift (hv.trans he'.symm) with e | e
  · obtain ⟨k,J,hk,hJ,hX⟩ := hh
    obtain ⟨K,hK,hx',_⟩ := Unshift.reverse ht hij hx hx h hJ.1 (by omega) (by omega)
      (by omega) hX hX
    refine ⟨k,K,hk,?_,hx'⟩
    rcases hK with rfl | ⟨hi,hj,rfl⟩
    · exact hJ
    rw [← LST.swap_down hj hi]
    exact best_swap hJ e
  rwa [e] at hh

lemma single_cut (hp : capped p) (hw : wins p t s) (h : SingleModel p t A) :
    cross t A A ∧ mass p A = G p t s := by
  obtain ⟨k,J,hk,hJ,rfl⟩ := h
  refine ⟨cut_cross (by rw [hJ.1];omega),?_⟩
  rw [best_mass hJ (first_best hp.1 hk.1)]
  exact hk.eq hw

theorem single_many (hp : capped p) (ht : 2 ≤ t) (hw : wins p t s) :
    IsGreatest {v | ∃ A, cross t A A ∧ mass p A = v} (G p t s) ∧
    ∀ A, (cross t A A ∧ mass p A = G p t s) ↔ shape p t A := by
  constructor
  · refine ⟨⟨_,single_cut hp hw ⟨s,_,hw,first_best hp.1 hw.1,rfl⟩⟩,?_⟩
    rintro v ⟨X,h,rfl⟩
    exact single_bound hp ht hw h
  intro X
  rw [shape,if_neg (by omega : t ≠ 1)]
  exact ⟨fun h => single_model hp ht hw h.1 h.2,single_cut hp hw⟩
end PT
