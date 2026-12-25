module

public import Shen.Long.Correction.Switch

@[expose] public section

namespace BrualdiShen.Correction
open Finset Long Long.Reserves
variable {k n : ℕ} {A : Board (2*k) n} {G : Groups A}
  {p : Fin (2*k) × Fin (2*k)} {v : Fin n}

/-- Internal exchanges preserve both prescribed arcs, including when the
anchor sign reverses. -/
theorem prescribed_ready (hp : p ∈ targets G) (hv : v ∈ G.group p)
    (C : Column G v) (P : Matching A) (t : Fin (factors k))
    (hu : ∀ i, refSide G i ≠ refSide G (C.run t i) → P.mate v i = C.run t i) :
    (t = C.straight → Ready G p P v (-A G.x v)) ∧
    (t = C.crossed → Ready G p P v (A G.x v)) := by
  obtain ⟨_,hy,hi,hj⟩ := target_info hp
  have ha := (mem_filter.mp ((G.valid p hp).1 hv)).2.1
  obtain ⟨a,b,c,d⟩ := C.config p hp hv
  constructor
  · rintro rfl
    have hx := (hu G.x (by rw [a,side_x,side_y]; decide)).trans a
    have he := (hu p.1 (by rw [b,hi,hj]; decide)).trans b
    exact ⟨ha,.inl he,.inr hx,by simp [Matching.weight,hx,he,ha,Ne.symm hy]⟩
  · rintro rfl
    have hx := (hu G.x (by rw [c,side_x,hj]; decide)).trans c
    have he := (hu p.1 (by rw [d,hi,side_y]; decide)).trans d
    exact ⟨ha,.inr he,.inl hx,by simp [Matching.weight,hx,he,Ne.symm hy]⟩

theorem pick_switches (P : Matching A) (D I : Finset (Fin n))
    (hd : ∀ v ∈ D, v ∈ G.group p ∧ Ready G p P v (-1))
    (hi : ∀ v ∈ I, v ∈ G.group p ∧ Ready G p P v 1)
    (bd : (P.skew p.1 p.2).natAbs ≤ D.card) (bi : (P.skew p.1 p.2).natAbs ≤ I.card) :
    ∃ T ⊆ G.group p, ∃ d : ℤ, (∀ v ∈ T, Ready G p P v d) ∧
      P.skew p.1 p.2 + T.card * d = 0 := by
  by_cases h : 0 ≤ P.skew p.1 p.2
  · obtain ⟨T,ht,he⟩ := exists_subset_card_eq bd
    refine ⟨T,fun _ hv => (hd _ (ht hv)).1,-1,fun _ hv => (hd _ (ht hv)).2,?_⟩
    rw [he,mul_neg_one]; omega
  · obtain ⟨T,ht,he⟩ := exists_subset_card_eq bi
    refine ⟨T,fun _ hv => (hi _ (ht hv)).1,1,fun _ hv => (hi _ (ht hv)).2,?_⟩
    rw [he,mul_one]; omega

/-- It suffices to round with the internal and crossing bounds while
retaining the two directional reserve counts outside the split set. -/
theorem tiles_of_rounding (hA : Balanced A) (hk : 2 ≤ k)
    (G : Groups A) (C : ∀ v, Column G v) (S : Finset (Fin n))
    (choice : Fin n → Fin (factors k)) (P : Matching A)
    (hs : S.card < (2*k)^2)
    (hu : ∀ v ∉ S, P.mate v = (C v).run (choice v))
    (hd : ∀ p ∈ crossings A G.x G.y G.ref,
      reserve k ≤ (survivors (G.group p) S choice (fun v => (C v).decrease)).card + S.card)
    (hi : ∀ p ∈ crossings A G.x G.y G.ref,
      reserve k ≤ (survivors (G.group p) S choice (fun v => (C v).increase)).card + S.card)
    (hz : internalNorm (refSide G) P ≤ ↑(4 * internalDim k))
    (hc : ∀ i j, refSide G i ≠ refSide G j → P.skew i j ≤ ↑((2*k)^2 : ℕ)) :
    Tiles A := by
  obtain ⟨Q,hq,hin,budget⟩ := corrected_budget (refSide G) P hA hk (balanced_ref G hA) hz hc
  apply finish hA Q hin
  intro p hp
  have same (v) (hv : v ∉ S) (i) (h : refSide G i ≠ refSide G ((C v).run (choice v) i)) :
      Q.mate v i = (C v).run (choice v) i := by
    rw [← hu v hv] at h ⊢
    exact hq v i h
  have info := target_info hp
  have bound := budget p.1 p.2 (by rw [info.2.2.1,info.2.2.2]; decide)
  have bd := hd p hp
  have bi := hi p hp
  refine pick_switches Q (survivors (G.group p) S choice (fun v => (C v).decrease))
    (survivors (G.group p) S choice (fun v => (C v).increase)) ?_ ?_ (by omega) (by omega)
  · intro v hv
    obtain ⟨hv',he⟩ := mem_filter.mp hv
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hv'
    have r := prescribed_ready hp hg (C v) Q (choice v) (same v hn)
    refine ⟨hg,?_⟩
    rcases hA.signs G.x v with a|a
    · have b := r.1 (by simpa [Column.decrease,a] using he)
      rwa [a] at b
    · have b := r.2 (by simpa [Column.decrease,a] using he)
      rwa [a] at b
  · intro v hv
    obtain ⟨hv',he⟩ := mem_filter.mp hv
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hv'
    have r := prescribed_ready hp hg (C v) Q (choice v) (same v hn)
    refine ⟨hg,?_⟩
    rcases hA.signs G.x v with a|a
    · have b := r.2 (by simpa [Column.increase,a] using he)
      rwa [a] at b
    · have b := r.1 (by simpa [Column.increase,a] using he)
      rwa [a,neg_neg] at b

end BrualdiShen.Correction
