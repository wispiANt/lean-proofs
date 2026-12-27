module

public import PachTardos.Trace

@[expose] public section

namespace PT
open Finset

/-- Zero biases. The two inclusions distinguish mandatory positive-mass
members from optional members of measure zero. -/
theorem withZeros_proof : WithZeros := by
  intro n p t ho hr ht hn
  have hp : Closed p := ⟨ho,hr⟩
  refine ⟨fun h A ha => hp.small h ha,?_⟩
  intro hs
  obtain ⟨q,hq⟩ := hp.extend (card_pos.mp (ht.trans hs))
  obtain ⟨s,hw⟩ := wins_exists q hn
  obtain ⟨hw',hg⟩ := hq.greatest ht hs hw
  have hsl := hq.supported ht hs hw
  refine ⟨s,hw',hsl,hg,?_⟩
  intro A
  constructor
  · rintro ⟨hc,he⟩
    have hv : mass q (traceLift p A) = G q t s :=
      (hq.trace_value A).symm.trans (he.trans (hq.candidate hsl))
    have ha := (((oneFamily_proof q t hq.cap ht hn).2.1 s hw).2.1 _).mp ⟨trace_cross hc,hv⟩
    exact ⟨traceLift p A,hq.descend ht hs ha,by rw [trace_part]; exact inter_subset_left,
      forced hq.cap hw ht hv (fun _ hx => trace_insert hc hx)⟩
  rintro ⟨C,hC,h1,h2⟩
  obtain ⟨hc,he⟩ := hq.shape_value ht hs hw hC
  refine ⟨fun X hx Y hy => hc _ (h2 hx) _ (h2 hy),?_⟩
  have hh : A ∩ (support p).powerset = C ∩ (support p).powerset :=
    Subset.antisymm (inter_subset_inter h2 Subset.rfl) (subset_inter h1 inter_subset_right)
  rw [hp.restrict,hh,← hp.restrict,he]
end PT
