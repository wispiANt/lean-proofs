module

public import PachTardos.Unfreeze

@[expose] public section

namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {A B : Row b}

theorem classify (hb : valid b) (ht : 2 ≤ t) (hw : winsPair (prob b) t m)
    (hc : agree t A B) (he : value A B = Q b ^ 2 * P (prob b) t m) :
    wordShape t A B := by
  refine W.induction (center hb.2)
    (fun X Y => value X Y = Q b ^ 2 * P (prob b) t m → wordShape t X Y) ?_ ?_ hc he
  · intro X Y h hs _ hv
    obtain ⟨l,I,hl,hI,hh⟩ := stable_balls hb ht hw h hs hv
    exact .inl ⟨l,I,_,hl,hI,hh⟩
  intro X Y h k d hd ih hv
  rcases ih (by rwa [value_compress]) with
    ⟨l,I,z,hl,hI,hh⟩ | ⟨s,i,j,z,hs,hc',hi,hj,hij,hh⟩
  · rcases hh with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact reverse_listed_ball hb ht hl hI h hx hy
    exact swap_shape (reverse_listed_ball hb ht hl hI (symm h) hy hx)
  have hi' : Bits b i j := ⟨mem_binary.mp hi,mem_binary.mp hj,hij⟩
  rcases hh with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact reverse_parity hb ht hs hc' hi' (e := 0) (f := 1) rfl h hd hx hy
  exact reverse_parity hb ht hs hc' hi' (e := 1) (f := 0) rfl h hd hx hy
end PT.W

/-- Words. Both orientations, all best blocks and both binary exceptions. -/
theorem PT.words_proof : PT.Words := by
  intro n b t hb _ hn
  constructor
  · rintro rfl i hi
    exact PT.W.word_one hb hi
  intro ht
  refine ⟨PT.pair_exists _ hn,fun m hm => ⟨PT.W.greatest hb ht hm,?_⟩⟩
  intro A B
  exact ⟨fun h => PT.W.classify hb ht hm h.1 h.2,PT.W.listed_value hb hm⟩
