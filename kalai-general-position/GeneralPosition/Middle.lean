module

public import GeneralPosition.MiddleStart
public import GeneralPosition.MiddleCost
public import GeneralPosition.Ladder

@[expose] public section

namespace Cascade.Scalar

def mid (c an ad U a m : ℕ) (tree : Bool) (ls : Ladder) :=
  decide (7 ≤ c ∧ c ≤ 23 ∧ 0 < an ∧ 0 < ad ∧ (an ≤ 64*c*c*ad ∧ 2*(c+1)*ad ≤ an ∧ U ≤ 236000) ∧
    (if tree then a*16384*an ≤ grid*c*ad ∧ 2000 ≤ m*c
    else a*200*(10^36*c^8)*ad ≤ grid*an ∧ m = 5) ∧
    ls ≠ [] ∧ ls.length ≤ 12 ∧ grid ≤ top a ls) &&
    ladder c an ad a ls && overhead c an ad U m (bill ls).1 (bill ls).2

end Cascade.Scalar

namespace Cascade.Failure
open Scalar Finset
variable {d r k c an ad U a m : ℕ} (f : Failure d r k)

def Middle (c an ad U : ℕ) :=
  ∀ t x : ℝ, ad*x = an*t → 0 ≤ t → 0 ≤ x → x ≤ transverse f.X f.x →
    (8 < c → x = transverse f.X f.x) →
    (transverse f.X f.x:ℝ) ≤ 64*(c:ℝ)^2*t →
    ∀ {J Y L}, f.Lists J Y L → Y ⊆ f.X → f.Floor J Y c →
      t+12 ≤ (J.card:ℝ) → c*J.card ≤ transverse f.X f.x →
      1.998*transverse f.X f.x ≤ ((spare J Y L).card:ℝ)+
        (U:ℝ)*transverse f.X f.x/1000000+((c:ℝ)+1)*(13+t) →
      ∀ i ∈ J, ∀ S, Edge f.X f.x (L i) S →
        x ≤ ((S ∩ f.strict J Y).card:ℝ) ∧ x < transverse f.X f.x

def MiddleBound (c an ad U : ℕ) :=
  (7 ≤ c ∧ c ≤ 23 ∧ 0 < an ∧ 0 < ad ∧ (an ≤ 64*c*c*ad ∧ 2*(c+1)*ad ≤ an ∧ U ≤ 236000)) ∧
  ∀ {d r k : ℕ} (f : Failure d r k), 400000 ≤ transverse f.X f.x → f.Tree → f.Middle c an ad U

theorem mid_sound {a' m' : ℕ} {ls ls' : Ladder}
    (hr : mid c an ad U a m false ls = true)
    (hb : mid c an ad U a' m' true ls' = true) :
    MiddleBound c an ad U := by
  simp only [mid,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,ite_false,ite_true] at hr hb
  obtain ⟨⟨⟨hc,hc',han,had,hax,⟨ha,rfl⟩,hne,hlen,htop⟩,hl⟩,ho⟩ := hr
  obtain ⟨⟨⟨_,_,_,_,_,⟨ha',hm'⟩,hne',hlen',htop'⟩,hl'⟩,ho'⟩ := hb
  refine ⟨⟨hc,hc',han,had,hax⟩,?_⟩
  intro d r k f hD h t x he ht hx hu hfull ht' J Y L hL hg hf hn hj hN
  by_cases hs : transverse f.X f.x ≤ 10^36*c^8
  · have hraw : f.Credit c t (5*(transverse f.X f.x:ℝ)/1000) (amount a x*t) :=
      f.middle_raw han he hx hu hD hs ha
    exact climb_last (by omega) had he ht hx hu hraw hl hne hlen htop hL hg hf hn hj
      (fit ho han hx hu he hfull hc' hD hN)
  have htree : f.Credit c t ((m':ℝ)*transverse f.X f.x/1000) (amount a' x*t) :=
    f.middle_tree h hc (lt_of_not_ge hs) had he ht ht' ha' hm'
  exact climb_last (by omega) had he ht hx hu htree hl' hne' hlen' htop' hL hg hf hn hj
    (fit ho' han hx hu he hfull hc' hD hN)

end Cascade.Failure
