module
public import HY.Final

@[expose] public section
namespace HenningYeo
variable {α : Type*} [DecidableEq α]
variable (V : Finset α) (E : Finset (Finset α))

theorem linear_bound (h : Five V E) (l : Linear E) (hm : 1 ≤ E.card) :
    3520 * tau V E < 580 * V.card + 735 * E.card :=
  main_of_low Prices.low h l hm

theorem linear_strict (h : Five V E) (l : Linear E) (hm : 1 ≤ E.card) :
    44 * tau V E < 9 * V.card + 7 * E.card :=
  strict_of_low Prices.low h l hm

theorem linear_weak (h : Five V E) (l : Linear E) :
    44 * tau V E ≤ 9 * V.card + 7 * E.card :=
  weak_of_low Prices.low h l

end HenningYeo
