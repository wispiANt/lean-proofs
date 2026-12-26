module
public import CrossMany.Relative
public import Unequal.Tuples
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal EMC
open ThreeWise (bin count bin_pos)
namespace CrossMany
variable {m k j : ℕ} {E : Family m} {w : ℝ}

def hit (E : Family m) (X : PointSet m) : ℝ := if X ∈ E then 1 else 0

theorem hit_sum (E : Family m) {X : PointSet m} (hx : X.card = k) :
    ∑ σ : Pm m, hit E (im σ X) = (Fintype.card (Pm m) : ℝ) * (count E k / bin m k) := by
  have u := uniform hx (hit E)
  have b := bin_pos (show k ≤ m from hx ▸ card_finset_fin_le X)
  rw [← mul_div_assoc,eq_div_iff b.ne',mul_comm]
  simpa [hit, sum_ite_mem, count, bin] using u

theorem miss_sum (E : Family m) {X : PointSet m} (hx : X.card = k) :
    ∑ σ : Pm m, (1-hit E (im σ X)) =
      (Fintype.card (Pm m) : ℝ) * holeFraction E k := by
  have b := bin_pos (show k ≤ m from hx ▸ card_finset_fin_le X)
  rw [sum_sub_distrib,hit_sum E hx,sum_const,card_univ,nsmul_eq_mul,mul_one,
    holeFraction,sub_div,div_self b.ne',mul_sub,mul_one]

theorem hole_mono (d : Downward E) (hj : j ≤ k) (hk : k ≤ m) :
    holeFraction E j ≤ holeFraction E k := by
  obtain ⟨X,_,hx⟩ := exists_subset_card_eq (s := (univ : PointSet m)) (n := k) (by simpa)
  obtain ⟨Y,sub,hy⟩ := exists_subset_card_eq (s := X) (n := j) (by omega)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (Pm m))
  rw [← miss_sum E hy,← miss_sum E hx]
  apply sum_le_sum
  intro σ _
  apply sub_le_sub_left
  unfold hit
  split_ifs with h g
  · exact le_rfl
  · exact (g (d _ h _ (fun _ u => mem_im.mpr (sub (mem_im.mp u))))).elim
  all_goals norm_num

def loss (w : ℝ) (E : Family m) (k : ℕ) :=
  (∑ j ∈ range (k+1), missing E w j)/S w m k
def gain (w : ℝ) (E : Family m) (k : ℕ) :=
  weight w (E.filter fun X => k < X.card)/S w m k

theorem loss_bounds (hw : 0 < w) (d : Downward E) (hk : k ≤ m) :
    missing E w k/S w m k ≤ loss w E k ∧ loss w E k ≤ holeFraction E k := by
  constructor
  · exact div_le_div_of_nonneg_right (single_le_sum (fun j _ => missing_nonneg E hw j)
      (mem_range.mpr (Nat.lt_succ_self _))) (S_pos hw _ _).le
  rw [loss,div_le_iff₀ (S_pos hw _ _),S,mul_sum]
  apply sum_le_sum
  intro j hj
  have l := Nat.le_of_lt_succ (mem_range.mp hj)
  have b := bin_pos (l.trans hk)
  change _ ≤ holeFraction E k * (bin m j * w^j)
  apply le_trans _ (mul_le_mul_of_nonneg_right (hole_mono d l hk) (by positivity))
  rw [holeFraction,← mul_assoc,div_mul_cancel₀ _ b.ne']
  exact le_rfl

theorem rel_balance (hw : 0 < w) (E : Family m) (hk : k ≤ m) :
    rel w E k = 1 + gain w E k - loss w E k := by
  have eq : weight w (E.filter fun X => X.card ≤ k) =
      ∑ j ∈ range (k+1), (count E j:ℝ)*w^j := by
    rw [layers _ _ (le_refl m)]
    refine (sum_subset (range_mono (Nat.succ_le_succ hk)) ?_).symm.trans ?_
    · intro j _ hj
      have z : layer j univ ∩ E.filter (fun X => X.card ≤ k) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro X hx
        obtain ⟨u,v⟩ := mem_inter.mp hx
        exact hj (mem_range.mpr (Nat.lt_succ_of_le ((mem_powersetCard.mp u).2 ▸
          (mem_filter.mp v).2)))
      simp [count,z]
    apply sum_congr rfl
    intro j hj
    have z : layer j univ ∩ E.filter (fun X => X.card ≤ k) = layer j univ ∩ E := by
      ext X
      simp only [mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,by
        rw [(mem_powersetCard.mp h.1).2]; exact Nat.le_of_lt_succ (mem_range.mp hj)⟩⟩
    rw [count,z]; rfl
  have e : weight w (E.filter fun X => X.card ≤ k) + weight w (E.filter fun X => k < X.card) =
      weight w E := by
    simpa [weight] using sum_filter_add_sum_filter_not E (fun X => X.card ≤ k) (fun X => w^X.card)
  rw [eq] at e
  unfold rel gain loss
  rw [← e]
  have sp := S_pos hw m k
  field_simp
  simp only [missing,sub_mul,sum_sub_distrib,S,bin]
  ring

variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε : ℝ}
    {a : Fin r → ℕ}
local notation "w₀" => oddsVec p
def gains (p : Fin r → ℝ) (G : Fin r → Family m) (a : Fin r → ℕ) :=
  ∑ i, gain (oddsVec p i) (G i) (a i)
def losses (p : Fin r → ℝ) (G : Fin r → Family m) (a : Fin r → ℕ) :=
  ∑ i, loss (oddsVec p i) (G i) (a i)
def scale (p : Fin r → ℝ) (G : Fin r → Family m) (a : Fin r → ℕ) :=
  gains p G a + losses p G a

namespace Large
variable (h : Large r ε p θ t n G a)
include h
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)

theorem loss_nn (i : Fin r) : 0 ≤ loss (w₀ i) (G i) (a i) := by
  have hw := odds_pos (h.valid i)
  exact div_nonneg (sum_nonneg fun _ _ => missing_nonneg _ hw _) (S_pos hw _ _).le

theorem gain_nn (i : Fin r) : 0 ≤ gain (w₀ i) (G i) (a i) :=
  rel_nn (odds_pos (h.valid i)) _ _

theorem scale_pos : 0 < scale p G a := by
  have ex : ∃ i, ∃ X ∈ G i, a i < X.card := by
    by_contra! bad
    apply h.obs.bad
    refine ⟨0,by omega,univ,by simp,a,by simpa using h.exhaust.1,?_⟩
    intro i X hx
    simpa using bad i X hx
  obtain ⟨i,X,hx,hk⟩ := ex
  apply add_pos_of_pos_of_nonneg _ (sum_nonneg fun j _ => h.loss_nn j)
  apply sum_pos' (fun j _ => h.gain_nn j)
  have hw : 0 < w₀ i := odds_pos (h.valid i)
  refine ⟨i,mem_univ _,div_pos ?_ (S_pos hw _ _)⟩
  exact sum_pos (fun _ _ => pow_pos hw _) ⟨X,mem_filter.mpr ⟨hx,hk⟩⟩

theorem balance (i : Fin r) :
    R p G a i = 1 + gain (w₀ i) (G i) (a i) - loss (w₀ i) (G i) (a i) :=
  rel_balance (odds_pos (h.valid i)) _ (h.cap_lt_dim i).le

theorem losses_le : losses p G a ≤ gains p G a := by
  have e := Real.log_nonneg h.caps.prod
  rw [Real.log_prod (fun i _ => (h.caps.pos i).ne')] at e
  apply sub_nonneg.mp
  unfold gains losses
  rw [← sum_sub_distrib]
  refine e.trans (sum_le_sum fun i _ => ?_)
  linarith [Real.log_le_sub_one_of_pos (h.caps.pos i),h.balance i]

theorem scale_upper : scale p G a ≤ K^14/M := by
  have k0 := h.pos
  have k1 : 1 ≤ K := by linarith [h.big]
  have rle := (cutoff_gaps h.rows h.valid h.root h.eps h.drift_le).1
  unfold scale gains losses
  rw [← sum_add_distrib]
  trans ∑ _i : Fin r, 3*K^11/M
  · apply sum_le_sum
    intro i _
    have e := ((loss_bounds (odds_pos (h.valid i)) (h.obs.down i)
      (h.cap_lt_dim i).le).2).trans (h.holes i)
    have u := ((h.obs.close h.rows h.valid h.root h.eps h.drift_le h.caps h.dim).2 i).2
    rw [mul_div_assoc]
    linarith! [h.balance i,div_le_div_of_nonneg_right
      (pow_le_pow_right₀ k1 (by decide : 6 ≤ 11)) (by positivity : 0 ≤ M)]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_right rle (by positivity : 0 ≤ 3*K^11)).trans
  linarith only [pow_le_pow_right₀ k1 (by decide : 13 ≤ 14),
    mul_le_mul_of_nonneg_right h.big (pow_pos k0 12).le,pow_pos k0 12]

theorem holes_loss (i : Fin r) : holeFraction (G i) (a i) ≤ 2*K*loss (w₀ i) (G i) (a i) := by
  have hw : 0 < w₀ i := odds_pos (h.valid i)
  have k0 := h.pos
  have ep := bin_pos (h.cap_lt_dim i).le
  let f := holeFraction (G i) (a i)
  have f0 : 0 ≤ f := div_nonneg (sub_nonneg.mpr (ThreeWise.count_le _ _)) ep.le
  have d : f * topAtom (w₀ i) (n+1) (a i) = missing (G i) (w₀ i) (a i) := by
    unfold f holeFraction topAtom missing
    rw [← mul_assoc,div_mul_cancel₀ _ ep.ne']
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (loss_bounds hw (h.obs.down i) (h.cap_lt_dim i).le).1 (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (S_pos hw _ _),← d]
  linarith only [mul_le_mul_of_nonneg_left (h.exhaust.2 i) f0]

end Large
end CrossMany
