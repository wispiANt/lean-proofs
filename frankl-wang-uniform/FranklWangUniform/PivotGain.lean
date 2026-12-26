module

public import FranklWangUniform.Tail
public import FranklWangUniform.TraceScore

@[expose] public section

namespace FranklWangUniform.Local
open Finset Deletion
noncomputable section
variable {p : EndpointParameters} {m j r : ℕ}

def promotion (p : EndpointParameters) (m r : ℕ) :=
  if 2*r = m ∧ r < p.l then u p r else portion p m p.l r

def changeAt (p : EndpointParameters) (m r j : ℕ) :=
  wt p m j r * (promotion p m r - portion p m j r)

def gain (p : EndpointParameters) (m r : ℕ) :=
  coeff p * changeAt p m r p.l - ∑ j ∈ penaltyRanks p, penalty p j * changeAt p m r j

/-- Charge for one incidence with a clique trace having multiple pivotal deletions. -/
def charge (p : EndpointParameters) (m r : ℕ) : ℚ :=
  if 2*r = m ∧ r < p.l then
    wt p m (p.l+1) (r+1) * (prob p r - ((r : ℚ)-1)*u p r/r) / 2
  else 0

def fractional (p : EndpointParameters) (m r : ℕ) := r < p.l ∧ p.l < r + (p.q-m)

theorem wt_nonneg (p : EndpointParameters) (m j r : ℕ) : 0 ≤ wt p m j r := by
  unfold wt; positivity

theorem wt_pos (h : r ≤ j) (h' : j-r ≤ p.q-m) (hj : j ≤ p.q) :
    0 < wt p m j r := by
  rw [wt,weight,ite_eq_left h]
  exact div_pos (by exact_mod_cast Nat.choose_pos h') (by exact_mod_cast Nat.choose_pos hj)

theorem portion_mono (p : EndpointParameters) (m r : ℕ) (hj : p.l ≤ j) :
    portion p m p.l r ≤ portion p m j r := by
  unfold portion promotionCount
  exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min le_rfl (Nat.sub_le_sub_right hj _))
    (by positivity)

theorem unchanged_gain (hm : m < p.q) (hd : p.l+1 < p.d)
    (he : promotion p m r = portion p m p.l r) :
    0 ≤ gain p m r ∧ (fractional p m r → 0 < gain p m r) := by
  have neg (j) (hj : j ∈ penaltyRanks p) : penalty p j * changeAt p m r j ≤ 0 := by
    have h := (mem_Ico.mp hj).1
    apply mul_nonpos_of_nonneg_of_nonpos (by unfold penalty; positivity)
    rw [changeAt,he]
    exact mul_nonpos_of_nonneg_of_nonpos (wt_nonneg _ _ _ _)
      (sub_nonpos.mpr (portion_mono p m r (by omega)))
  have e : changeAt p m r p.l = 0 := by rw [changeAt,he,sub_self,mul_zero]
  rw [gain,e,mul_zero,zero_sub,neg_nonneg,Left.neg_pos_iff]
  refine ⟨sum_nonpos neg,fun hf => sum_neg' neg ⟨p.l+1,mem_Ico.mpr ⟨le_rfl,hd⟩,?_⟩⟩
  obtain ⟨hr,hl⟩ := hf
  have hq : p.q = p.d+p.l := rfl
  have hpos : (0 : ℚ) < ↑(p.q-m : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hp : portion p m p.l r < portion p m (p.l+1) r := by
    unfold portion promotionCount
    exact div_lt_div_of_pos_right (by exact_mod_cast (show min (p.q-m) (p.l-r) <
      min (p.q-m) (p.l+1-r) by omega)) hpos
  apply mul_neg_of_pos_of_neg
  · have := p.one_le_l
    have : 0 < p.d-1 := by omega
    simp only [penalty,Nat.add_sub_cancel]
    positivity
  rw [changeAt,he]
  exact mul_neg_of_pos_of_neg (wt_pos (by omega) (by omega) (by omega)) (sub_neg.mpr hp)

theorem middle_portion (hl : r < p.l) (h₁ : p.l ≤ j) (h₂ : j < p.d) :
    portion p (2*r) j r = ((j : ℚ)-r)/((p.q : ℚ)-2*r) := by
  have hq : p.q = p.d+p.l := rfl
  rw [portion,promotionCount,min_eq_right (by omega : j-r ≤ p.q-2*r),
    Nat.cast_sub (by omega : r ≤ j),Nat.cast_sub (by omega : 2*r ≤ p.q)]
  push_cast
  rfl

theorem middle_wt (hl : r < p.l) :
    wt p (2*r) (p.l+1) (r+1) = wt p (2*r) p.l r * ((p.l+1 : ℚ)/p.d) := by
  have hq : p.q = p.d+p.l := rfl
  have hd := p.two_le_d
  have h := Nat.choose_succ_right_eq p.q p.l
  rw [show p.q-p.l = p.d by omega] at h
  have a : (0 : ℚ) < p.q.choose p.l := by exact_mod_cast Nat.choose_pos (by omega : p.l ≤ p.q)
  have b : (0 : ℚ) < p.q.choose (p.l+1) := by
    exact_mod_cast Nat.choose_pos (by omega : p.l+1 ≤ p.q)
  have c : (0 : ℚ) < p.d := by exact_mod_cast (show 0 < p.d by omega)
  have e : (↑(p.q.choose (p.l+1)) : ℚ) * (p.l+1 : ℚ) = (p.q.choose p.l : ℚ) * p.d := by
    exact_mod_cast h
  rw [wt,wt,weight,weight,ite_eq_left (Nat.succ_le_succ hl.le),ite_eq_left hl.le,
    Nat.add_sub_add_right,div_mul_div_comm,div_eq_div_iff b.ne' (mul_pos a c).ne',← e]
  ring

theorem middle_gain (hr : 3 ≤ r) (hl : r < p.l) :
    (r : ℚ)*charge p (2*r) r < gain p (2*r) r := by
  have hd : 6 ≤ p.d := by
    by_contra! h
    have := p.small (by omega)
    omega
  have hq : p.q = p.d+p.l := rfl
  have hld := p.l_lt_d
  obtain ⟨_,hu,_,hT⟩ := middle_prob (by omega : 2 ≤ r) hl
  have hc (j) (h₁ : p.l ≤ j) (h₂ : j < p.d) :
      changeAt p (2*r) r j = D p r j * (u p r - ((j : ℚ)-r)/((p.q : ℚ)-2*r)) := by
    rw [changeAt,middle_portion hl h₁ h₂,promotion,ite_eq_left ⟨rfl,hl⟩,wt,weight,
      ite_eq_left (by omega : r ≤ j),D]
  have le (j) (hj : j ∈ penaltyRanks p) :
      penalty p j * changeAt p (2*r) r j ≤ penalty p j * changeAt p (2*r) r p.l := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    apply mul_le_mul_of_nonneg_left _ (by unfold penalty; positivity)
    rw [hc j (by omega) h₂,hc _ le_rfl hld]
    exact trace_gain hd (by omega) hl hj hu hT
  have hsum := sum_le_sum le
  rw [← sum_mul,TailData.penalty_sum] at hsum
  have h₁ : 2*changeAt p (2*r) r p.l ≤ gain p (2*r) r := by
    unfold gain coeff
    linarith only [hsum]
  have h₂ : 0 < wt p (2*r) p.l r := wt_pos hl.le (by omega) (by omega)
  have h := mul_lt_mul_of_pos_left (bonus_margin hd hr hl) h₂
  refine lt_of_lt_of_le ?_ h₁
  rw [charge,ite_eq_left ⟨rfl,hl⟩,middle_wt hl,changeAt,promotion,ite_eq_left ⟨rfl,hl⟩,
    show portion p (2*r) p.l r = prob p r from middle_portion hl le_rfl hld]
  linarith only [h]

theorem charge_nonneg (hm : 5 ≤ m) (p : EndpointParameters) (r : ℕ) :
    0 ≤ charge p m r := by
  rw [charge]
  split
  · next h =>
    have hr : (1 : ℚ) < r := by exact_mod_cast (by omega : 1 < r)
    have h₁ : (0 : ℚ) < r := by linarith
    have h₂ : (0 : ℚ) < (r : ℚ)-1 := by linarith
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg (wt_nonneg _ _ _ _)
    apply sub_nonneg.mpr
    rw [div_le_iff₀ h₁]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) h₂.le).trans_eq ?_
    field_simp
  exact le_rfl

theorem net_gain (hm : 5 ≤ m) (hm' : m < p.q) (hd : p.l+1 < p.d) (r : ℕ) :
    (↑(m-r : ℕ) : ℚ)*charge p m r ≤ gain p m r ∧
      (fractional p m r → (↑(m-r : ℕ) : ℚ)*charge p m r < gain p m r) := by
  by_cases h : 2*r = m ∧ r < p.l
  · obtain ⟨rfl,hl⟩ := h
    rw [show 2*r-r = r by omega]
    have e := middle_gain (by omega : 3 ≤ r) hl
    exact ⟨e.le,fun _ => e⟩
  rw [charge,ite_eq_right h,mul_zero]
  exact unchanged_gain hm' hd (by rw [promotion,ite_eq_right h])

end
end FranklWangUniform.Local
