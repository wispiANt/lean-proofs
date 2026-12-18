module

public import NearHalf.Blocks

@[expose] public section

/-! Tokushige's 2007 Conjecture 2. -/
open EF Finset
namespace NearHalf
variable {n r t : ℕ} {F : Family n}

theorem star_size (r t n : ℕ) :
    size r t n (lowerStar n t) 0 = central (n-t) ∧
    size r t n (upperStar n t) 0 = central (n-t) := by
  simp [size,lowerStar,upperStar,← mid_choose,mid]
  exact (mid_choose _).symm

theorem one_size (hr : 4 ≤ r) (hn : t+r+2 ≤ n) :
    size r t n (oneRank n r t) 1 =
      (t+r)*central (n-t-r)+second (n-t-r) := by
  let N := n-t-r
  have h := mid_bounds (show 2 ≤ N by unfold N; omega)
  have e : oneRank n r t = t+r-1+mid N := rfl
  rw [e]
  simp only [size,sum_range_succ,sum_range_zero,Nat.mul_one,Nat.sub_zero,Nat.choose_zero_right,
    Nat.choose_one_right,if_pos (show t+r ≤ t+r-1+mid N by omega),
    if_pos (show t+r-1 ≤ t+r-1+mid N by omega),zero_add,one_mul,
    show t+r-1+mid N-(t+r) = mid N-1 by omega,Nat.add_sub_cancel_left,
    Nat.sub_add_eq]
  unfold second N
  rw [mid_choose,add_comm]

theorem compare_zero (ht : 1 ≤ t) (h : V r t 1 ≤ V r t 0) : t ≤ threshold r := by
  have h' : V r t 1 / V r t 0 ≤ 1 := (div_le_one (V_pos ..)).mpr h
  rw [V_ratio,div_le_one (by positivity)] at h'
  have le : t+r+1 ≤ 2^r := by exact_mod_cast h'
  unfold threshold; omega

theorem compare_one (h : V r t 0 ≤ V r t 1) : threshold r ≤ t := by
  have h' : 1 ≤ V r t 1 / V r t 0 := (one_le_div (V_pos ..)).mpr h
  rw [V_ratio,one_le_div (by positivity)] at h'
  have le : 2^r ≤ t+r+1 := by exact_mod_cast h'
  unfold threshold; omega

def Winner (r t : ℕ) (F : Family n) :=
  if t < threshold r then Model r t 0 (lowerStar n t) F ∨ Model r t 0 (upperStar n t) F
  else Model r t 1 (oneRank n r t) F

def optimum (r t n : ℕ) :=
  if t < threshold r then size r t n (lowerStar n t) 0 else size r t n (oneRank n r t) 1

theorem model_valid {a k : ℕ} (h : Model r t a k F) :
    (Intersecting r t F ∧ Antichain F) ∧ F.card = size r t n k a := by
  obtain ⟨C,hC,rfl⟩ := h
  obtain ⟨i,_,a,c⟩ := (realized (k := k) (hC.ge.trans (card_finset_fin_le C))).2 C hC
  exact ⟨⟨i,a⟩,c⟩

theorem winner_valid (h : Winner r t F) :
    (Intersecting r t F ∧ Antichain F) ∧ F.card = optimum r t n := by
  unfold Winner at h
  unfold optimum
  split
  next lt =>
    rw [if_pos lt] at h
    rcases h with h|h
    · exact model_valid h
    rw [(star_size r t n).1,← (star_size r t n).2]
    exact model_valid h
  next ge => rw [if_neg ge] at h; exact model_valid h

theorem beats (h : Greatest r t F) {a : ℕ} (fit : t+r*a ≤ n) (k : ℕ) :
    size r t n k a ≤ F.card := by
  obtain ⟨C,hC⟩ := core_exists fit
  obtain ⟨i,_,a,c⟩ := (realized (k := k) fit).2 C hC
  exact c.ge.trans (h.2.2 _ i a)

theorem winner_of_block (hr : 4 ≤ r) (ht : 1 ≤ t) (hu : t ≤ 2^(r+1)-3*r-1)
    (hn : t+r+2 ≤ n) {I : Finset ℕ} (hi : Peaks r t I)
    (g : Greatest r t F) {a : ℕ} (ha : a ∈ I) {C : PointSet n}
    (hc : C.card = t+r*a) (sub : F ⊆ omissions C a) : Winner r t F := by
  have h1 := beats g (by simpa using (show t+r ≤ n by omega) : t+r*1 ≤ n) (oneRank n r t)
  rw [one_size hr hn] at h1
  obtain ⟨e,fr⟩ := frame_exists C
  have mem := printed_subset (by omega : 3 ≤ r) ht hu hi ha
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · simp only [Nat.mul_zero,Nat.add_zero] at hc
    have le := compare_zero ht ((hi.2 _).mp ha 1)
    have star := star_bound fr g.2.1 sub
    rw [hc] at star
    have lt : t < threshold r := by
      by_contra! ge
      have eq : t+r+1 = 2^r := by unfold threshold at *; omega
      have tie := finite_tie (by omega : 2 ≤ n-t-r) (by omega : 3 ≤ r) eq
      rw [Nat.sub_add_cancel (by omega : r ≤ n-t)] at tie
      exact tie.not_ge (h1.trans star.1)
    have h0 := beats g (by simpa using (show t ≤ n by omega) : t+r*0 ≤ n) (lowerStar n t)
    rw [(star_size ..).1] at h0
    rw [Winner,if_pos lt]
    rcases star.2 h0 with h|h
    · exact .inl ⟨C,by simpa using hc,h⟩
    · exact .inr ⟨C,by simpa using hc,h⟩
  · have le := compare_one ((hi.2 _).mp ha 0)
    rw [Winner,if_neg le.not_gt]
    refine ⟨C,hc,?_⟩
    simp only [Nat.mul_one] at hc
    have one := one_bound fr g.2.1 sub (by omega) (by omega)
    rw [hc,Nat.sub_add_eq] at one
    apply eq_of_subset_of_card_le
    · exact fun X hx => mem_filter.mpr ⟨sub hx,one.2 h1 X hx⟩
    rw [count_layer (r := r) (t := t) C (by simpa using hc),one_size hr hn]
    exact h1

theorem conjecture2 : Conjecture2 := by
  intro r t hr _ ht hu
  obtain ⟨I,hi⟩ := peaks_exist (by omega : 3 ≤ r) t
  obtain ⟨N,contain⟩ := eventual_containment hr ht hi
  refine ⟨N+t+r+2,by omega,?_⟩
  intro n hn
  have h : t+r+2 ≤ n := by omega
  have winner (F : Family n) (g : Greatest r t F) : Winner r t F := by
    obtain ⟨a,ha,C,hc,s⟩ := contain n (by omega) F g
    exact winner_of_block hr ht hu h hi g ha hc s
  obtain ⟨G,g⟩ := greatest_exists n r t (by omega)
  have opt := winner_valid (winner G g)
  have bound (F : Family n) (hf : Intersecting r t F ∧ Antichain F) : F.card ≤ optimum r t n :=
    (g.2.2 F hf.1 hf.2).trans opt.2.le
  refine ⟨realized (by simp; omega),realized (by simp; omega),realized (by simp; omega),
    ⟨G,opt⟩,bound,fun F => ⟨?_,winner_valid⟩⟩
  rintro ⟨⟨i,a⟩,eq⟩
  exact winner F ⟨i,a,fun A hA ha => (bound A ⟨hA,ha⟩).trans eq.ge⟩

end NearHalf
