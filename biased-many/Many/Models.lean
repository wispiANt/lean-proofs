module

public import Many.Star
public import Many.Diagonal

@[expose] public section


open Finset
namespace EF
open Weighted
variable {n r t k : ℕ} {p : ℝ}

theorem peaks_scale {f g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (he : ∀ a ≤ k, f a = c*g a) : peaks k f = peaks k g := by
  obtain ⟨i,hi⟩ := exists_peak k f
  obtain ⟨j,hj⟩ := exists_peak k g
  obtain ⟨hi,hfi⟩ := peak_iff.mp hi
  obtain ⟨hj,hgj⟩ := peak_iff.mp hj
  have e : best k f = c*best k g := by
    apply le_antisymm
    · rw [he i hi] at hfi
      exact hfi.trans (mul_le_mul_of_nonneg_left (below hi) hc.le)
    · exact (mul_le_mul_of_nonneg_left hgj hc.le).trans ((he j hj).symm.trans_le (below hj))
  ext i
  rw [peak_iff,peak_iff,e]
  exact and_congr_right fun h => by rw [he _ h,mul_le_mul_iff_right₀ hc]

theorem short_score (hn : t ≤ n) (hs : n-t < r) :
    P p r t n = P p r t t * (p^r*(1+n*odds p))^(n-t) := by
  have e : S (odds p) n 1 = 1+n*odds p := by simp [S,sum_range_succ]
  have z (m : ℕ) : S (odds p) m 0 = 1 := by simp [S]
  simp only [P,W,Nat.div_eq_of_lt hs,Nat.mod_eq_of_lt hs,Nat.sub_self,Nat.zero_div,
    Nat.zero_mod,Nat.sub_zero,pow_zero,mul_one,z,e]
  rw [mul_pow,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hs.le,← pow_mul,
    ← pow_mul,← pow_mul,← mul_assoc,← pow_add,Nat.mul_comm r (n-t),← Nat.add_mul,Nat.add_sub_of_le hn]

theorem singleton_peak (f : ℕ → ℝ) : peaks 0 f = {0} := by simp [peaks,best]

theorem model_rules (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5/2 ≤ r*(1-p)) :
    Models p r n t := by
  have h : 0 < p := by linarith
  have hrp : 0 < r := by omega
  have hw : RangeOK (odds p) r := by
    unfold RangeOK odds
    exact ⟨div_pos (by linarith) h,by rw [div_mul_eq_mul_div,le_div_iff₀ h]; linarith⟩
  let f := fun l => P p r t (n-l)
  have ep : peaks (n-t) f = peaks (n-t) (score (odds p) r n t) :=
    peaks_scale (show 0 < p^(n*r) by positivity) fun l hl =>
      (product_normal h hrp (by omega)).symm
  have norm (a : ℕ) (ha : a ≤ (n-t)/r) :
      V p r t a = p^n * single (odds p) r n t a := by
    have := (Nat.le_div_iff_mul_le hrp).mp ha
    rw [Nat.mul_comm] at this
    exact (single_normal h (by omega)).symm
  have ev := peaks_scale (show 0 < p^n by positivity) norm
  have cls (l : ℕ) (hl : l ∈ peaks (n-t) f) :
      (l = 0 ∧ ¬ r ∣ n-t) ∨ ∃ a ∈ peaks ((n-t)/r) (V p r t), l = n-t-r*a := by
    rw [ev]
    rw [ep] at hl
    exact (classify hr ht hn hw hl).imp_left fun e => ⟨e.1,e.2.1⟩
  refine ⟨?_,by change (peaks (n-t) f).card ≤ 2; rw [ep]; exact peak_card hr ht hn hw,cls,?_,?_,?_⟩
  · apply profile
    intro i hi he
    rw [norm i (by omega),norm (i+1) (by omega),mul_le_mul_iff_right₀ (by positivity)] at he
    rw [norm (i+2) hi,norm (i+1) (by omega),mul_lt_mul_iff_right₀ (by positivity)]
    exact single_turns hr hw i hi he
  · intro hu
    have a := star_sets hr ht hn hw hu
    have b := star_only hr ht hn hw hu
    change (n-t ∈ peaks (n-t) f ↔ _) ∧ (0 ∈ peaks ((n-t)/r) (V p r t) ↔ _) ∧
      (_ → peaks (n-t) f = _ ∧ peaks ((n-t)/r) (V p r t) = _) ∧
      (_ → peaks (n-t) f = _ ∧ peaks ((n-t)/r) (V p r t) = _)
    rw [ep,ev]
    exact ⟨⟨fun e => b (.inl e),fun e => (a e).1.1⟩,
      ⟨fun e => b (.inr e),fun e => (a e).1.2⟩,
      fun e => (a e.le).2.1 e,fun e => (a e.le).2.2 e⟩
  · intro he
    subst n
    simp [topP,topV,best]
  · intro _ hs
    have ez : peaks ((n-t)/r) (V p r t) = {0} := by
      rw [Nat.div_eq_of_lt hs,singleton_peak]
    obtain ⟨l,hl⟩ := exists_peak (n-t) f
    have endpt : l = 0 ∨ l = n-t := by
      rcases cls l hl with h0|⟨a,ha,e⟩
      · exact .inl h0.1
      rw [ez,mem_singleton] at ha
      exact .inr (by simpa [ha] using e)
    have et : f (n-t) = P p r t t := by simp [f,Nat.sub_sub_self hn]
    have en : f 0 = P p r t n := by simp [f]
    have mx := (peak_iff.mp hl).2
    refine ⟨ez,short_score hn hs,?_,?_⟩
    · change 0 ∈ peaks (n-t) f ↔ _
      rw [peak_iff,← en,← et]
      exact ⟨fun h0 => (below le_rfl).trans h0.2,fun he =>
        ⟨Nat.zero_le _,mx.trans (by rcases endpt with rfl|rfl; exact le_rfl; exact he)⟩⟩
    · change n-t ∈ peaks (n-t) f ↔ _
      rw [peak_iff,← en,← et]
      exact ⟨fun h0 => (below (Nat.zero_le _)).trans h0.2,fun he =>
        ⟨le_rfl,mx.trans (by rcases endpt with rfl|rfl; exact he; exact le_rfl)⟩⟩
end EF
