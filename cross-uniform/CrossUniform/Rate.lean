module

public import CrossUniform.Layers

@[expose] public section

open Finset
namespace CrossUniform
open Orders
variable {n k t u s r M N : ℕ} {P Q : ℕ → Fin n}

def rate (t u s r : ℕ) : ℚ := ((t:ℚ)+s)*(u+r)/((s+1:ℚ)*(r+1:ℚ))

theorem rate_eq (t u s r : ℕ) :
    rate t u s r * ((s+1:ℚ)*(r+1:ℚ)) = ((t:ℚ)+s)*(u+r) := by
  unfold rate
  exact div_mul_cancel₀ _ (mul_pos (by exact_mod_cast Nat.succ_pos s)
    (by exact_mod_cast Nat.succ_pos r)).ne'

theorem Split.blocks (sp : Split n k t s r u) (ht : 1 ≤ t)
    (hx : ¬(t = 1 ∧ n = 2*k)) (fr : Frame M N P Q)
    (hm : M = t+2*s) (hn : N = u+2*r) :
    let R := rate t u s r
    Block M (t-1) s P R ∧ Block N (u-1) r Q R ∧
      (0 < r → R*(r*(r+1 : ℚ)) < ((N:ℚ)-r)*(N-r-1)) := by
  intro R
  have hu := sp.pos
  obtain ⟨h1,h2,h3⟩ := sp.ratios ht hx
  have hr : 1 < R := by
    apply (lt_div_iff₀ (mul_pos (by exact_mod_cast Nat.succ_pos s : (0:ℚ)<s+1)
      (by exact_mod_cast Nat.succ_pos r : (0:ℚ)<r+1))).mpr
    rw [one_mul]
    exact_mod_cast h1
  have eq := rate_eq t u s r
  have em : (M:ℚ) = t+2*s := by exact_mod_cast hm
  have en : (N:ℚ) = u+2*r := by exact_mod_cast hn
  have hleft : R*(s*(s+1 : ℚ)) ≤ ((M:ℚ)-s)*(M-s-1) := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast Nat.succ_pos r : (0:ℚ)<r+1)
    rw [em]
    have h : (s:ℚ)*(u+r) ≤ (r+1:ℚ)*(t+s-1) := by
      have h' := Nat.cast_le (α := ℚ) |>.mpr h2
      push_cast [Nat.cast_sub (by omega : 1 ≤ t+s)] at h'
      exact h'
    have hp : 0 ≤ (t:ℚ)+s := by exact_mod_cast Nat.zero_le (t+s)
    unfold R
    linarith only [mul_le_mul_of_nonneg_left h hp,congrArg (fun z : ℚ => z*s) eq]
  have hright (hpos : 0 < r) : R*(r*(r+1 : ℚ)) < ((N:ℚ)-r)*(N-r-1) := by
    apply lt_of_mul_lt_mul_right _ (by exact_mod_cast Nat.zero_le (s+1) : (0:ℚ)≤s+1)
    rw [en]
    have h : (r:ℚ)*(t+s) < (s+1:ℚ)*(u+r-1) := by
      have h' := Nat.cast_lt (α := ℚ) |>.mpr (h3 hpos)
      push_cast [Nat.cast_sub (by omega : 1 ≤ u+r)] at h'
      exact h'
    have hp : 0 < (u:ℚ)+r := by exact_mod_cast (by omega : 0 < u+r)
    unfold R
    linarith only [mul_lt_mul_of_pos_left h hp,congrArg (fun z : ℚ => z*r) eq]
  have hh := sp.lower
  have ht' (e : t-1 = 0) : s = 0 := by
    have he : 0 < u-1 := by have := sp.rank;have := sp.total;omega
    rw [e,mul_zero] at hh
    by_contra hn
    exact (Nat.mul_pos (Nat.pos_of_ne_zero hn) he).not_ge hh
  have hu' (e : u-1 = 0) : r = 0 := by
    by_contra hn
    have h := sp.upper.resolve_right (fun h => hn h.2)
    rw [e,mul_zero] at h
    omega
  refine ⟨⟨fr.left,by omega,hr,hleft,ht'⟩,⟨fr.right,by omega,hr,?_,hu'⟩,hright⟩
  rcases Nat.eq_zero_or_pos r with h|h
  · have hp : (1:ℚ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    rw [h,Nat.cast_zero]
    nlinarith
  exact (hright h).le

theorem Split.tie (sp : Split n k t s r u) (ht : 1 ≤ t) (hs : 0 < s)
    (hm : M = t+2*s)
    (he : rate t u s r*(s*(s+1 : ℚ)) = ((M:ℚ)-s)*(M-s-1)) :
    optimal n k t (s-1) := by
  have eq := rate_eq t u s r
  rw [show (M:ℚ) = t+2*s by exact_mod_cast hm] at he
  have ht' : 0 < (t:ℚ)+s := by exact_mod_cast (by omega : 0 < t+s)
  have h : (s:ℚ)*(u+r) = (r+1:ℚ)*(t+s-1) := by
    apply mul_left_cancel₀ ht'.ne'
    linarith only [congrArg (fun z : ℚ => z*s) eq,congrArg (fun z : ℚ => z*((r:ℚ)+1)) he]
  have hr := sp.rank
  have hn := sp.total
  have hu := sp.pos
  have h1 : s*(u-1) = (r+1)*(t-1) := by
    apply (Nat.cast_inj (R := ℚ)).mp
    push_cast [Nat.cast_sub ht,Nat.cast_sub hu]
    linarith
  unfold optimal
  dsimp only
  rw [show k-t = s+r by omega,show n+t-2*k = u by omega,
    show t+u-2 = (t-1)+(u-1) by omega, Nat.sub_add_cancel hs]
  have h2 : (t-1)*(s+r+1) = s*(t-1+(u-1)) := by nlinarith
  rw [h2]
  exact ⟨by omega,Nat.mul_le_mul_right _ (Nat.sub_le _ _),le_rfl⟩

end CrossUniform
