module

public import Myers.ScalarRanges
public import Myers.LargeRatio
public import Myers.LimitEndpoints

@[expose] public section

/-! L3. The l ≥ 6 and l ≤ 5 estimates use different uniform lower
bounds for l/(l+1). This avoids locating the stationary point. -/
namespace Myers.K7.Limit
open Rect

def N (o : Bool) (s h : ℕ) : ℚ := h+s+(1+(o.toNat:ℚ))/2
def X (o : Bool) (s h : ℕ) : ℚ := (N o s h / 2)^s / s.factorial
def Y (o : Bool) (s h : ℕ) : ℚ := (N o s h / 2)^(s+o.toNat) / (s+o.toNat).factorial
def start (s : ℕ) := if s=2 then 96 else N0 s

def root3 (s : ℕ) : ℚ :=
  ([17320,14422,13160,12457,12009,11699,11472,11298,11161,11050,10958,
    10881,10816,10759,10710,10667,10629,10595,10564,10537,10512,10489,
    10468,10449,10431,10415,10400] : List ℕ)[s-2]! / (10000 : ℚ)

def ratio (s : ℕ) (x : ℚ) :=
  (root3 s*x+s-1)/((2-root3 s)*x+s)

def Checks (s : ℕ) : Prop :=
  64 ≤ start s ∧ 2*s+3 ≤ start s ∧ 1 < root3 s ∧ root3 s < 2 ∧ (root3 s)^s ≤ 3 ∧
  1 ≤ ratio s (start s) ∧
  5*(s+2:ℚ)*7 ≤ 12*s*(ratio s (start s))^(s-1) ∧
  5*(s+2:ℚ) ≤ (s:ℚ)*(((start s:ℚ)-5)/(s+5:ℚ))^(s-1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem checks (s : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28) : Checks s := by
  interval_cases s <;> unfold Checks <;> decide +kernel

theorem start_le (o : Bool) (s h : ℕ) (hh : cutoff o s - s ≤ h) :
    start s ≤ h+s := by
  unfold start
  unfold cutoff at hh
  split <;> split_ifs at hh <;> omega

theorem N_le (o : Bool) (s h : ℕ) : (h:ℚ)+s ≤ N o s h := by
  unfold N
  exact le_add_of_nonneg_right (by positivity)
