module

public import Myers.SamplingEdgeBound
public import Myers.SamplingData1
public import Myers.SamplingData2
public import Myers.SamplingData3
public import Myers.SamplingData4
public import Myers.SamplingData5
public import Myers.SamplingData6
public import Myers.SamplingData7
public import Myers.SamplingData8

@[expose] public section

namespace Myers.Sampling

namespace Row1
theorem cost_ok : ∀ i, edgeAt row i (1/3) ≤ 0 ∧ edgeAt row i (19/50) ≤ 0 := by
  decide +kernel
theorem allowed {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hl : 1/3 ≤ (pairSum (colour π) : ℚ)/n^2) (hu : (pairSum (colour π) : ℚ)/n^2 ≤ 19/50) :
    Allowed row (colour π) := edge_bound hn hl hu cost_ok
end Row1

namespace Row2
theorem cost_ok : ∀ i, edgeAt row i (1/3) ≤ 0 ∧ edgeAt row i (19/50) ≤ 0 := by
  decide +kernel
theorem allowed {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hl : 1/3 ≤ (pairSum (colour π) : ℚ)/n^2) (hu : (pairSum (colour π) : ℚ)/n^2 ≤ 19/50) :
    Allowed row (colour π) := edge_bound hn hl hu cost_ok
end Row2

namespace Row3
theorem cost_ok : ∀ i, edgeAt row i (1/3) ≤ 0 ∧ edgeAt row i (19/50) ≤ 0 := by
  decide +kernel
theorem allowed {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hl : 1/3 ≤ (pairSum (colour π) : ℚ)/n^2) (hu : (pairSum (colour π) : ℚ)/n^2 ≤ 19/50) :
    Allowed row (colour π) := edge_bound hn hl hu cost_ok
end Row3

namespace Row4
theorem cost_ok : ∀ i, edgeAt row i (1/3) ≤ 0 ∧ edgeAt row i (19/50) ≤ 0 := by
  decide +kernel
theorem allowed {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hl : 1/3 ≤ (pairSum (colour π) : ℚ)/n^2) (hu : (pairSum (colour π) : ℚ)/n^2 ≤ 19/50) :
    Allowed row (colour π) := edge_bound hn hl hu cost_ok
end Row4

namespace Row5
theorem cost_ok : ∀ i, edgeAt row i (19/50) ≤ 0 ∧ edgeAt row i (21/50) ≤ 0 := by
  decide +kernel
theorem allowed {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hl : 19/50 ≤ (pairSum (colour π) : ℚ)/n^2) (hu : (pairSum (colour π) : ℚ)/n^2 ≤ 21/50) :
    Allowed row (colour π) := edge_bound hn hl hu cost_ok
end Row5

namespace Row6
theorem cost_ok : ∀ i, edgeAt row i (19/50) ≤ 0 ∧ edgeAt row i (21/50) ≤ 0 := by
  decide +kernel
theorem allowed {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hl : 19/50 ≤ (pairSum (colour π) : ℚ)/n^2) (hu : (pairSum (colour π) : ℚ)/n^2 ≤ 21/50) :
    Allowed row (colour π) := edge_bound hn hl hu cost_ok
end Row6

namespace Row7
theorem cost_ok : ∀ i, edgeAt row i (21/50) ≤ 0 ∧ edgeAt row i (13/25) ≤ 0 := by
  decide +kernel
theorem allowed {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hl : 21/50 ≤ (pairSum (colour π) : ℚ)/n^2) (hu : (pairSum (colour π) : ℚ)/n^2 ≤ 13/25) :
    Allowed row (colour π) := edge_bound hn hl hu cost_ok
end Row7

namespace Row8
theorem cost_ok : ∀ i, edgeAt row i (21/50) ≤ 0 ∧ edgeAt row i (13/25) ≤ 0 := by
  decide +kernel
theorem allowed {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hl : 21/50 ≤ (pairSum (colour π) : ℚ)/n^2) (hu : (pairSum (colour π) : ℚ)/n^2 ≤ 13/25) :
    Allowed row (colour π) := edge_bound hn hl hu cost_ok
end Row8
end Myers.Sampling
