module

public import Alspach.BMRest

@[expose] public section

/-! BM `h = 1` rest: gadget B (`n ≡ 0 mod 6`), the cycle `vB` and the triangles `QB`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
/-! ## Gadget B: `n ≡ 0 (mod 6)`, `G = {2, 4}` -/

/-- The joined Lemma 3.2 cycles: `0, 4, 8, 6, 10, 14, 12, ..., n-2, 2`, then
`n-1, 3, 7, 5, 9, 13, 11, ..., n-3, 1`. -/
def vB (n i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i < n / 2 then
    (if i = n / 2 - 1 then 2
     else if (i - 1) % 3 = 0 then 6 * ((i - 1) / 3) + 4
     else if (i - 1) % 3 = 1 then 6 * ((i - 1) / 3) + 8
     else 6 * ((i - 1) / 3) + 6)
  else if i = n / 2 then n - 1
  else if i = n - 1 then 1
  else if (i - n / 2 - 1) % 3 = 0 then 6 * ((i - n / 2 - 1) / 3) + 3
  else if (i - n / 2 - 1) % 3 = 1 then 6 * ((i - n / 2 - 1) / 3) + 7
  else 6 * ((i - n / 2 - 1) / 3) + 5

/-- BM Lemma 3.2 on the even and on the odd vertices, with differences `2, 4`. -/
def QB (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (n / 6)).map (fun i => (6 * i + 1, 6 * i + 3, 6 * i + 5)) ++
    (List.range (n / 6)).map (fun i => (6 * i + 2, 6 * i + 4, 6 * i + 6))

theorem qb1 {q : ℕ} (hq : q < n / 6) : (6 * q + 1, 6 * q + 3, 6 * q + 5) ∈ QB n :=
  List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩)

theorem qb2 {q : ℕ} (hq : q < n / 6) : (6 * q + 2, 6 * q + 4, 6 * q + 6) ∈ QB n :=
  List.mem_append_right _ (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩)

theorem qb_len : (QB n).length = 2 * (n / 6) := by simp [QB]; ring


end BMRest
end Alspach
