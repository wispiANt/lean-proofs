module
public import EvenHulls.CutsSmall
@[expose] public section
noncomputable section
namespace EvenHulls.Small
open Real
def t5 : ℕ → ℤ
  | 0 => 3090
  | 1 => 8090
  | 2 => 10000
  | 3 => 8090
  | 4 => 3090
  | 5 => -3090
  | 6 => -8090
  | 7 => -10000
  | 8 => -8090
  | 9 => -3090
  | _ => 0

set_option maxHeartbeats 4000000 in
lemma valid5 : Table 5 t5 := by
  apply table _ (by decide +kernel) (by decide +kernel)
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl <;>
    norm_num [t5,sp,tri,abs_le]


def t6 : ℕ → ℤ
  | 0 => 2588
  | 1 => 7071
  | 2 => 9659
  | 3 => 9659
  | 4 => 7071
  | 5 => 2588
  | 6 => -2588
  | 7 => -7071
  | 8 => -9659
  | 9 => -9659
  | 10 => -7071
  | 11 => -2588
  | _ => 0

set_option maxHeartbeats 4000000 in
lemma valid6 : Table 6 t6 := by
  apply table _ (by decide +kernel) (by decide +kernel)
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl <;>
    norm_num [t6,sp,tri,abs_le]


def t7 : ℕ → ℤ
  | 0 => 2225
  | 1 => 6235
  | 2 => 9010
  | 3 => 10000
  | 4 => 9010
  | 5 => 6235
  | 6 => 2225
  | 7 => -2225
  | 8 => -6235
  | 9 => -9010
  | 10 => -10000
  | 11 => -9010
  | 12 => -6235
  | 13 => -2225
  | _ => 0

set_option maxHeartbeats 4000000 in
lemma valid7 : Table 7 t7 := by
  apply table _ (by decide +kernel) (by decide +kernel)
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;>
    norm_num [t7,sp,tri,abs_le]


def t8 : ℕ → ℤ
  | 0 => 1951
  | 1 => 5556
  | 2 => 8315
  | 3 => 9808
  | 4 => 9808
  | 5 => 8315
  | 6 => 5556
  | 7 => 1951
  | 8 => -1951
  | 9 => -5556
  | 10 => -8315
  | 11 => -9808
  | 12 => -9808
  | 13 => -8315
  | 14 => -5556
  | 15 => -1951
  | _ => 0

set_option maxHeartbeats 4000000 in
lemma valid8 : Table 8 t8 := by
  apply table _ (by decide +kernel) (by decide +kernel)
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;>
    norm_num [t8,sp,tri,abs_le]


def t10 : ℕ → ℤ
  | 0 => 1564
  | 1 => 4540
  | 2 => 7071
  | 3 => 8910
  | 4 => 9877
  | 5 => 9877
  | 6 => 8910
  | 7 => 7071
  | 8 => 4540
  | 9 => 1564
  | 10 => -1564
  | 11 => -4540
  | 12 => -7071
  | 13 => -8910
  | 14 => -9877
  | 15 => -9877
  | 16 => -8910
  | 17 => -7071
  | 18 => -4540
  | 19 => -1564
  | _ => 0

set_option maxHeartbeats 4000000 in
lemma valid10 : Table 10 t10 := by
  apply table _ (by decide +kernel) (by decide +kernel)
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [t10,sp,tri,abs_le]


def t12 : ℕ → ℤ
  | 0 => 1305
  | 1 => 3827
  | 2 => 6088
  | 3 => 7934
  | 4 => 9239
  | 5 => 9914
  | 6 => 9914
  | 7 => 9239
  | 8 => 7934
  | 9 => 6088
  | 10 => 3827
  | 11 => 1305
  | 12 => -1305
  | 13 => -3827
  | 14 => -6088
  | 15 => -7934
  | 16 => -9239
  | 17 => -9914
  | 18 => -9914
  | 19 => -9239
  | 20 => -7934
  | 21 => -6088
  | 22 => -3827
  | 23 => -1305
  | _ => 0

set_option maxHeartbeats 4000000 in
lemma valid12 : Table 12 t12 := by
  apply table _ (by decide +kernel) (by decide +kernel)
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [t12,sp,tri,abs_le]

end EvenHulls.Small
