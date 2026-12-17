def bracket(m):
 p=2**256
 for i in reversed(range(257)):
  if (p+2**i)**m <= (m+1)<< (256*m): p+=2**i
 return p
print("""module

public import Chet.Check

public section

namespace Chet
set_option maxRecDepth 100000
set_option maxHeartbeats 0
""")
for m in range(1,128):
 print(f'private theorem c{m} : ∃ p, valid {m} p = true := ⟨{bracket(m)}, by decide +kernel⟩')
print("""
theorem certified : ∀ m : Nat, 1 ≤ m → m < 128 → ∃ p, valid m p = true
  | 0, h, _ => by omega""")
for m in range(1,128): print(f'  | {m}, _, _ => c{m}')
print('  | n+128, _, h => by omega\n\nend Chet')
