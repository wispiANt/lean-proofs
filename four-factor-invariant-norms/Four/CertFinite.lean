module

public import Four.CertAutos
public import Four.CertData4
public import Four.CertData5
public import Four.CertData6
public import Four.CertData7

@[expose] public section

namespace UI4.Small.Cert
variable {n r : ℕ} [NeZero n]

/-- The two substantial checks are positivity of all 230 upper triangles
and cancellation of the trace-orbit polynomial. The last check inspects
which localizing factors have an identity in their list. -/
def verify (A : Autos n r) (d : ℤ) (bs : List Block) : Bool :=
  decide (0 < d) && bs.all Block.ok && (residual A d bs).isEmpty && decide (enough A bs)

theorem sound {A : Autos n r} [NeZero r] (h : A.Valid) (hn : 4 ≤ n)
    {bs : List Block} {d : ℤ} (e : verify A d bs = true)
    (m : Type*) [Fintype m] [DecidableEq m] : Goal m n T ∧ Sharp m n T := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at e
  obtain ⟨⟨⟨hp,hg⟩,c⟩,w⟩ := e
  exact ⟨goal_of_cancel A h hn hp hg c,sharp_of_cancel A h hn hg c w⟩

def checks := verify A4 d4 bs4 && verify A5 d5 bs5 && verify A6 d6 bs6 && verify A7 d7 bs7

theorem small_of_checks (hc : checks = true)
    (m : Type*) [Fintype m] [DecidableEq m] (hn : 4 ≤ n) (hl : n ≤ 7) :
    Goal m n T ∧ Sharp m n T := by
  simp only [checks,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c4,c5⟩,c6⟩,c7⟩ := hc
  have e : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact sound valid4 hn c4 m
  · exact sound valid5 hn c5 m
  · exact sound valid6 hn c6 m
  · exact sound valid7 hn c7 m

end UI4.Small.Cert
