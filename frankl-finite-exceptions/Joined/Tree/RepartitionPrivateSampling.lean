module

public import Joined.Tree.RepartitionPrivatePairCost

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- A fixed-size sample space for one private continuation, on each
of the two parts simultaneously. -/
abbrev RepartitionPrivateSeed (m N k l : ℕ) := {p : OrderPair m N // p ∈ privateTrialFixers m N k l false}

noncomputable def privateCentralTransport {m N k l : ℕ} (U : Row m) (V : Row N) :
    OrderPair m N :=
  if h : (privateTrialOrders k l false U V).Nonempty then Classical.choose h else (1,1)

theorem private_central_transport_mem {m N k l : ℕ} (U : Row m) (V : Row N)
    (hU : U ∈ slice m k) (hV : V ∈ slice N l) (hI : 2*k ≤ m) (hO : 2*l ≤ N) :
    privateCentralTransport (k := k) (l := l) U V ∈ privateTrialOrders k l false U V := by
  have h := private_trial_order_nonempty k l false U V hU hV hI hO
  rw [privateCentralTransport,dif_pos h]
  exact Classical.choose_spec h

/-- A seed chosen independently of the central row gives exactly
its conditional ordinary-order law. -/
theorem private_cutoff_seed_order {m N k l : ℕ} (U : Row m) (V : Row N)
    (hU : U ∈ slice m k) (hV : V ∈ slice N l) (hI : 2*k ≤ m) (hO : 2*l ≤ N)
    (F : OrderPair m N → ℝ) :
    (𝔼 r : RepartitionPrivateSeed m N k l, F (privateCentralTransport (k := k) (l := l) U V*r.val)) =
      𝔼 p ∈ privateTrialOrders k l false U V, F p := by
  let p := privateCentralTransport (k := k) (l := l) U V
  have hp := private_central_transport_mem U V hU hV hI hO
  obtain ⟨hpI,hpO⟩ := mem_product.mp hp
  have heI := (mem_filter.mp hpI).2
  have heO := (mem_filter.mp hpO).2
  change p.1 • privateTrialCentral m k false = U at heI
  change p.2 • privateTrialCentral N l false = V at heO
  calc
    _ = 𝔼 r ∈ privateTrialFixers m N k l false, F (p*r) := by
      exact expect_nbij Subtype.val (fun r _ => r.property) (fun _ _ => rfl)
        (fun _ _ _ _ h => Subtype.ext h) (fun r hr => ⟨⟨r,hr⟩,mem_univ _,rfl⟩)
    _ = _ := by rw [private_trial_order_completion k l false p,heI,heO]

/-- Read the ordinary private cutoff using one seed while the
central rows of the current positional state stay fixed. -/
noncomputable def repartitionReadCutoff {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d) (p : OrderPair m N)
    (x : Fin d → Bool) (s : RepartitionPrivateSeed m N A.K A.g) : ℤ :=
  A.clippedCutoff 1 (privateCentralTransport (k := A.K) (l := A.g) (p.1 • B.inside x) (p.2 • B.outside x)*s.val)

theorem repartition_read_cutoff_law {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d) (p : OrderPair m N)
    (x : Fin d → Bool) (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) (F : ℤ → ℝ) :
    (𝔼 s : RepartitionPrivateSeed m N A.K A.g, F (repartitionReadCutoff A B p x s)) =
      𝔼 q ∈ privateTrialOrders A.K A.g false (p.1 • B.inside x) (p.2 • B.outside x),
        F (A.clippedCutoff 1 q) := by
  exact private_cutoff_seed_order (p.1 • B.inside x) (p.2 • B.outside x)
    (mem_powersetCard.mpr ⟨subset_univ _,(card_smul_finset _ _).trans (B.insideSize x)⟩)
    (mem_powersetCard.mpr ⟨subset_univ _,(card_smul_finset _ _).trans (B.outsideSize x)⟩)
    hI hO (fun q => F (A.clippedCutoff 1 q))

end WindowTree
