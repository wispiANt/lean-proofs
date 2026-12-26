module

public import CrossUniform.PairCount

@[expose] public section

open Finset
namespace CrossUniform
open Orders

def mass (M N s r : ℕ) (i : ℤ) : ℚ :=
  (M.choose (ask s i):ℚ)*N.choose (ask r i)

structure Genuine (M N s r : ℕ) (i : ℤ) : Prop where
  lo : 0 ≤ (s:ℤ)+i
  lo' : 0 ≤ (r:ℤ)+i
  hi : ask s i ≤ M
  hi' : ask r i ≤ N

variable {n M N s r k t u : ℕ} {P Q : ℕ → Fin n} {A B : Family n} {i y : ℤ}
  {I : Code M → Code N → ℤ} {R : ℚ}

theorem Genuine.pos (hg : Genuine M N s r i) : 0 < mass M N s r i :=
  mul_pos (by exact_mod_cast Nat.choose_pos hg.hi) (by exact_mod_cast Nat.choose_pos hg.hi')

open Classical in
noncomputable def event (I : Code M → Code N → ℤ) (i : ℤ) (o : Code M) (p : Code N) : ℚ :=
  if i ≤ I o p then 1 else 0

theorem event_eq {D : Point n → Point n → Prop}
    (hi : Last M N P Q s r D I) (ha : ask s i ≤ M) (hb : ask r i ≤ N)
    (o : Code M) (ho : o ∈ space M) (p : Code N) (hp : p ∈ space N) :
    event I i o p = test N Q (D (pref M P o (ask s i))) (ask r i) p := by
  have he := hi o ho p hp i
  rw [passes,and_iff_right ha,and_iff_right hb] at he
  unfold event test hit
  split <;> split <;> grind

theorem Frame.first_layer (fr : Frame M N P Q) (ha : Shifted A) (hu : A ⊆ layer n k)
    (hm : M = t+2*s) (hk : k = t+s+r)
    (hi : Last M N P Q s r (request (ground M P) (ground N Q) A) I)
    (hg : Genuine M N s r i) :
    ((atRank (ground M P) A s i).card:ℚ) = joint M N (event I i) * mass M N s r i := by
  rw [fr.rank_count ha hu hm hk hg.lo hg.lo',← pair_density fr hg.hi hg.hi']
  exact congrArg (· * mass M N s r i) (mean_congr fun o ho => mean_congr
    fun p hp => (event_eq hi hg.hi hg.hi' o ho p hp).symm)

def TightLayer (M N s r : ℕ) (P Q : ℕ → Fin n) (R : ℚ) (A : Family n) (y : ℤ) :=
  let D := request (ground M P) (ground N Q) A
  let a := ask s (1-y)
  let b := ask r (1-y)
  (∀ o ∈ space M, TightForm N r Q R b (D (pref M P o a))) ∧
  (∀ p ∈ space N, TightForm M s P R a (outer D b (pref N Q p (N-ask r y))))

theorem Frame.second_layer (fr : Frame M N P Q) (ha : Shifted A) (hne : A.Nonempty)
    (hc : admissible k t A B) (hm : M = t+2*s) (hn : N = u+2*r) (hk : k = t+s+r)
    (ht : 1 ≤ t) (hu : 1 ≤ u)
    (bl : Block M (t-1) s P R) (br : Block N (u-1) r Q R)
    (hi : Last M N P Q s r (request (ground M P) (ground N Q) A) I)
    (hg : Genuine M N s r y) :
    let z := fun o p => R^(I o p)
    let lhs := ((atRank (ground M P) B s y).card:ℚ) * joint M N z
    let rhs := (joint M N z - joint M N (fun o p => z o p * event I (1-y) o p)) * mass M N s r y
    lhs ≤ rhs ∧ (lhs = rhs → TightLayer M N s r P Q R A y) := by
  intro z lhs rhs
  let a := ask s (1-y)
  let b := ask r (1-y)
  let a' := M-ask s y
  let b' := N-ask r y
  have lo := hg.lo
  have lo' := hg.lo'
  have aa : a = 0 ∨ a' = a+(t-1) := by unfold a a' ask;omega
  have bb : b = 0 ∨ b' = b+(u-1) := by unfold b b' ask;omega
  have ea : a' ≤ M := Nat.sub_le _ _
  have eb : b' ≤ N := Nat.sub_le _ _
  have ax : ask s (1-y) ≤ M := by change a ≤ M;omega
  have bx : ask r (1-y) ≤ N := by change b ≤ N;omega
  let D := request (ground M P) (ground N Q) A
  let H := both D a b
  let Z := joint M N z
  let E := joint M N (fun o p => z o p * event I (1-y) o p)
  let G := joint M N (fun o => test N Q (H (pref M P o a')) b')
  have hstep := two_orders bl br (fr.tests ha hne) hi aa ea bb eb
  have eq : joint M N (fun o p => z o p * test N Q (D (pref M P o a)) b p) = E :=
    mean_congr fun o ho => mean_congr fun p hp =>
      congrArg (z o p * ·) (event_eq hi ax bx o ho p hp).symm
  have hle : E ≤ Z*G := eq.ge.trans hstep.1
  have hg' : G * mass M N s r y = pairCount (ground M P) (ground N Q) a' b' H := by
    have h := pair_density fr ea eb H
    unfold a' b' at h
    rw [Nat.choose_symm hg.hi,Nat.choose_symm hg.hi'] at h
    exact h
  have hcnt := fr.dual_count ha hc hm hk hg.lo hg.lo' hg.hi hg.hi'
  have hz : 0 ≤ Z := by
    have hp : 0 < R := by linarith [bl.rate]
    exact div_nonneg (sum_nonneg fun _ _ => div_nonneg
      (sum_nonneg fun _ _ => (zpow_pos hp _).le) (space_pos _).le) (space_pos _).le
  have hb : ((atRank (ground M P) B s y).card:ℚ) + G*mass M N s r y ≤ mass M N s r y := by
    rw [hg']
    unfold mass
    exact_mod_cast hcnt
  have aux := mul_le_mul_of_nonneg_left hb hz
  change _ * Z ≤ (Z-E)*mass M N s r y ∧ (_ * Z = (Z-E)*mass M N s r y → _)
  constructor
  · linarith only [aux,mul_le_mul_of_nonneg_right hle hg.pos.le]
  intro he
  have htight : E = Z*G := by
    by_contra h
    linarith only [aux,he,mul_lt_mul_of_pos_right (hle.lt_of_ne h) hg.pos]
  exact hstep.2 (eq.trans htight)

end CrossUniform
