module

public import DebSokal.OrderFour.Identities

/-!
# Consecutive rows and the exact support criterion

Separate strict positivity on supported consecutive quadruples from the full minor
statement. The order-three result supplies the signs of the auxiliary minors, while
triangularity handles unsupported quadruples.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Join
open Triangles

def Adjacent (M : Array2) := ∀ (n : ℕ) (c : Fin 4 → ℕ), StrictMono c →
  (∀ i, c i ≤ n+i.val) → 0 < Triangles.det M (fun i => n+i.val) c

def Exact (M : Array2) (n : ℕ) := ∀ (r c : Fin n → ℕ), StrictMono r → StrictMono c →
  0 ≤ Triangles.det M r c ∧ (0 < Triangles.det M r c ↔ ∀ i, c i ≤ r i)

variable {M : Array2} {j : Fin 4 → ℕ} {a b c d : ℕ}

lemma increasing (x : a < b) (y : b < c) (z : c < d) : StrictMono ![a,b,c,d] := by
  apply Fin.strictMono_iff_lt_succ.mpr
  simp only [Fin.forall_fin_succ]
  exact ⟨x,y,z,fun i => i.elim0⟩

lemma pivot (ht : Exact M 3) (hj : StrictMono j) (x : a < b) (y : b < c) :
    0 ≤ tri M j a b c ∧ (j 0 ≤ a → j 1 ≤ b → j 2 ≤ c → 0 < tri M j a b c) := by
  have h := ht ![a,b,c] (fun i => j i.castSucc)
    (Fin.strictMono_iff_lt_succ.mpr (by simp only [Fin.forall_fin_succ];exact ⟨x,y,fun i => i.elim0⟩))
    (fun _ _ hij => hj (Fin.castSucc_lt_castSucc_iff.mpr hij))
  refine ⟨h.1,fun u v w => h.2.mpr ?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨u,v,w,fun i => i.elim0⟩

lemma vanish (hu : ∀ i k, i < k → M i k = 0) (hj : StrictMono j)
    (x : a < b) (y : b < c) (z : c < d)
    (h : ¬(j 0 ≤ a ∧ j 1 ≤ b ∧ j 2 ≤ c ∧ j 3 ≤ d)) : quad M j a b c d = 0 := by
  have w : ¬∀ i, j i ≤ (![a,b,c,d] : Fin 4 → ℕ) i :=
    fun e => h ⟨e 0,e 1,e 2,e 3⟩
  push Not at w
  obtain ⟨p,hp⟩ := w
  apply Deb.gap_zero _ p
  intro i k hi hk
  exact hu _ _ (((increasing x y z).monotone hi).trans_lt (hp.trans_le (hj.monotone hk)))

lemma start (h : Adjacent M) (hj : StrictMono j)
    (u : j 0 ≤ a) (v : j 1 ≤ a+1) (w : j 2 ≤ a+2) (r : j 3 ≤ a+3) :
    0 < quad M j a (a+1) (a+2) (a+3) := by
  have e : ![a,a+1,a+2,a+3] = (fun i : Fin 4 => a+i.val) := by
    funext i
    revert i
    simp only [Fin.forall_fin_succ]
    exact ⟨rfl,rfl,rfl,rfl,fun i => i.elim0⟩
  rw [quad,e]
  apply h _ _ hj
  simp only [Fin.forall_fin_succ]
  exact ⟨u,v,w,r,fun i => i.elim0⟩
end DebSokal.Join
