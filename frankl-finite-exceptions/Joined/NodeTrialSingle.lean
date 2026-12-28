module

public import Joined.NodeTrialTest

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def NodeTrialSound {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F : Row n) (D : Family n) (K g L M b : ℕ) (A : Row m) (B : Row N)
    (f : ℤ → Row m → Row N → Bool) : Prop :=
  ∀ i ∈ Icc (-(b:ℤ)*M) ((b:ℤ)*L), ∀ X : Row m, ∀ Y : Row N,
    (X.card:ℤ) = A.card+i → (Y.card:ℤ) = B.card-i → f i X Y = true →
    clippedPartition D I b (K+g) (K-M) (K+L) ((X.map σ ∪ Y.map τ) ∪ F)

theorem node_trial_single {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F : Row n) (D : Family n) (K g L M : ℕ) (A : Row m) (B : Row N)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ F) I)
    (hf : Disjoint (univ.map τ) F) (ha : A.card = K) (hb : B.card+F.card = g) :
    NodeTrialSound σ τ I F D K g L M 1 A B (nodeTrial σ τ F M D) := by
  intro i hi X Y hx hy h
  let U := (X.map σ ∪ Y.map τ) ∪ F
  refine ⟨fun _ => U,?_,?_,?_⟩
  · ext x;simp [U]
  · exact fun i j h => (h (Subsingleton.elim _ _)).elim
  intro j
  obtain ⟨h₁,h₂⟩ := node_row_counts σ τ I F hin hout hf X Y
  simp only [Nat.cast_one,neg_mul,one_mul,mem_Icc] at hi
  simp only [nodeTrial,decide_eq_true_eq] at h
  unfold clippedRowPass U
  rw [h₁,h₂]
  exact ⟨by omega,by omega,by omega,h.imp_left (fun h => by omega)⟩

end Window.Pairs
