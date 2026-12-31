module
public import AsymmetricCovering.History
import Mathlib.Tactic.Positivity

/-! Joint matching and information bound for arbitrary table laws. -/
@[expose] public section
namespace AsymmetricCovering.Offers
open Finset
noncomputable section

theorem congr_valid {E : Type} (P : Finset E) (j : ℕ) (f g : List E → ℝ)
    (h : ∀ es, (∀ e ∈ es, e ∈ P) → f es = g es) :
    Board.mean P j f = Board.mean P j g := by
  induction j generalizing f g with
  | zero => exact h [] (by simp)
  | succ j ih =>
    rw [Board.mean,Board.mean]
    apply ih
    intro es hs
    congr 1
    refine sum_congr rfl fun e he => h _ ?_
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hm
    · exact he
    · exact hs f hm

def unmatched {E V B A : Type} [DecidableEq V] (o : Offers E V B A) (S : Finset V)
    (t : B → A) (es : List E) : ℝ := by
  classical
  exact ↑(S.filter (fun v => o.run t es v = none)).card

theorem expected_unmatched {E V B A : Type} [DecidableEq E] [DecidableEq V]
    (o : Offers E V B A) (P : Finset E) (S : Finset V) (t : B → A) (j : ℕ) :
    Board.mean P j (o.unmatched S t) = (o.board P S t).population j := by
  classical
  apply congr_valid
  intro es hv
  unfold unmatched
  congr 2
  ext v
  rw [(o.history P S t es hv).1]
  exact mem_filter

/-- The offer count and query constant are chosen before any block type,
table alphabet or initial law. All vertices share one sampled history. -/
theorem local_matching (k a : ℕ) (hk : 0 < k) (H c C ξ : ℝ)
    (hh : 0 < H) (hc : 0 < c) (hc' : c ≤ 1) (hξ : 0 < ξ) :
    ∃ s : ℕ, 0 < s ∧ ∃ threshold Q : ℝ, 0 < Q ∧
    ∀ (E V B A Ω : Type) [DecidableEq E] [DecidableEq V] [DecidableEq B] [Fintype Ω]
      (P : Finset E) (n d : ℕ) (p : Ω → ℝ) (o : Ω → Offers E V B A)
      (S : Ω → Finset V) (t : Ω → B → A),
      (∀ z, 0 ≤ p z) → (∑ z, p z) = 1 →
      0 < n → 2*(k:ℝ) ≤ n → 0 < d → threshold ≤ d → P.card = n*d →
      (∀ z, ((o z).board P (S z) (t z)).Scale k d n H) →
      (∑ z, p z * ((o z).board P (S z) (t z)).energy (c*d)) ≤ C*n*d →
      (∀ z, ∀ e ∈ P, ((o z).reads e).card ≤ a) →
      (∀ z, ∀ e ∈ P, ((o z).vertices e).card ≤ k+1) →
      (∀ z w, (P.filter fun e => w ∈ (o z).vertices e).card ≤ d) →
      (∑ z, p z * Board.mean P (s*n) ((o z).unmatched (S z) (t z))) ≤ ξ*n ∧
      (∀ z v, Board.mean P (s*n) (fun es => (((o z).queries es {v}).card : ℝ)) ≤ Q) ∧
      (∀ z v es u u', (∀ b ∈ (o z).queries es {v}, u b = u' b) →
          (o z).run u es v = (o z).run u' es v) := by
  obtain ⟨s,hs,D,hD⟩ := Board.small_population k hk H c C ξ hh hc hc' hξ
  let Q := (a:ℝ) * Real.exp ((s:ℝ)*((↑(k+1 : ℕ):ℝ)+1))
  refine ⟨s,hs,D,Q+1,by unfold Q; positivity,?_⟩
  intro E V B A Ω _ _ _ _ P n d p o S t hp hsum hn hkn hd hth hsize hg hz ha hv hw
  refine ⟨?_,?_,?_⟩
  · simp_rw [expected_unmatched]
    exact hD E V Ω p (fun z => (o z).board P (S z) (t z)) n d hp hsum
      (by exact_mod_cast hn) hkn (by exact_mod_cast hd) hth hg hz
  · intro z v
    rw [mean_eq_mass]
    have hP : 0 < P.card := hsize.symm ▸ Nat.mul_pos hn hd
    exact ((o z).mean_queries P a (k+1) d n s v hn hP hsize (ha z) (hv z) (hw z)).trans
      (le_add_of_nonneg_right zero_le_one)
  · intro z v es u u' hag
    exact (o z).simultaneous es {v} u u' hag v (mem_singleton_self _)
end
end AsymmetricCovering.Offers
