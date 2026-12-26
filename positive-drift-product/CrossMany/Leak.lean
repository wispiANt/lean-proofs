module
public import CrossMany.Reveal
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal EMC Real
open ThreeWise (degree count bin)
namespace CrossMany
open Prefix
variable {r n t k j : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε s : ℝ}
    {a : Fin r → ℕ}
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)
local notation "w" => oddsVec p
local notation "ℓ" => H r ε ^ 3
local notation "N" => H r ε ^ 18

def rejects (p : Fin r → ℝ) (θ ε : ℝ) (a : Fin r → ℕ) (G : Fin r → Family (n+1))
    (i : Fin r) (j k : ℕ) : Family (n+1) :=
  univ.filter fun X => heights p θ ε a G k i (X ∩ suffix (n+1) k) < (j:ℤ)-a i

open scoped Classical in
def leaks (p : Fin r → ℝ) (θ ε : ℝ) (a : Fin r → ℕ) (G : Fin r → Family (n+1))
    (i : Fin r) (k : ℕ) : Family (n+1) :=
  (G i).filter fun X => ActiveRow (H r ε) (n+1) (a i) ∧ X.card ≤ a i+H r ε^3 ∧
    X ∈ rejects p θ ε a G i X.card k

namespace Deep
variable (h : Deep r ε p θ t n G a s)
include h
local notation "D" => heights p θ ε a G
local notation "R₀" => rejects p θ ε a G
local notation "E₀" => leaks p θ ε a G

theorem seen_rate (hk : k ≤ N) (i : Fin r) :
    ((a i+ℓ:ℕ):ℝ) ≤ (M-k)*(line p θ ε i-1/(2*K)) := by
  have k0 := h.pos
  have u := ((h.obs.crude h.rows h.valid h.root h.eps h.drift_le h.caps h.dim5).2 i).2
  rw [Nat.cast_pow] at u
  have v : line p θ ε i ≤ 1 :=
    (single_le_sum (fun j _ => (h.line_pos j).le) (mem_univ i)).trans
      (h.slack.trans (sub_le_self _ (one_div_pos.mpr k0).le))
  have g : 3*K^3+K^18 ≤ M*(1/(2*K)) := by
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    linarith [h.huge (by decide : 19 ≤ 99),h.pow (by decide : 4 ≤ 19),pow_pos k0 19]
  have y := mul_le_mul_of_nonneg_left (h.obs.last_le h.rows h.valid h.root i)
    (by positivity : 0 ≤ M)
  have z := mul_le_mul_of_nonneg_left (show line p θ ε i-1/(2*K) ≤ 1 by
    linarith [show 0 < 1/(2*K) by positivity]) (Nat.cast_nonneg k)
  rw [Nat.cast_add (a i),Nat.cast_pow]
  have f : line p θ ε i = rates p θ i+2*(1/(2*K)) := by unfold line; ring
  rw [f] at z ⊢
  linarith only [g,z,y,u,show (k:ℝ) ≤ K^18 by exact_mod_cast hk]

theorem leak_info (i : Fin r) (hi : ActiveRow (H r ε) (n+1) (a i)) (hj : j ≤ a i+ℓ)
    (B : ℝ) :
    2*(1/(8*K))^2*(∑ k ∈ range N, (count (E₀ i k) j:ℝ)) ≤
      exp (-B)*bin (n+1) j+(B-1)*count (G i) j := by
  classical
  let b := line p θ ε i-1/(2*K)
  let δ := 1/(8*K)
  have k0 := h.pos
  have ex (k) (hk : k < N) := edge_exists (h.prefix_lt hk.le)
  choose! v hv using ex
  have test : Test v (R₀ i j) j N b δ := by
    refine ⟨hv,?_,?_,?_,?_,by unfold δ; positivity,?_⟩
    · intro k hk X Y eq
      simp [rejects,eq]
    · intro k hk
      exact le_trans (by exact_mod_cast hj) (h.seen_rate hk.le i)
    · linarith [h.line_gap i,show 0 ≤ (a i:ℝ)/M by positivity]
    · have g := (single_le_sum (fun j _ => (h.line_pos j).le) (mem_univ i)).trans h.slack
      unfold b
      linarith [one_div_pos.mpr k0,show 0 < 1/(2*K) by positivity]
    unfold δ
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [h.big])
  let F := layer j univ ∩ G i
  have ev (k) (X) : X ∈ F ∩ R₀ i j k ↔ X ∈ layer j univ ∩ E₀ i k := by
    simp only [F,leaks,mem_inter,mem_filter]
    by_cases u : X ∈ layer j (univ : PointSet (n+1))
    · simp [u,(mem_powersetCard.mp u).2,hi,hj]
    simp [u]
  have eq (k) : count (E₀ i k) j = (F ∩ R₀ i j k).card :=
    congrArg card (Finset.ext (ev k)).symm
  simp_rw [eq]
  apply test.information F inter_subset_left _ B
  intro k hk
  rw [show b+4*δ = line p θ ε i by unfold b δ; ring]
  apply last_degree (hv k hk)
  · intro q le X hx qx
    obtain ⟨u,z⟩ := mem_inter.mp hx
    obtain ⟨l,f⟩ := mem_inter.mp u
    refine mem_inter.mpr ⟨mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      (shift_card qx).trans (mem_powersetCard.mp l).2⟩,shift_in (h.obs.right i) le f qx⟩,?_⟩
    simpa only [rejects,mem_filter,mem_univ,true_and,shift_pattern (hv k hk) le] using z
  intro X hx slim
  obtain ⟨u,z⟩ := mem_inter.mp hx
  obtain ⟨l,f⟩ := mem_inter.mp u
  have e := (mem_powersetCard.mp l).2
  simp only [rejects,mem_filter,heights,hi,ite_true,mem_univ,true_and] at z
  rw [← e] at z
  exact z.not_ge (accepted f (e.le.trans hj) slim rfl)
end Deep
end CrossMany
