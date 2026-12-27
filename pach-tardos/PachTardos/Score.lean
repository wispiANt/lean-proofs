module

public import PachTardos.Two
public import PachTardos.Turn

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

def factor (p : Prob n) (I : Finset (Fin n)) := ∏ j ∈ I, p j
def score (p : Prob n) (I : Finset (Fin n)) (A : Family n) :=
  factor p I * weight (odds p) A

lemma factor_pos (hp : capped p) (I : Finset (Fin n)) : 0 < factor p I :=
  prod_pos fun j _ => (hp.2 j).1

lemma factor_step (hp : capped p) (hb : b ∉ I) :
    factor p (insert b I) * (1+odds p b) = factor p I := by
  have hh := (hp.2 b).1
  rw [factor,prod_insert hb,factor,odds]
  field_simp
  ring

lemma free_score (hp : capped p) (hb : b ∉ I) (ha : A ⊆ I.powerset) :
    score p (insert b I) (assemble b A A) = score p I A := by
  have hn : ∀ E ∈ A, b ∉ E := fun E he h => hb (mem_powerset.mp (ha he) h)
  rw [score,assemble_weight _ hn hn,score,← factor_step hp hb,mul_assoc,add_mul,one_mul]

lemma cylinder_step (hb : b ∉ I) (hs : J ⊆ I) :
    Height.cylinder (insert b I) J r =
      assemble b (Height.cylinder I J r) (Height.cylinder I J r) := by
  have hh (E : Finset (Fin n)) : J ∩ insert b E = J ∩ E := by
    ext j
    by_cases hj : j = b
    · subst j; simp [show b ∉ J from fun h => hb (hs h)]
    simp [hj]
  ext E
  simp only [Height.cylinder,mem_filter,mem_powerset,assemble,mem_union,mem_image]
  constructor
  · rintro ⟨he,hc⟩
    by_cases h : b ∈ E
    · right
      refine ⟨E.erase b,⟨?_,?_⟩,insert_erase h⟩
      · exact fun j hj => (mem_insert.mp (he (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
      · rwa [← hh,insert_erase h]
    left
    exact ⟨fun j hj => (mem_insert.mp (he hj)).resolve_left (fun e => h (e ▸ hj)),hc⟩
  rintro (⟨he,hc⟩ | ⟨F,⟨hf,hc⟩,rfl⟩)
  · exact ⟨he.trans (subset_insert _ _),hc⟩
  exact ⟨insert_subset_insert b hf,by rwa [hh]⟩

lemma cylinder_score (hp : capped p) (hs : J ⊆ I) (r : ℕ) :
    score p I (Height.cylinder I J r) = factor p J * F (odds p) J (r+1) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases h : I ⊆ J
    · rw [Subset.antisymm h hs,Height.cylinder_self,score,Height.cap_weight]
    obtain ⟨j,hj,hj'⟩ := not_subset.mp h
    have hs' : J ⊆ I.erase j := fun x hx => mem_erase.mpr ⟨fun e => hj' (e ▸ hx),hs hx⟩
    have hh := cylinder_step (r := r) (notMem_erase j I) hs'
    have he := free_score hp (notMem_erase j I)
      (show Height.cylinder (I.erase j) J r ⊆ (I.erase j).powerset from filter_subset _ _)
    rw [insert_erase hj] at hh he
    rw [hh,he,ih _ (erase_ssubset hj) hs']

lemma omits_cut (I : Finset (Fin n)) (r : ℕ) :
    omits (cut I r) = Height.cylinder univ I r := by
  ext E
  have he : I \ Eᶜ = I ∩ E := by ext; simp
  simp [mem_omits,cut,Height.cylinder,he]

lemma cut_mass (hp : capped p) (I : Finset (Fin n)) (r : ℕ) :
    mass p (cut I r) = factor p I * F (odds p) I (r+1) := by
  rw [mass_eq hp,omits_cut]
  exact cylinder_score hp (subset_univ _) r

lemma first_step (i : Fin n) : first n (i.val+1) = insert i (first n i.val) := by
  ext j
  simp [Fin.ext_iff]
  omega

lemma first_sub (hm : m ≤ k) : first n m ⊆ first n k :=
  fun _ h => first_mem.mpr ((first_mem.mp h).trans_le hm)

lemma cut_change (hp : capped p) (ha : a ∉ I) (hb : b ∉ insert a I) (k : ℕ) :
    mass p (cut (insert b (insert a I)) (k+1)) - mass p (cut I k) =
      factor p (insert b (insert a I)) *
        (total (odds p) I (k+1) - odds p a * odds p b * total (odds p) I k) := by
  rw [cut_mass hp,cut_mass hp,← factor_step hp ha,← factor_step hp hb,
    F_insert hb,F_insert ha,F_insert ha,F_succ (k+1),F_succ k]
  ring
end PT
