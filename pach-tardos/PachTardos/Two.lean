module

public import PachTardos.Fair
public import PachTardos.Odds
public import PachTardos.BestBlocks
public import PachTardos.Unshift

@[expose] public section

namespace PT
open Finset
variable {n t m : ℕ} {A B : Family n} {p : Prob n} {b : Sizes n} {I : Finset (Fin n)}

def Model (p : Prob n) (t : ℕ) (A B : Family n) : Prop :=
  ∃ m I, t ≤ m ∧ m ≤ n ∧ best p I m ∧
    either A B (cut I (lo t m)) (cut I (hi t m))

lemma cut_of_cylinder {a : ℕ} (h : omits A = Height.cylinder univ I a) :
    A = cut I a := by
  ext X
  have hh : X ∈ A ↔ Xᶜ ∈ omits A := by simp [mem_omits]
  have hs : I ∩ Xᶜ = I \ X := by ext; simp
  rw [hh,h]
  simp [Height.cylinder,cut,hs]

lemma shifted_model (hb : valid b) (ht : 2 ≤ t) (hn : t ≤ n)
    (h : Winner (prob b) t A B) (ha : LST.Shifted A) (hd : LST.Shifted B) :
    Model (prob b) t A B := by
  have hp := prob_capped hb
  have hc : (univ : Finset (Fin n)).card = n := by simp
  have hh : Height.OrderedPair (odds (prob b)) univ t (omits A) (omits B) := by
    refine ⟨fun i _ => odds_unit hp i,fun i _ => ⟨_,odds_integral hb i⟩,
      fun _ _ _ _ hij => odds_mono hp (hp.1 hij),omits_ground _,omits_ground _,?_,?_,
      h.weight_pos hp hn,h.symm.weight_pos hp hn,omits_shift ha,omits_shift hd⟩
    · rw [hc]; exact (cross_omits hn).mp h.feasible
    · rw [hc]; exact h.best hp hn
  obtain ⟨J,hj,hjt,ho,hc'⟩ := hh.listed ht (by rwa [hc])
  have hle := (card_le_card hj).trans hc.le
  have hb' : best (prob b) J J.card := by
    have hh' := first_best hp.1 hle
    rwa [← before_first ho] at hh'
  refine ⟨J.card,J,hjt,hle,hb',?_⟩
  rcases hc' with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨cut_of_cylinder h1,cut_of_cylinder h2⟩
  · exact Or.inr ⟨cut_of_cylinder h2,cut_of_cylinder h1⟩

lemma Winner.shift {i j : Fin n} (hp : capped p) (hn : t ≤ n) (h : Winner p t A B) (hij : i < j) :
    Winner p t (LST.shift i j A) (LST.shift i j B) ∧
    (p j = p i ∨ LST.shift i j A = A ∧ LST.shift i j B = B) := by
  have hc : cross t (LST.shift i j A) (LST.shift i j B) := LST.Cross.shifted h.feasible i j
  have h1 := h.positive hp hn
  have h2 := h.symm.positive hp hn
  obtain ⟨ha,hA⟩ := shift_ineq hp hij A
  obtain ⟨hb,hB⟩ := shift_ineq hp hij B
  have he := h.maximal _ _ hc
  have ha' : mass p A = mass p (LST.shift i j A) := by
    exact le_antisymm ha (le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hb (h1.le.trans ha)).trans he) h2)
  have hb' : mass p B = mass p (LST.shift i j B) := by
    exact le_antisymm hb (le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right ha (h2.le.trans hb)).trans he) h1)
  refine ⟨⟨hc,fun X Y hxy => by rw [← ha',← hb'];exact h.maximal X Y hxy⟩,?_⟩
  exact or_iff_not_imp_left.mpr fun hh => ⟨(hA ha').resolve_left hh,(hB hb').resolve_left hh⟩

lemma reverse_model {i j : Fin n} (ht : 2 ≤ t) (hij : i < j)
    (ha : LST.Increasing A) (hb : LST.Increasing B) (hc : cross t A B)
    (he : p j = p i) (hm : Model p t (LST.shift i j A) (LST.shift i j B)) :
    Model p t A B := by
  obtain ⟨k,I,hk,hkn,hI,hab⟩ := hm
  have aux (a c) (h1 : a = lo t k ∧ c = hi t k ∨ c = lo t k ∧ a = hi t k)
      (ea : LST.shift i j A = cut I a) (eb : LST.shift i j B = cut I c) :
      Model p t A B := by
    have h2 : k = t+a+c ∧ 2*a ≤ k ∧ 2*c ≤ k := by
      unfold lo hi at h1
      unfold lo at h1
      omega
    obtain ⟨J,hj,hA,hB⟩ := Unshift.reverse ht hij ha hb hc hI.1 h2.1 h2.2.1 h2.2.2 ea eb
    have hh : best p J k := by
      rcases hj with rfl | ⟨hi,hj,rfl⟩
      · exact hI
      · rw [← LST.swap_down hj hi]
        exact best_swap hI he
    refine ⟨k,J,hk,hkn,hh,?_⟩
    rcases h1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨hA,hB⟩
    · exact Or.inr ⟨hA,hB⟩
  rcases hab with ⟨ea,eb⟩ | ⟨ea,eb⟩
  · exact aux _ _ (.inl ⟨rfl,rfl⟩) ea eb
  · exact aux _ _ (.inr ⟨rfl,rfl⟩) ea eb

theorem winner_model (hb : valid b) (ht : 2 ≤ t) (hn : t ≤ n)
    (h : Winner (prob b) t A B) : Model (prob b) t A B := by
  have hp := prob_capped hb
  refine LST.shift_induction (t := t)
    (fun X Y => Winner (prob b) t X Y → Model (prob b) t X Y)
    (fun _ _ _ _ _ hs hs' h => shifted_model hb ht hn h hs hs') ?_
    (h.increasing hp hn) (h.symm.increasing hp hn) h.feasible h
  intro X Y hx hy hxy i j hij ih hh
  obtain ⟨h',hcases⟩ := hh.shift hp hn hij
  have hm := ih h'
  rcases hcases with he | ⟨h1,h2⟩
  · exact reverse_model ht hij hx hy hxy he hm
  · rwa [h1,h2] at hm

lemma winner_exists (p : Prob n) (hn : t ≤ n) : ∃ A B, Winner p t A B := by
  classical
  let S := (univ : Finset (Family n × Family n)).filter fun x => cross t x.1 x.2
  have h : cross t ({univ} : Family n) {univ} := by
    intro X hx Y hy
    simpa [mem_singleton.mp hx,mem_singleton.mp hy] using hn
  have hne : S.Nonempty := ⟨({univ},{univ}),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨⟨X,Y⟩,hm,hh⟩ := exists_max_image S (fun x => mass p x.1 * mass p x.2) hne
  exact ⟨X,Y,(mem_filter.mp hm).2,fun A B hab => hh (A,B) (mem_filter.mpr ⟨mem_univ _,hab⟩)⟩

lemma model_value (hp : Antitone p) (ht : t ≤ m) (hm : m ≤ n) (hb : best p I m)
    (he : either A B (cut I (lo t m)) (cut I (hi t m))) :
    cross t A B ∧ mass p A * mass p B = P p t m := by
  have hh : I.card = t + lo t m + hi t m := by
    rw [hb.1]
    unfold hi lo
    omega
  have hm' (a) : mass p (cut I a) = H p m a := best_mass hb (first_best hp hm) a
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨cut_cross hh,by rw [hm',hm'];rfl⟩
  · exact ⟨LST.Cross.symm (cut_cross hh),by rw [mul_comm,hm',hm'];rfl⟩

lemma pair_attain (hp : Antitone p) (ht : t ≤ m) (hm : m ≤ n) :
    ∃ A B, cross t A B ∧ mass p A * mass p B = P p t m :=
  ⟨_,_,model_value hp ht hm (first_best hp hm) (.inl ⟨rfl,rfl⟩)⟩

lemma Winner.winning (h : Winner p t A B) (hp : Antitone p)
    (ht : t ≤ m) (hm : m ≤ n) (he : mass p A * mass p B = P p t m) :
    winsPair p t m := by
  refine ⟨ht,hm,?_⟩
  intro k hk hkn
  obtain ⟨X,Y,hc,hval⟩ := pair_attain hp hk hkn
  rw [← hval,← he]
  exact h.maximal _ _ hc

/-- TwoFamilies. Both orientations and all label and length ties. -/
theorem twoFamilies_proof : TwoFamilies := by
  intro n b t hb ht hn
  have hp := (prob_capped hb).1
  obtain ⟨A,B,h⟩ := winner_exists (prob b) hn
  obtain ⟨m,I,hmt,hmn,hI,hab⟩ := winner_model hb ht hn h
  have he := (model_value hp hmt hmn hI hab).2
  have hw := h.winning hp hmt hmn he
  refine ⟨⟨m,hw⟩,?_⟩
  intro k hk
  have heq : P (prob b) t m = P (prob b) t k :=
    le_antisymm (hk.2.2 m hmt hmn) (hw.2.2 k hk.1 hk.2.1)
  have hbest (X Y : Family n) (hc : cross t X Y) :
      mass (prob b) X * mass (prob b) Y ≤ P (prob b) t k :=
    (h.maximal _ _ hc).trans (he.trans heq).le
  constructor
  · refine ⟨⟨A,B,h.feasible,he.trans heq⟩,?_⟩
    rintro v ⟨X,Y,hc,rfl⟩
    exact hbest X Y hc
  intro X Y
  constructor
  · rintro ⟨hc,hh⟩
    have hx : Winner (prob b) t X Y :=
      ⟨hc,fun U V huv => (hbest U V huv).trans hh.ge⟩
    obtain ⟨j,J,hj,hjn,hJ,hxy⟩ := winner_model hb ht hn hx
    exact ⟨j,J,hx.winning hp hj hjn (model_value hp hj hjn hJ hxy).2,hJ,hxy⟩
  · rintro ⟨j,J,hj,hJ,hxy⟩
    obtain ⟨hc,hh⟩ := model_value hp hj.1 hj.2.1 hJ hxy
    exact ⟨hc,hh.trans (le_antisymm (hk.2.2 _ hj.1 hj.2.1) (hj.2.2 _ hk.1 hk.2.1))⟩
end PT
