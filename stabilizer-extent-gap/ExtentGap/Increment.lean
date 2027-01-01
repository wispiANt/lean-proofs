module
public import ExtentGap.Expansion
public import ExtentGap.IncShort
public import ExtentGap.IncCoord

noncomputable section
public section
open Classical Finset Module
namespace ExtentGap
variable {ι : Type} [Fintype ι] {m p d j : ℕ}

namespace Inc

/-- For each fixed constraint map, a large space of possible next columns
would force a low-rank row set. -/
theorem saving (X : ι → Bits j) (ht : Fintype.card ι = 2*m)
    (hp' : 10^9*p ≤ m) (hd : 10^9*(j+1)*d ≤ m)
    (hhi : 10^10*qr X ≤ 10^10*m + m)
    (hc : ¬ Crowded p d X) (hr : ¬ SparseRows m X) (f : Tests j d) :
    dim (admissible (squares X) (f.ker.map (forms X))) ≤ m - m/10^6 := by
  let L := f.ker.map (forms X)
  let A := admissible (squares X) L
  change dim A ≤ _
  by_contra! hn
  obtain ⟨B,hb,hb',hl,hs⟩ := shorten A L (no_pairs X f hc)
  have hprod : dim (B*L) ≤ qr X := Submodule.finrank_mono (product_le hb)
  have hg : 100000 * dim (B*L) ≤ 100001 * dim B := by omega
  obtain ⟨R,hR,hq⟩ := code_expansion B L (orth_product hb) hl hs hg
  have hdrop := drop_le (forms X) f R
  rw [forms_range,Fintype.card_fin] at hdrop
  change dim ((squares X).map (project R)) ≤ dim ((L*L).map (project R)) + (j+1)*d at hdrop
  rw [mul_assoc] at hd
  have := dim_le_card B
  exact hr ⟨R, by omega, by omega⟩

theorem fixed_count (X : ι → Bits j) (A : BCode ι) :
    (univ.filter (fun Y : ι → Bits (j+1) =>
      cut Y = X ∧ (fun i => letter (Y i 0)) ∈ A)).card ≤ 2^dim A := by
  let T := univ.filter (fun Y : ι → Bits (j+1) =>
      cut Y = X ∧ (fun i => letter (Y i 0)) ∈ A)
  let g := fun Y : T => (⟨fun i => letter (Y.val i 0), (mem_filter.mp Y.property).2.2⟩ : A)
  have hg : Function.Injective g := by
    intro Y Z he
    have hc := (mem_filter.mp Y.property).2.1.trans (mem_filter.mp Z.property).2.1.symm
    apply Subtype.ext
    funext i c
    cases c using Fin.cases with
    | succ c => exact congrFun (congrFun hc i) c
    | zero =>
      have hi : letter (Y.val i 0) = letter (Z.val i 0) :=
        congrFun (congrArg Subtype.val he) i
      exact (show Function.Injective letter by decide) hi
  simpa only [Fintype.card_coe,code_card] using Fintype.card_le_of_injective g hg

end Inc
open Inc

/-- Small rank increments admit exponentially fewer balanced next columns. -/
theorem small_increment (X : ι → Bits j) (ht : Fintype.card ι = 2*m)
    (hm : 10^10 ≤ m) (_hp : 1 ≤ p) (hp' : 10^9*p ≤ m) (hd : 10^9*(j+1)*d ≤ m)
    (_hlo : 10^10*m ≤ 10^10*qr X + m) (hhi : 10^10*qr X ≤ 10^10*m + m)
    (hc : ¬ Crowded p d X) (hr : ¬ SparseRows m X) :
    (univ.filter (fun Y : ι → Bits (j+1) =>
      balanced Y ∧ cut Y = X ∧ qr Y ≤ qr X + d)).card ≤ 2^(m - m/10^7) := by
  let : Fintype (Tests j d) := Fintype.ofInjective
    (fun f : Tests j d => fun i => f (Pi.basisFun F (Fin (j+1)) i))
    (fun _ _ h => (Pi.basisFun F (Fin (j+1))).ext (congrFun h))
  let U := fun f : Tests j d => univ.filter (fun Y : ι → Bits (j+1) =>
    cut Y = X ∧ (fun i => letter (Y i 0)) ∈ admissible (squares X) (f.ker.map (forms X)))
  have hsub : (univ.filter (fun Y : ι → Bits (j+1) =>
      balanced Y ∧ cut Y = X ∧ qr Y ≤ qr X + d)) ⊆ univ.biUnion U := by
    intro Y hY
    obtain ⟨hy,he,hq⟩ := (mem_filter.mp hY).2
    obtain ⟨f,hf⟩ := has_tests Y hy (d := d) (by rwa [he])
    rw [he] at hf
    exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨mem_univ _,he,hf⟩⟩
  have hU (f : Tests j d) : (U f).card ≤ 2^(m - m/10^6) :=
    (fixed_count X _).trans (Nat.pow_le_pow_right (by decide) (saving X ht hp' hd hhi hc hr f))
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun f _ => hU f)).trans
  rw [sum_const,smul_eq_mul,card_univ]
  apply (Nat.mul_le_mul_right _ (count_maps (κ := Fin (j+1)) (d := d))).trans
  rw [← pow_add,Fintype.card_fin]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_assoc] at hd
  omega

end ExtentGap
