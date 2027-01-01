module
public import ExtentGap.Common
noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap
variable {ι : Type} {j : ℕ}

theorem ev_xor (a b : Bool) : letter (a ^^ b) = letter a + letter b := by
  cases a <;> cases b <;> decide
theorem ev_and (a b : Bool) : letter (a && b) = letter a * letter b := by
  cases a <;> cases b <;> decide

theorem coord_one (X : ι → Bits j) : (1 : ι → F) ∈ coords X :=
  Submodule.subset_span (.inl rfl)
theorem coord_col (X : ι → Bits j) (c : Fin j) : (fun i => letter (X i c)) ∈ coords X :=
  Submodule.subset_span (.inr ⟨c,rfl⟩)

theorem coords_cut_le (Y : ι → Bits (j+1)) : coords (cut Y) ≤ coords Y := by
  apply Submodule.span_le.mpr
  rintro _ (rfl|⟨i,rfl⟩)
  · exact coord_one _
  · exact coord_col Y i.succ

theorem square_cut_le (Y : ι → Bits (j+1)) : squares (cut Y) ≤ squares Y :=
  mul_le_mul' (coords_cut_le Y) (coords_cut_le Y)
theorem cross_mem (Y : ι → Bits (j+1)) {x} (hx : x ∈ coords (cut Y)) :
    (fun i => letter (Y i 0)) * x ∈ squares Y :=
  Submodule.mul_mem_mul (coord_col Y 0) (coords_cut_le Y hx)

theorem coords_dim (X : ι → Bits j) : dim (coords X) ≤ j+1 := by
  let f := fun c : Fin j => fun i => letter (X i c)
  have e : coords X = Submodule.span F (↑(insert 1 (univ.image f)) : Set (ι → F)) := by
    simp [coords,f]
  rw [e]
  exact (finrank_span_finset_le_card (R := F) _).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (by simp)) _))

theorem from_coords (X : ι → Bits j) {w} (h : w ∈ coords X) :
    ∃ l, AffineBit l ∧ w = fun i => letter (l (X i)) := by
  induction h using Submodule.span_induction with
  | mem x h =>
    rcases h with rfl|⟨c,rfl⟩
    · exact ⟨fun _ => true,fun _ _ _ => rfl,rfl⟩
    · exact ⟨fun x => x c,fun _ _ _ => rfl,rfl⟩
  | zero => exact ⟨fun _ => false,fun _ _ _ => rfl,rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨l,hl,rfl⟩ := hx
    obtain ⟨p,hp,rfl⟩ := hy
    exact ⟨_,hl.xor hp,funext fun _ => (ev_xor _ _).symm⟩
  | smul a x _ hx =>
    rcases two_values a with rfl|rfl
    · rw [zero_smul]; exact ⟨fun _ => false,fun _ _ _ => rfl,rfl⟩
    · rwa [one_smul]

theorem from_squares (X : ι → Bits j) {w} (h : w ∈ squares X) :
    ∃ q, Quadratic q ∧ w = fun i => letter (q (X i)) := by
  refine Submodule.mul_induction_on h ?_ ?_
  · intro x hx y hy
    obtain ⟨l,hl,rfl⟩ := from_coords X hx
    obtain ⟨p,hp,rfl⟩ := from_coords X hy
    exact ⟨_,hl.product hp,funext fun _ => (ev_and _ _).symm⟩
  · intro x y hx hy
    obtain ⟨l,hl,rfl⟩ := hx
    obtain ⟨p,hp,rfl⟩ := hy
    exact ⟨_,quadratic_xor hl hp,funext fun _ => (ev_xor _ _).symm⟩

variable [Fintype ι]
omit [Fintype ι] in
theorem phase_parity (b : ι → Bool) (S : Finset ι) :
    ∃ c, (∏ i ∈ S, phase (b i)) = phase c ∧ ∑ i ∈ S, letter (b i) = letter c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨false,by simp [phase,sign],by simp [letter]⟩
  | @insert i s hi ih =>
    obtain ⟨c,hc,he⟩ := ih
    exact ⟨b i ^^ c,by rw [prod_insert hi,hc,phase_xor],by rw [sum_insert hi,he,ev_xor]⟩

theorem column_orth {Y : ι → Bits (j+1)} (hy : balanced Y) :
    ∀ w ∈ squares (cut Y), ∑ i, letter (Y i 0) * w i = 0 := by
  intro w hw
  obtain ⟨q,hq,rfl⟩ := from_squares _ hw
  obtain ⟨c,hc,he⟩ := phase_parity (fun i => q (cut Y i) && Y i 0) univ
  rw [column_test hy hq] at hc
  cases c with
  | false => simpa only [ev_and,mul_comm,show letter false = 0 from rfl] using he
  | true => norm_num [phase,sign] at hc
end ExtentGap
