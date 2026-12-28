module

public import Joined.ComplementLengths
public import Joined.InitialSegmentRepair

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Dummies are fresh natural labels beyond the original ground set. -/
def outsideDummies (n d : ℕ) : Finset ℕ := Ico n (n+d)

theorem outside_dummies_card (n d : ℕ) : (outsideDummies n d).card = d := by
  unfold outsideDummies
  rw [Nat.card_Ico, Nat.add_sub_cancel_left]

theorem outside_dummies_order (n d : ℕ) (U : Finset ℕ)
    (hU : ∀ x ∈ U, x < n) : ∀ x ∈ U, ∀ y ∈ outsideDummies n d, x < y :=
  fun x hx y hy => (hU x hx).trans_le (mem_Ico.mp hy).1

theorem outside_dummies_cover_length (n d : ℕ) (U : Finset ℕ)
    (hU : ∀ x ∈ U, x < n) : (U ∪ outsideDummies n d).card = U.card+d := by
  rw [card_union_of_disjoint, outside_dummies_card]
  exact disjoint_left.mpr fun x hx hy => (not_le_of_gt (hU x hx)) (mem_Ico.mp hy).1

/-- The deterministic numerical bounds in §22.3(1): how many real
labels can be trimmed and how many dummies have to be inserted. -/
theorem short_complement_padding_budget (a : Parameters) (K moved h j s : ℕ)
    (hr : 4000 ≤ a.r) (ht : a.r ≤ 100*a.t) (hu : 0 ≤ a.u)
    (hK : K ≤ a.d) (hm : width a K + moved ≤ a.n)
    (hh : 1000*h ≤ a.r) (hmove : 2000*moved ≤ a.r)
    (hsmall : (4 : ℤ) * ((a.t : ℤ) + a.u + moved) ≤ (a.r : ℤ) * ((a.d-K : ℕ) + s))
    (hss : 1 ≤ s) (hsK : s < K)
    (hj : j ≤ a.d-K) (hInside : h*(K+j) ≤ width a K + moved)
    (hOutside : h*(a.d-K-j) ≤ a.n-(width a K + moved))
    (hZ₁ : 2*a.r ≤ 1000*(h*j-(a.r-h)*s))
    (hZ₂ : 1000*(h*j-(a.r-h)*s) ≤ 3*a.r)
    (n₁ n₂ lost : ℕ)
    (hn₁ : 2000*n₁ ≤ a.r) (hn₂ : 2000*n₂ ≤ a.r) (hLost : 2000*lost ≤ a.r) :
    let b := shiftedSplit a K moved
    let q := a.r-h
    let z := h*j-q*s
    let inside := b.m-h*(K+j)
    let outside := b.N-h*(b.g-j)
    let remove := a.t+moved-z
    remove ≤ inside ∧ n₁ ≤ remove ∧ inside-remove = q*(K-s) ∧
      b.g+s ≤ outside-n₂ ∧ outside-n₂ ≤ q*(b.g+s) ∧
      remove+n₂+lost < a.t := by
  intro b q z I O trim
  have hh' : h ≤ a.r := by omega
  have hq : 1 ≤ q := by unfold q; omega
  have hfg : b.g = a.d-K := rfl
  have hCutN : b.N = a.n - (width a K + moved) := rfl
  have hZ : z = h*j-q*s := rfl
  have hzpos : 0 < z := by change 2*a.r ≤ 1000*z at hZ₁; omega
  have hZeq : (z : ℤ) = (h : ℤ)*j - (q : ℤ)*s := by
    rw [hZ,Nat.cast_sub (show q*s ≤ h*j by rw [hZ] at hzpos; omega),Nat.cast_mul,Nat.cast_mul]
  have htrim : z ≤ a.t+moved := by change 1000*z ≤ 3*a.r at hZ₂; omega
  have htr : (trim : ℤ) = a.t+moved-z := by unfold trim; rw [Nat.cast_sub htrim]; push_cast; rfl
  obtain ⟨hI,hO⟩ := target_complement_lengths a K moved h j s hh' hK hm
  rw [← hZeq] at hI hO
  have hhI : (I : ℤ) = (q : ℤ)*((K : ℤ)-s) + (trim : ℤ) := by
    change (((b.m-h*(K+j) : ℕ)) : ℤ) = _
    rw [Nat.cast_sub (show h*(K+j) ≤ b.m from hInside), Nat.cast_mul, Nat.cast_add]
    exact htr ▸ hI
  have hhO : (O : ℤ) = (q : ℤ)*(b.g+s) - ((a.t : ℤ)+a.u+moved-z) := by
    change (((b.N-h*(b.g-j) : ℕ)) : ℤ) = _
    rw [Nat.cast_sub (by simpa only [hfg,hCutN] using hOutside),Nat.cast_mul,Nat.cast_sub (by simpa only [hfg] using hj)]
    exact hO
  have hhI' : I = q*(K-s)+trim := by
    exact_mod_cast (show (I : ℤ) = ((q*(K-s)+trim : ℕ) : ℤ) by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsK.le,hhI])
  have htrimlo : n₁ ≤ trim := by
    change 1000*z ≤ 3*a.r at hZ₂
    change n₁ ≤ a.t+moved-z
    omega
  have hcutO : (O : ℤ) ≤ (q : ℤ)*(b.g+s) := by
    have htrim' : (z : ℤ) ≤ a.t+moved := by exact_mod_cast htrim
    linarith only [hhO, hu, htrim']
  have hcutO' : O-n₂ ≤ q*(b.g+s) :=
    (Nat.sub_le ..).trans (by exact_mod_cast hcutO)
  have hQ : (3 : ℤ) * a.r ≤ 4*q := by
    unfold q
    rw [Nat.cast_sub hh']
    have hh₀ : (1000 : ℤ)*h ≤ a.r := by exact_mod_cast hh
    omega
  have hCr : (4000 : ℤ) ≤ a.r := by exact_mod_cast hr
  have hz₀ : (0 : ℤ) ≤ z := Int.natCast_nonneg _
  have hn₂' : (2000 : ℤ)*n₂ ≤ a.r := by exact_mod_cast hn₂
  have hg₁ : (1 : ℤ) ≤ (b.g : ℤ)+s := by exact_mod_cast (show 1 ≤ b.g+s by omega)
  have hsmall' : 4*((a.t : ℤ)+a.u+moved) ≤ a.r*((b.g : ℤ)+s) := by simpa only [hfg] using hsmall
  have hmul := mul_le_mul_of_nonneg_right hQ (show (0 : ℤ) ≤ (b.g : ℤ)+s by omega)
  have hscale := mul_le_mul_of_nonneg_left hg₁ (show (0 : ℤ) ≤ (a.r : ℤ)-2 by omega)
  have hlarge : (b.g : ℤ)+s+n₂ ≤ O := by
    nlinarith only [hhO,hsmall',hmul,hscale,hn₂',hCr,hz₀,hg₁]
  have hlarge' : b.g+s ≤ O-n₂ := by
    have hh : b.g+s+n₂ ≤ O := by exact_mod_cast hlarge
    omega
  have hlt : trim+n₂+lost < a.t := by
    change 2*a.r ≤ 1000*z at hZ₁
    change a.t+moved-z+n₂+lost < a.t
    omega
  exact ⟨by omega,htrimlo,by omega,hlarge',hcutO',hlt⟩

end WindowRanks
