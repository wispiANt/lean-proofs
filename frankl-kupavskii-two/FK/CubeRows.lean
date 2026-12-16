module
public import FK.CubeThree
public import FK.SquareDensities
public import FK.SquareRows

@[expose] public section
namespace FK.Cube
open EMC.Cert (κ ρ t d)

inductive Cover (k : ℕ) (M Q : ℝ) : ℝ → ℝ → Prop
| single {l r q : ℝ} (hq : 0 ≤ q)
    (hl : One (↑(3*k+1 : ℕ)) (cap k) M Q q l)
    (hr : One (↑(3*k+1 : ℕ)) (cap k) M Q q r) : Cover k M Q l r
| join {l u r : ℝ} (hl : Cover k M Q l u) (hr : Cover k M Q u r) : Cover k M Q l r
| low {l r : ℝ} (hk : k = 7) (hr : r ≤ 1/2) (h : Low M Q) : Cover k M Q l r

def Test (k : ℕ) (l r M : ℝ) : Prop :=
  ∃ Q R : ℝ, κ k * Q ≤ Cert.wLo k (density k) (Cert.cut k (density k) l) ∧
    (coordCap k ≤ R ∨ Cert.B1 k (density k) (Cert.cut k (density k) r) ≤ κ k * R^2) ∧
    0 ≤ cap k ∧ cap k ≤ R ∧ Cover k M Q (cap k) R

set_option maxHeartbeats 1500000

private theorem check7_0 : Test 7 0 40 (460/1000) := by
  refine ⟨467/1000,469/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density7, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density7, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · refine Cover.low rfl (by norm_num) ?_
    rintro b C (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

private theorem check7_40 : Test 7 40 60 (370/1000) := by
  refine ⟨575/1000,574/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density7, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density7, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  refine Cover.join (u := 1/2) ?_ ?_
  · refine Cover.low rfl (by norm_num) ?_
    rintro b C (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  refine Cover.join (u := 550/1000) ?_ ?_
  · apply Cover.single (q := 9/100) <;> norm_num [One, B, cap, f, max_def]
  · apply Cover.single (q := 11/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check7_60 : Test 7 60 70 (350/1000) := by
  refine ⟨630/1000,620/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density7, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density7, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  refine Cover.join (u := 1/2) ?_ ?_
  · refine Cover.low rfl (by norm_num) ?_
    rintro b C (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  refine Cover.join (u := 550/1000) ?_ ?_
  · apply Cover.single (q := 9/100) <;> norm_num [One, B, cap, f, max_def]
  refine Cover.join (u := 600/1000) ?_ ?_
  · apply Cover.single (q := 11/100) <;> norm_num [One, B, cap, f, max_def]
  · apply Cover.single (q := 15/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check7_70 : Test 7 70 75 (335/1000) := by
  refine ⟨657/1000,642/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density7, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density7, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  refine Cover.join (u := 1/2) ?_ ?_
  · refine Cover.low rfl (by norm_num) ?_
    rintro b C (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  refine Cover.join (u := 550/1000) ?_ ?_
  · apply Cover.single (q := 9/100) <;> norm_num [One, B, cap, f, max_def]
  refine Cover.join (u := 600/1000) ?_ ?_
  · apply Cover.single (q := 11/100) <;> norm_num [One, B, cap, f, max_def]
  refine Cover.join (u := 630/1000) ?_ ?_
  · apply Cover.single (q := 15/100) <;> norm_num [One, B, cap, f, max_def]
  · apply Cover.single (q := 21/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check7_75 : Test 7 75 80 (320/1000) := by
  refine ⟨671/1000,651/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density7, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density7, coordCap]
  refine Cover.join (u := 1/2) ?_ ?_
  · refine Cover.low rfl (by norm_num) ?_
    rintro b C (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  refine Cover.join (u := 550/1000) ?_ ?_
  · apply Cover.single (q := 9/100) <;> norm_num [One, B, cap, f, max_def]
  refine Cover.join (u := 600/1000) ?_ ?_
  · apply Cover.single (q := 11/100) <;> norm_num [One, B, cap, f, max_def]
  refine Cover.join (u := 630/1000) ?_ ?_
  · apply Cover.single (q := 15/100) <;> norm_num [One, B, cap, f, max_def]
  · apply Cover.single (q := 21/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check7_80 : Test 7 80 85 (310/1000) := by
  refine ⟨684/1000,651/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density7, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density7, coordCap]
  refine Cover.join (u := 1/2) ?_ ?_
  · refine Cover.low rfl (by norm_num) ?_
    rintro b C (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  refine Cover.join (u := 550/1000) ?_ ?_
  · apply Cover.single (q := 9/100) <;> norm_num [One, B, cap, f, max_def]
  refine Cover.join (u := 600/1000) ?_ ?_
  · apply Cover.single (q := 11/100) <;> norm_num [One, B, cap, f, max_def]
  refine Cover.join (u := 630/1000) ?_ ?_
  · apply Cover.single (q := 15/100) <;> norm_num [One, B, cap, f, max_def]
  · apply Cover.single (q := 21/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check7_85 : Test 7 85 100 (295/1000) := by
  refine ⟨698/1000,651/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density7, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density7, coordCap]
  refine Cover.join (u := 1/2) ?_ ?_
  · refine Cover.low rfl (by norm_num) ?_
    rintro b C (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  refine Cover.join (u := 550/1000) ?_ ?_
  · apply Cover.single (q := 9/100) <;> norm_num [One, B, cap, f, max_def]
  refine Cover.join (u := 600/1000) ?_ ?_
  · apply Cover.single (q := 11/100) <;> norm_num [One, B, cap, f, max_def]
  refine Cover.join (u := 630/1000) ?_ ?_
  · apply Cover.single (q := 15/100) <;> norm_num [One, B, cap, f, max_def]
  · apply Cover.single (q := 21/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check8_0 : Test 8 0 50 (510/1000) := by
  refine ⟨474/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density8, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density8, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check8_50 : Test 8 50 100 (395/1000) := by
  refine ⟨604/1000,649/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density8, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density8, coordCap]
  refine Cover.join (u := 620/1000) ?_ ?_
  · apply Cover.single (q := 5/100) <;> norm_num [One, B, cap, f, max_def]
  · apply Cover.single (q := 20/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check9_0 : Test 9 0 50 (460/1000) := by
  refine ⟨477/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density9, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density9, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check9_50 : Test 9 50 100 (460/1000) := by
  refine ⟨603/1000,648/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density9, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density9, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check10_0 : Test 10 0 50 (495/1000) := by
  refine ⟨478/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density10, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density10, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check10_50 : Test 10 50 100 (495/1000) := by
  refine ⟨601/1000,649/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density10, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density10, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check11_0 : Test 11 0 50 (495/1000) := by
  refine ⟨477/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density11, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density11, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check11_50 : Test 11 50 100 (495/1000) := by
  refine ⟨598/1000,649/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density11, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density11, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check12_0 : Test 12 0 50 (495/1000) := by
  refine ⟨475/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density12, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density12, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check12_50 : Test 12 50 100 (495/1000) := by
  refine ⟨596/1000,650/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density12, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density12, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check13_0 : Test 13 0 50 (520/1000) := by
  refine ⟨473/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density13, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density13, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check13_50 : Test 13 50 100 (520/1000) := by
  refine ⟨593/1000,651/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density13, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density13, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check14_0 : Test 14 0 50 (520/1000) := by
  refine ⟨471/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density14, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density14, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check14_50 : Test 14 50 100 (520/1000) := by
  refine ⟨591/1000,652/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density14, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density14, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check15_0 : Test 15 0 50 (520/1000) := by
  refine ⟨469/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density15, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density15, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check15_50 : Test 15 50 100 (520/1000) := by
  refine ⟨588/1000,653/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density15, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density15, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check16_0 : Test 16 0 50 (520/1000) := by
  refine ⟨468/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density16, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density16, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check16_50 : Test 16 50 100 (520/1000) := by
  refine ⟨586/1000,654/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density16, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density16, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check17_0 : Test 17 0 50 (520/1000) := by
  refine ⟨466/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density17, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density17, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check17_50 : Test 17 50 100 (520/1000) := by
  refine ⟨584/1000,654/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density17, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density17, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check18_0 : Test 18 0 50 (520/1000) := by
  refine ⟨464/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density18, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density18, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check18_50 : Test 18 50 100 (520/1000) := by
  refine ⟨583/1000,655/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density18, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density18, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check19_0 : Test 19 0 50 (520/1000) := by
  refine ⟨463/1000,520/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density19, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · right
    norm_num [Cert.density19, Cert.B1, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

private theorem check19_50 : Test 19 50 100 (520/1000) := by
  refine ⟨581/1000,656/1000,?_,?_,by norm_num [cap],by norm_num [cap],?_⟩
  · norm_num [Cert.density19, Cert.wLo, Cert.c, Cert.v, Cert.cut, Cert.mLo, Cert.mHi, κ, ρ, t, d]
  · left
    norm_num [Cert.density19, coordCap]
  · apply Cover.single (q := 2/100) <;> norm_num [One, B, cap, f, max_def]

theorem checks {k : ℕ} {l r M : ℝ} (hr : Cert.row k l r M) : Test k l r M := by
  rcases hr with ⟨rfl,h⟩|⟨rfl,h⟩|⟨h,g⟩
  · rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact check7_0
    · exact check7_40
    · exact check7_60
    · exact check7_70
    · exact check7_75
    · exact check7_80
    · exact check7_85
  · rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact check8_0
    · exact check8_50
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨rfl,rfl⟩|⟨hl,hu,rfl⟩|⟨hl,hu,rfl⟩
    · exact check9_0
    · interval_cases k
      · exact check10_0
      · exact check11_0
      · exact check12_0
    · interval_cases k
      · exact check13_0
      · exact check14_0
      · exact check15_0
      · exact check16_0
      · exact check17_0
      · exact check18_0
      · exact check19_0
    · exact check9_50
    · interval_cases k
      · exact check10_50
      · exact check11_50
      · exact check12_50
    · interval_cases k
      · exact check13_50
      · exact check14_50
      · exact check15_50
      · exact check16_50
      · exact check17_50
      · exact check18_50
      · exact check19_50

end FK.Cube
