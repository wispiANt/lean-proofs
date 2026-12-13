module

public import Alspach.KS34CaseBCore

@[expose] public section

/-! # KS34: V Table 25 (Case B3), t = 43..52.

Generated from V's tables; each row a `plain_of_free` certificate. -/

namespace Alspach
namespace KS34

/-- Table 25, `t = 43` (V appendix line 7053). -/
theorem t25_43 {n : ℕ} [NeZero n] (hn : 2 * (3 * 43 + 6) < n) : PB3 n 43 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 43 + 4) x) (B := 3 * 43 + 4 + 2)
      (ps := [.tri 5 114 119, .tri 7 113 120, .tri 8 68 76, .tri 9 69 78, .tri 10 67 77, .tri 11 110 121, .tri 12 111 123, .tri 13 109 122, .tri 14 65 79, .tri 15 66 81, .tri 16 64 80, .tri 17 107 124, .tri 18 108 126, .tri 19 106 125, .tri 20 62 82, .tri 21 63 84, .tri 22 61 83, .tri 23 71 94, .tri 24 103 127, .tri 25 104 129, .tri 26 102 128, .tri 27 60 87, .tri 28 57 85, .tri 29 101 130, .tri 30 56 86, .tri 31 100 131, .tri 32 58 90, .tri 33 99 132, .tri 34 55 89, .tri 35 98 133, .tri 36 52 88, .tri 37 75 112, .tri 38 54 92, .tri 39 96 135, .tri 40 51 91, .tri 41 74 115, .tri 42 53 95, .tri 43 73 116, .tri 44 49 93, .tri 45 72 117, .tri 46 59 105, .tri 47 50 97, .tri 48 70 118])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 44` (V appendix line 7053). -/
theorem t25_44 {n : ℕ} [NeZero n] (hn : 2 * (3 * 44 + 6) < n) : PB3 n 44 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 44 + 4) x) (B := 3 * 44 + 4 + 2)
      (ps := [.tri 5 115 120, .tri 7 67 74, .tri 8 113 121, .tri 9 66 75, .tri 10 112 122, .tri 11 65 76, .tri 12 111 123, .tri 13 64 77, .tri 14 110 124, .tri 15 63 78, .tri 16 109 125, .tri 17 62 79, .tri 18 108 126, .tri 19 61 80, .tri 20 107 127, .tri 21 84 105, .tri 22 59 81, .tri 23 83 106, .tri 24 72 96, .tri 25 57 82, .tri 26 103 129, .tri 27 101 128, .tri 28 102 130, .tri 29 58 87, .tri 30 56 86, .tri 31 54 85, .tri 32 100 132, .tri 33 98 131, .tri 34 99 133, .tri 35 55 90, .tri 36 53 89, .tri 37 51 88, .tri 38 97 135, .tri 39 52 91, .tri 40 94 134, .tri 41 95 136, .tri 42 50 92, .tri 43 71 114, .tri 44 60 104, .tri 45 93 138, .tri 46 73 119, .tri 47 69 116, .tri 48 70 118, .tri 49 68 117])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 45` (V appendix line 7101). -/
theorem t25_45 {n : ℕ} [NeZero n] (hn : 2 * (3 * 45 + 6) < n) : PB3 n 45 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 45 + 5) x) (B := 3 * 45 + 5)
      (ps := [.tri 5 68 73, .tri 7 112 119, .tri 8 66 74, .tri 9 111 120, .tri 10 65 75, .tri 11 110 121, .tri 12 64 76, .tri 13 109 122, .tri 14 63 77, .tri 15 108 123, .tri 16 62 78, .tri 17 107 124, .tri 18 61 79, .tri 19 106 125, .tri 20 60 80, .tri 21 105 126, .tri 22 59 81, .tri 23 92 115, .tri 24 104 128, .tri 25 58 83, .tri 26 103 129, .tri 27 57 84, .tri 28 102 130, .tri 29 56 85, .tri 30 101 131, .tri 31 55 86, .tri 32 100 132, .tri 33 54 87, .tri 34 99 133, .tri 35 53 88, .tri 36 98 134, .tri 37 52 89, .tri 38 97 135, .tri 39 51 90, .tri 40 96 136, .tri 41 72 113, .tri 42 95 137, .tri 43 71 114, .tri 44 94 138, .tri 45 82 127, .tri 46 93 139, .tri 47 69 116, .tri 48 70 118, .tri 49 91 140, .tri 50 67 117])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 46` (V appendix line 7101). -/
theorem t25_46 {n : ℕ} [NeZero n] (hn : 2 * (3 * 46 + 6) < n) : PB3 n 46 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 46 + 5) x) (B := 3 * 46 + 5)
      (ps := [.tri 5 70 75, .tri 7 118 125, .tri 8 69 77, .tri 9 117 126, .tri 10 68 78, .tri 11 116 127, .tri 12 67 79, .tri 13 115 128, .tri 14 66 80, .tri 15 114 129, .tri 16 65 81, .tri 17 113 130, .tri 18 64 82, .tri 19 112 131, .tri 20 63 83, .tri 21 111 132, .tri 22 62 84, .tri 23 87 110, .tri 24 85 109, .tri 25 97 122, .tri 26 108 134, .tri 27 61 88, .tri 28 107 135, .tri 29 60 89, .tri 30 106 136, .tri 31 59 90, .tri 32 105 137, .tri 33 58 91, .tri 34 104 138, .tri 35 57 92, .tri 36 103 139, .tri 37 56 93, .tri 38 102 140, .tri 39 55 94, .tri 40 101 141, .tri 41 54 95, .tri 42 100 142, .tri 43 76 119, .tri 44 52 96, .tri 45 98 143, .tri 46 53 99, .tri 47 86 133, .tri 48 73 121, .tri 49 71 120, .tri 50 74 124, .tri 51 72 123])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 47` (V appendix line 7101). -/
theorem t25_47 {n : ℕ} [NeZero n] (hn : 2 * (3 * 47 + 6) < n) : PB3 n 47 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 47 + 4) x) (B := 3 * 47 + 4 + 2)
      (ps := [.tri 5 124 129, .tri 7 75 82, .tri 8 122 130, .tri 9 74 83, .tri 10 121 131, .tri 11 73 84, .tri 12 120 132, .tri 13 72 85, .tri 14 119 133, .tri 15 71 86, .tri 16 118 134, .tri 17 70 87, .tri 18 117 135, .tri 19 69 88, .tri 20 116 136, .tri 21 68 89, .tri 22 115 137, .tri 23 67 90, .tri 24 78 102, .tri 25 113 138, .tri 26 66 92, .tri 27 64 91, .tri 28 111 139, .tri 29 112 141, .tri 30 110 140, .tri 31 62 93, .tri 32 63 95, .tri 33 61 94, .tri 34 108 142, .tri 35 109 144, .tri 36 107 143, .tri 37 59 96, .tri 38 60 98, .tri 39 58 97, .tri 40 105 145, .tri 41 106 147, .tri 42 57 99, .tri 43 80 123, .tri 44 56 100, .tri 45 81 126, .tri 46 79 125, .tri 47 54 101, .tri 48 55 103, .tri 49 65 114, .tri 50 77 127, .tri 51 53 104, .tri 52 76 128])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 48` (V appendix line 7101). -/
theorem t25_48 {n : ℕ} [NeZero n] (hn : 2 * (3 * 48 + 6) < n) : PB3 n 48 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 48 + 4) x) (B := 3 * 48 + 4 + 2)
      (ps := [.tri 5 125 130, .tri 7 74 81, .tri 8 123 131, .tri 9 71 80, .tri 10 72 82, .tri 11 122 133, .tri 12 120 132, .tri 13 121 134, .tri 14 70 84, .tri 15 68 83, .tri 16 69 85, .tri 17 119 136, .tri 18 117 135, .tri 19 118 137, .tri 20 67 87, .tri 21 65 86, .tri 22 116 138, .tri 23 91 114, .tri 24 64 88, .tri 25 90 115, .tri 26 63 89, .tri 27 76 103, .tri 28 112 140, .tri 29 110 139, .tri 30 111 141, .tri 31 62 93, .tri 32 60 92, .tri 33 61 94, .tri 34 109 143, .tri 35 107 142, .tri 36 108 144, .tri 37 59 96, .tri 38 57 95, .tri 39 58 97, .tri 40 106 146, .tri 41 104 145, .tri 42 105 147, .tri 43 56 99, .tri 44 54 98, .tri 45 79 124, .tri 46 102 148, .tri 47 66 113, .tri 48 53 101, .tri 49 77 126, .tri 50 100 150, .tri 51 78 129, .tri 52 75 127, .tri 55 73 128])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 49` (V appendix line 7101). -/
theorem t25_49 {n : ℕ} [NeZero n] (hn : 2 * (3 * 49 + 6) < n) : PB3 n 49 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 49 + 5) x) (B := 3 * 49 + 5)
      (ps := [.tri 5 74 79, .tri 7 122 129, .tri 8 72 80, .tri 9 121 130, .tri 10 71 81, .tri 11 120 131, .tri 12 70 82, .tri 13 119 132, .tri 14 69 83, .tri 15 118 133, .tri 16 68 84, .tri 17 117 134, .tri 18 67 85, .tri 19 116 135, .tri 20 66 86, .tri 21 115 136, .tri 22 65 87, .tri 23 114 137, .tri 24 64 88, .tri 25 100 125, .tri 26 113 139, .tri 27 63 90, .tri 28 112 140, .tri 29 62 91, .tri 30 111 141, .tri 31 61 92, .tri 32 110 142, .tri 33 60 93, .tri 34 109 143, .tri 35 59 94, .tri 36 108 144, .tri 37 58 95, .tri 38 107 145, .tri 39 57 96, .tri 40 106 146, .tri 41 56 97, .tri 42 105 147, .tri 43 55 98, .tri 44 104 148, .tri 45 78 123, .tri 46 103 149, .tri 47 77 124, .tri 48 102 150, .tri 49 89 138, .tri 50 101 151, .tri 51 75 126, .tri 52 76 128, .tri 53 99 152, .tri 54 73 127])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 50` (V appendix line 7146). -/
theorem t25_50 {n : ℕ} [NeZero n] (hn : 2 * (3 * 50 + 6) < n) : PB3 n 50 :=
  ⟨fun _ => plain_of_free (fun x => memF1 (3 * 50 + 5) x) (B := 3 * 50 + 5)
      (ps := [.tri 5 76 81, .tri 7 128 135, .tri 8 75 83, .tri 9 127 136, .tri 10 74 84, .tri 11 126 137, .tri 12 73 85, .tri 13 125 138, .tri 14 72 86, .tri 15 124 139, .tri 16 71 87, .tri 17 123 140, .tri 18 70 88, .tri 19 122 141, .tri 20 69 89, .tri 21 121 142, .tri 22 68 90, .tri 23 120 143, .tri 24 67 91, .tri 25 94 119, .tri 26 92 118, .tri 27 105 132, .tri 28 117 145, .tri 29 66 95, .tri 30 116 146, .tri 31 65 96, .tri 32 115 147, .tri 33 64 97, .tri 34 114 148, .tri 35 63 98, .tri 36 113 149, .tri 37 62 99, .tri 38 112 150, .tri 39 61 100, .tri 40 111 151, .tri 41 60 101, .tri 42 110 152, .tri 43 59 102, .tri 44 109 153, .tri 45 58 103, .tri 46 108 154, .tri 47 82 129, .tri 48 56 104, .tri 49 106 155, .tri 50 57 107, .tri 51 93 144, .tri 52 79 131, .tri 53 77 130, .tri 54 80 134, .tri 55 78 133])
      (by decide +kernel) (by omega),
    fun h => absurd h (by decide)⟩

/-- Table 25, `t = 51` (V appendix line 7146). -/
theorem t25_51 {n : ℕ} [NeZero n] (hn : 2 * (3 * 51 + 6) < n) : PB3 n 51 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 51 + 4) x) (B := 3 * 51 + 4 + 2)
      (ps := [.tri 5 39 44, .tri 7 38 45, .tri 8 40 48, .tri 9 37 46, .tri 10 42 52, .tri 11 36 47, .tri 12 104 116, .tri 13 105 118, .tri 14 35 49, .tri 15 102 117, .tri 16 34 50, .tri 17 103 120, .tri 18 101 119, .tri 19 106 125, .tri 20 107 127, .tri 21 100 121, .tri 22 108 130, .tri 23 99 122, .tri 24 109 133, .tri 25 98 123, .tri 26 110 136, .tri 27 97 124, .tri 28 111 139, .tri 29 112 141, .tri 30 96 126, .tri 31 114 145, .tri 32 115 147, .tri 33 95 128, .tri 41 88 129, .tri 43 113 156, .tri 51 80 131, .tri 53 79 132, .tri 54 81 135, .tri 55 82 137, .tri 56 78 134, .tri 57 83 140, .tri 58 90 148, .tri 59 92 151, .tri 60 89 149, .tri 61 77 138, .tri 62 91 153, .tri 63 87 150, .tri 64 93 157, .tri 65 94 159, .tri 66 76 142, .tri 67 85 152, .tri 68 75 143, .tri 69 86 155, .tri 70 84 154, .tri 71 73 144, .tri 72 74 146])
      (by decide +kernel) (by omega)⟩

/-- Table 25, `t = 52` (V appendix line 7146). -/
theorem t25_52 {n : ℕ} [NeZero n] (hn : 2 * (3 * 52 + 6) < n) : PB3 n 52 :=
  ⟨fun h => absurd h (by decide),
    fun _ => plain_of_free (fun x => memF2 (3 * 52 + 4) x) (B := 3 * 52 + 4 + 2)
      (ps := [.tri 5 38 43, .tri 7 37 44, .tri 8 39 47, .tri 9 36 45, .tri 10 40 50, .tri 11 35 46, .tri 12 106 118, .tri 13 107 120, .tri 14 34 48, .tri 15 104 119, .tri 16 105 121, .tri 17 108 125, .tri 18 33 51, .tri 19 103 122, .tri 20 109 129, .tri 21 102 123, .tri 22 110 132, .tri 23 101 124, .tri 24 111 135, .tri 25 112 137, .tri 26 100 126, .tri 27 113 140, .tri 28 99 127, .tri 29 114 143, .tri 30 98 128, .tri 31 116 147, .tri 32 117 149, .tri 41 89 130, .tri 42 115 157, .tri 49 82 131, .tri 52 81 133, .tri 53 83 136, .tri 54 80 134, .tri 55 84 139, .tri 56 85 141, .tri 57 93 150, .tri 58 94 152, .tri 59 79 138, .tri 60 91 151, .tri 61 97 158, .tri 62 92 154, .tri 63 90 153, .tri 64 78 142, .tri 65 95 160, .tri 66 96 162, .tri 67 77 144, .tri 68 87 155, .tri 69 76 145, .tri 70 86 156, .tri 71 88 159, .tri 72 74 146, .tri 73 75 148])
      (by decide +kernel) (by omega)⟩

end KS34
end Alspach
