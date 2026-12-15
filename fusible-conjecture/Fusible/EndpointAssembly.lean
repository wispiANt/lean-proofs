module

public import Fusible.FixedWindowCases
public import Fusible.EndpointIndex
public import Fusible.CellTransportRows

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open Theorem6 (bit)
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem branch_14_36769 : EndpointCellBound 14 (36769/16384:ℚ) (353/128:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 15 73537 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_15_73538 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73537,by norm_num [bit]⟩ ⟨90367,by norm_num [bit]⟩ fA fB

private theorem branch_13_18322 : EndpointCellBound 13 (9161/4096:ℚ) (22655/8192:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 14 36643 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_14_36644 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73286,by norm_num [bit]⟩ ⟨90618,by norm_num [bit]⟩ fA fB

private theorem branch_13_18323 : EndpointCellBound 13 (18323/8192:ℚ) (11327/4096:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 14 36645 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_14_36646 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73290,by norm_num [bit]⟩ ⟨90614,by norm_num [bit]⟩ fA fB

private theorem branch_13_18325 : EndpointCellBound 13 (18325/8192:ℚ) (5663/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 14 36649 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_14_36650 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73298,by norm_num [bit]⟩ ⟨90606,by norm_num [bit]⟩ fA fB

private theorem branch_13_18329 : EndpointCellBound 13 (18329/8192:ℚ) (2831/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 14 36657 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_14_36658 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73314,by norm_num [bit]⟩ ⟨90590,by norm_num [bit]⟩ fA fB

private theorem branch_13_18353 : EndpointCellBound 13 (18353/8192:ℚ) (707/256:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 14 36705 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_14_36706 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73410,by norm_num [bit]⟩ ⟨90494,by norm_num [bit]⟩ fA fB

private theorem branch_13_18385 : EndpointCellBound 13 (18385/8192:ℚ) (353/128:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_14_36769 using 1 <;> norm_num [bit]
  · convert fixed_cell_14_36770 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73538,by norm_num [bit]⟩ ⟨90366,by norm_num [bit]⟩ fA fB

private theorem branch_12_9100 : EndpointCellBound 12 (2275/1024:ℚ) (11389/4096:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18199 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18200 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72796,by norm_num [bit]⟩ ⟨91108,by norm_num [bit]⟩ fA fB

private theorem branch_12_9102 : EndpointCellBound 12 (4551/2048:ℚ) (11387/4096:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18203 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18204 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72812,by norm_num [bit]⟩ ⟨91092,by norm_num [bit]⟩ fA fB

private theorem branch_12_9103 : EndpointCellBound 12 (9103/4096:ℚ) (5693/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18205 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18206 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72820,by norm_num [bit]⟩ ⟨91084,by norm_num [bit]⟩ fA fB

private theorem branch_12_9114 : EndpointCellBound 12 (4557/2048:ℚ) (11375/4096:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18227 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18228 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72908,by norm_num [bit]⟩ ⟨90996,by norm_num [bit]⟩ fA fB

private theorem branch_12_9115 : EndpointCellBound 12 (9115/4096:ℚ) (5687/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18229 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18230 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72916,by norm_num [bit]⟩ ⟨90988,by norm_num [bit]⟩ fA fB

private theorem branch_12_9117 : EndpointCellBound 12 (9117/4096:ℚ) (2843/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18233 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18234 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72932,by norm_num [bit]⟩ ⟨90972,by norm_num [bit]⟩ fA fB

private theorem branch_12_9130 : EndpointCellBound 12 (4565/2048:ℚ) (11359/4096:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18259 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18260 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73036,by norm_num [bit]⟩ ⟨90868,by norm_num [bit]⟩ fA fB

private theorem branch_12_9131 : EndpointCellBound 12 (9131/4096:ℚ) (5679/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18261 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18262 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73044,by norm_num [bit]⟩ ⟨90860,by norm_num [bit]⟩ fA fB

private theorem branch_12_9133 : EndpointCellBound 12 (9133/4096:ℚ) (2839/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18265 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18266 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73060,by norm_num [bit]⟩ ⟨90844,by norm_num [bit]⟩ fA fB

private theorem branch_12_9145 : EndpointCellBound 12 (9145/4096:ℚ) (709/256:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18289 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18290 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73156,by norm_num [bit]⟩ ⟨90748,by norm_num [bit]⟩ fA fB

private theorem branch_12_9161 : EndpointCellBound 12 (9161/4096:ℚ) (177/64:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18321 (by decide) using 1 <;> norm_num [bit]
  · convert branch_13_18322 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73284,by norm_num [bit]⟩ ⟨90620,by norm_num [bit]⟩ fA fB

private theorem branch_12_9162 : EndpointCellBound 12 (4581/2048:ℚ) (11327/4096:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_13_18323 using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18324 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73292,by norm_num [bit]⟩ ⟨90612,by norm_num [bit]⟩ fA fB

private theorem branch_12_9163 : EndpointCellBound 12 (9163/4096:ℚ) (5663/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_13_18325 using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18326 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73300,by norm_num [bit]⟩ ⟨90604,by norm_num [bit]⟩ fA fB

private theorem branch_12_9165 : EndpointCellBound 12 (9165/4096:ℚ) (2831/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_13_18329 using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18330 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73316,by norm_num [bit]⟩ ⟨90588,by norm_num [bit]⟩ fA fB

private theorem branch_12_9169 : EndpointCellBound 12 (9169/4096:ℚ) (1415/512:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 13 18337 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18338 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73348,by norm_num [bit]⟩ ⟨90556,by norm_num [bit]⟩ fA fB

private theorem branch_12_9177 : EndpointCellBound 12 (9177/4096:ℚ) (707/256:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_13_18353 using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18354 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73412,by norm_num [bit]⟩ ⟨90492,by norm_num [bit]⟩ fA fB

private theorem branch_12_9193 : EndpointCellBound 12 (9193/4096:ℚ) (353/128:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_13_18385 using 1 <;> norm_num [bit]
  · convert fixed_cell_13_18386 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73540,by norm_num [bit]⟩ ⟨90364,by norm_num [bit]⟩ fA fB

private theorem branch_11_4352 : EndpointCellBound 11 (17/8:ℚ) (5893/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert fixed_cell_12_8703 using 1 <;> norm_num [bit]
  · convert (endpoint_key_cell (k := 12) (B := (11785/4096:ℚ)) (by decide)) using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨69624,by norm_num [bit]⟩ ⟨94280,by norm_num [bit]⟩ fA fB

private theorem branch_11_4496 : EndpointCellBound 11 (281/128:ℚ) (5749/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 8991 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_8992 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨71928,by norm_num [bit]⟩ ⟨91976,by norm_num [bit]⟩ fA fB

private theorem branch_11_4504 : EndpointCellBound 11 (563/256:ℚ) (5741/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9007 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9008 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72056,by norm_num [bit]⟩ ⟨91848,by norm_num [bit]⟩ fA fB

private theorem branch_11_4510 : EndpointCellBound 11 (2255/1024:ℚ) (5735/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9019 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9020 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72152,by norm_num [bit]⟩ ⟨91752,by norm_num [bit]⟩ fA fB

private theorem branch_11_4511 : EndpointCellBound 11 (4511/2048:ℚ) (2867/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9021 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9022 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72168,by norm_num [bit]⟩ ⟨91736,by norm_num [bit]⟩ fA fB

private theorem branch_11_4520 : EndpointCellBound 11 (565/256:ℚ) (5725/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9039 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9040 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72312,by norm_num [bit]⟩ ⟨91592,by norm_num [bit]⟩ fA fB

private theorem branch_11_4526 : EndpointCellBound 11 (2263/1024:ℚ) (5719/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9051 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9052 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72408,by norm_num [bit]⟩ ⟨91496,by norm_num [bit]⟩ fA fB

private theorem branch_11_4527 : EndpointCellBound 11 (4527/2048:ℚ) (2859/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9053 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9054 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72424,by norm_num [bit]⟩ ⟨91480,by norm_num [bit]⟩ fA fB

private theorem branch_11_4534 : EndpointCellBound 11 (2267/1024:ℚ) (5711/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9067 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9068 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72536,by norm_num [bit]⟩ ⟨91368,by norm_num [bit]⟩ fA fB

private theorem branch_11_4535 : EndpointCellBound 11 (4535/2048:ℚ) (2855/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9069 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9070 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72552,by norm_num [bit]⟩ ⟨91352,by norm_num [bit]⟩ fA fB

private theorem branch_11_4541 : EndpointCellBound 11 (4541/2048:ℚ) (713/256:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9081 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9082 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72648,by norm_num [bit]⟩ ⟨91256,by norm_num [bit]⟩ fA fB

private theorem branch_11_4550 : EndpointCellBound 11 (2275/1024:ℚ) (5695/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9099 (by decide) using 1 <;> norm_num [bit]
  · convert branch_12_9100 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72792,by norm_num [bit]⟩ ⟨91112,by norm_num [bit]⟩ fA fB

private theorem branch_11_4551 : EndpointCellBound 11 (4551/2048:ℚ) (2847/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9101 (by decide) using 1 <;> norm_num [bit]
  · convert branch_12_9102 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72808,by norm_num [bit]⟩ ⟨91096,by norm_num [bit]⟩ fA fB

private theorem branch_11_4552 : EndpointCellBound 11 (569/256:ℚ) (5693/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9103 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9104 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72824,by norm_num [bit]⟩ ⟨91080,by norm_num [bit]⟩ fA fB

private theorem branch_11_4554 : EndpointCellBound 11 (2277/1024:ℚ) (5691/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9107 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9108 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72856,by norm_num [bit]⟩ ⟨91048,by norm_num [bit]⟩ fA fB

private theorem branch_11_4555 : EndpointCellBound 11 (4555/2048:ℚ) (2845/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9109 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9110 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72872,by norm_num [bit]⟩ ⟨91032,by norm_num [bit]⟩ fA fB

private theorem branch_11_4557 : EndpointCellBound 11 (4557/2048:ℚ) (711/256:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9113 (by decide) using 1 <;> norm_num [bit]
  · convert branch_12_9114 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72904,by norm_num [bit]⟩ ⟨91000,by norm_num [bit]⟩ fA fB

private theorem branch_11_4558 : EndpointCellBound 11 (2279/1024:ℚ) (5687/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9115 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9116 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72920,by norm_num [bit]⟩ ⟨90984,by norm_num [bit]⟩ fA fB

private theorem branch_11_4559 : EndpointCellBound 11 (4559/2048:ℚ) (2843/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9117 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9118 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨72936,by norm_num [bit]⟩ ⟨90968,by norm_num [bit]⟩ fA fB

private theorem branch_11_4565 : EndpointCellBound 11 (4565/2048:ℚ) (355/128:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9129 (by decide) using 1 <;> norm_num [bit]
  · convert branch_12_9130 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73032,by norm_num [bit]⟩ ⟨90872,by norm_num [bit]⟩ fA fB

private theorem branch_11_4566 : EndpointCellBound 11 (2283/1024:ℚ) (5679/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9131 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9132 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73048,by norm_num [bit]⟩ ⟨90856,by norm_num [bit]⟩ fA fB

private theorem branch_11_4567 : EndpointCellBound 11 (4567/2048:ℚ) (2839/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9133 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9134 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73064,by norm_num [bit]⟩ ⟨90840,by norm_num [bit]⟩ fA fB

private theorem branch_11_4569 : EndpointCellBound 11 (4569/2048:ℚ) (1419/512:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9137 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9138 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73096,by norm_num [bit]⟩ ⟨90808,by norm_num [bit]⟩ fA fB

private theorem branch_11_4573 : EndpointCellBound 11 (4573/2048:ℚ) (709/256:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9145 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9146 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73160,by norm_num [bit]⟩ ⟨90744,by norm_num [bit]⟩ fA fB

private theorem branch_11_4581 : EndpointCellBound 11 (4581/2048:ℚ) (177/64:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9161 using 1 <;> norm_num [bit]
  · convert branch_12_9162 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73288,by norm_num [bit]⟩ ⟨90616,by norm_num [bit]⟩ fA fB

private theorem branch_11_4582 : EndpointCellBound 11 (2291/1024:ℚ) (5663/2048:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9163 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9164 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73304,by norm_num [bit]⟩ ⟨90600,by norm_num [bit]⟩ fA fB

private theorem branch_11_4583 : EndpointCellBound 11 (4583/2048:ℚ) (2831/1024:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9165 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9166 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73320,by norm_num [bit]⟩ ⟨90584,by norm_num [bit]⟩ fA fB

private theorem branch_11_4585 : EndpointCellBound 11 (4585/2048:ℚ) (1415/512:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9169 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9170 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73352,by norm_num [bit]⟩ ⟨90552,by norm_num [bit]⟩ fA fB

private theorem branch_11_4589 : EndpointCellBound 11 (4589/2048:ℚ) (707/256:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9177 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9178 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73416,by norm_num [bit]⟩ ⟨90488,by norm_num [bit]⟩ fA fB

private theorem branch_11_4597 : EndpointCellBound 11 (4597/2048:ℚ) (353/128:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert branch_12_9193 using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9194 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨73544,by norm_num [bit]⟩ ⟨90360,by norm_num [bit]⟩ fA fB

private theorem branch_11_4837 : EndpointCellBound 11 (4837/2048:ℚ) (169/64:ℚ) := by
  apply endpoint_cell_halves (by norm_num [bit])
  · convert CellTransport.word_cell_bound 12 9673 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_12_9674 using 1 <;> norm_num [bit]
  · intro fA fB
    exact frontier_subdivision_grid_pair (by norm_num [bit]) (by norm_num [bit])
      (by norm_num [bit]) (by norm_num [bit])
      ⟨77384,by norm_num [bit]⟩ ⟨86520,by norm_num [bit]⟩ fA fB

private theorem range_0 (j : ℕ) (lo : 4101≤j) (hi : j≤4132)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · contradiction
  · convert CellTransport.word_cell_bound 11 4102 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4103 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4104 (by decide) using 1 <;> norm_num [bit]
  · contradiction
  · convert CellTransport.word_cell_bound 11 4106 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4107 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4108 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4109 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4110 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4111 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4112 (by decide) using 1 <;> norm_num [bit]
  · contradiction
  · convert CellTransport.word_cell_bound 11 4114 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4115 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4116 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4117 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4118 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4119 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4120 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4121 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4122 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4123 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4124 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4125 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4126 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4127 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4128 (by decide) using 1 <;> norm_num [bit]
  · contradiction
  · convert CellTransport.word_cell_bound 11 4130 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4131 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4132 (by decide) using 1 <;> norm_num [bit]

private theorem range_1 (j : ℕ) (lo : 4133≤j) (hi : j≤4164)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4133 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4134 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4135 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4136 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4137 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4138 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4139 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4140 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4141 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4142 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4143 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4144 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4145 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4146 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4147 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4148 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4149 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4150 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4151 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4152 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4153 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4154 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4155 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4156 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4157 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4158 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4159 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4160 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4161 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4162 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4163 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4164 (by decide) using 1 <;> norm_num [bit]

private theorem range_2 (j : ℕ) (lo : 4165≤j) (hi : j≤4196)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4165 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4166 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4167 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4168 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4169 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4170 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4171 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4172 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4173 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4174 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4175 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4176 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4177 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4178 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4179 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4180 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4181 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4182 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4183 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4184 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4185 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4186 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4187 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4188 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4189 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4190 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4191 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4192 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4193 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4194 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4195 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4196 (by decide) using 1 <;> norm_num [bit]

private theorem range_3 (j : ℕ) (lo : 4197≤j) (hi : j≤4228)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4197 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4198 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4199 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4200 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4201 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4202 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4203 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4204 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4205 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4206 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4207 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4208 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4209 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4210 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4211 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4212 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4213 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4214 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4215 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4216 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4217 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4218 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4219 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4220 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4221 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4222 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4223 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4224 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4225 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4226 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4227 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4228 (by decide) using 1 <;> norm_num [bit]

private theorem range_4 (j : ℕ) (lo : 4229≤j) (hi : j≤4260)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4229 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4230 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4231 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4232 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4233 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4234 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4235 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4236 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4237 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4238 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4239 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4240 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4241 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4242 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4243 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4244 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4245 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4246 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4247 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4248 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4249 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4250 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4251 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4252 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4253 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4254 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4255 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4256 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4257 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4258 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4259 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4260 (by decide) using 1 <;> norm_num [bit]

private theorem range_5 (j : ℕ) (lo : 4261≤j) (hi : j≤4292)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4261 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4262 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4263 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4264 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4265 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4266 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4267 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4268 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4269 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4270 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4271 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4272 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4273 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4274 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4275 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4276 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4277 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4278 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4279 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4280 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4281 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4282 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4283 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4284 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4285 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4286 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4287 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4288 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4289 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4290 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4291 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4292 (by decide) using 1 <;> norm_num [bit]

private theorem range_6 (j : ℕ) (lo : 4293≤j) (hi : j≤4324)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4293 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4294 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4295 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4296 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4297 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4298 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4299 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4300 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4301 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4302 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4303 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4304 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4305 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4306 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4307 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4308 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4309 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4310 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4311 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4312 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4313 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4314 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4315 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4316 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4317 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4318 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4319 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4320 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4321 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4322 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4323 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4324 (by decide) using 1 <;> norm_num [bit]

private theorem range_7 (j : ℕ) (lo : 4325≤j) (hi : j≤4356)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4325 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4326 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4327 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4328 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4329 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4330 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4331 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4332 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4333 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4334 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4335 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4336 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4337 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4338 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4339 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4340 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4341 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4342 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4343 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4344 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4345 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4346 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4347 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4348 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4349 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4350 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4351 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4352 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4353 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4354 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4355 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4356 (by decide) using 1 <;> norm_num [bit]

private theorem range_8 (j : ℕ) (lo : 4357≤j) (hi : j≤4388)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4357 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4358 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4359 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4360 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4361 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4362 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4363 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4364 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4365 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4366 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4367 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4368 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4369 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4370 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4371 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4372 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4373 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4374 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4375 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4376 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4377 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4378 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4379 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4380 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4381 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4382 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4383 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4384 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4385 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4386 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4387 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4388 (by decide) using 1 <;> norm_num [bit]

private theorem range_9 (j : ℕ) (lo : 4389≤j) (hi : j≤4420)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4389 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4390 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4391 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4392 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4393 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4394 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4395 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4396 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4397 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4398 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4399 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4400 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4401 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4402 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4403 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4404 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4405 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4406 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4407 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4408 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4409 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4410 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4411 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4412 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4413 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4414 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4415 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4416 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4417 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4418 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4419 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4420 (by decide) using 1 <;> norm_num [bit]

private theorem range_10 (j : ℕ) (lo : 4421≤j) (hi : j≤4452)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4421 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4422 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4423 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4424 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4425 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4426 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4427 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4428 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4429 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4430 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4431 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4432 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4433 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4434 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4435 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4436 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4437 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4438 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4439 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4440 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4441 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4442 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4443 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4444 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4445 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4446 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4447 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4448 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4449 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4450 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4451 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4452 (by decide) using 1 <;> norm_num [bit]

private theorem range_11 (j : ℕ) (lo : 4453≤j) (hi : j≤4484)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4453 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4454 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4455 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4456 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4457 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4458 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4459 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4460 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4461 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4462 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4463 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4464 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4465 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4466 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4467 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4468 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4469 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4470 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4471 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4472 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4473 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4474 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4475 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4476 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4477 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4478 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4479 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4480 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4481 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4482 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4483 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4484 (by decide) using 1 <;> norm_num [bit]

private theorem range_12 (j : ℕ) (lo : 4485≤j) (hi : j≤4516)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4485 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4486 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4487 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4488 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4489 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4490 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4491 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4492 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4493 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4494 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4495 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4496 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4497 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4498 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4499 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4500 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4501 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4502 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4503 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4504 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4505 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4506 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4507 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4508 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4509 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4510 using 1 <;> norm_num [bit]
  · convert branch_11_4511 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4512 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4513 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4514 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4515 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4516 (by decide) using 1 <;> norm_num [bit]

private theorem range_13 (j : ℕ) (lo : 4517≤j) (hi : j≤4548)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4517 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4518 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4519 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4520 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4521 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4522 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4523 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4524 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4525 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4526 using 1 <;> norm_num [bit]
  · convert branch_11_4527 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4528 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4529 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4530 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4531 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4532 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4533 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4534 using 1 <;> norm_num [bit]
  · convert branch_11_4535 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4536 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4537 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4538 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4539 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4540 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4541 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4542 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4543 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4544 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4545 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4546 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4547 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4548 (by decide) using 1 <;> norm_num [bit]

private theorem range_14 (j : ℕ) (lo : 4549≤j) (hi : j≤4580)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4549 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4550 using 1 <;> norm_num [bit]
  · convert branch_11_4551 using 1 <;> norm_num [bit]
  · convert branch_11_4552 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4553 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4554 using 1 <;> norm_num [bit]
  · convert branch_11_4555 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4556 using 1 <;> norm_num [bit]
  · convert branch_11_4557 using 1 <;> norm_num [bit]
  · convert branch_11_4558 using 1 <;> norm_num [bit]
  · convert branch_11_4559 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4560 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4561 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4562 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4563 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4564 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4565 using 1 <;> norm_num [bit]
  · convert branch_11_4566 using 1 <;> norm_num [bit]
  · convert branch_11_4567 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4568 using 1 <;> norm_num [bit]
  · convert branch_11_4569 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4570 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4571 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4572 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4573 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4574 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4575 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4576 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4577 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4578 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4579 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4580 (by decide) using 1 <;> norm_num [bit]

private theorem range_15 (j : ℕ) (lo : 4581≤j) (hi : j≤4612)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert branch_11_4581 using 1 <;> norm_num [bit]
  · convert branch_11_4582 using 1 <;> norm_num [bit]
  · convert branch_11_4583 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4584 using 1 <;> norm_num [bit]
  · convert branch_11_4585 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4586 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4587 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4588 using 1 <;> norm_num [bit]
  · convert branch_11_4589 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4590 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4591 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4592 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4593 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4594 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4595 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4596 (by decide) using 1 <;> norm_num [bit]
  · convert branch_11_4597 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4598 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4599 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4600 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4601 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4602 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4603 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4604 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4605 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4606 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4607 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4608 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4609 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4610 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4611 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4612 (by decide) using 1 <;> norm_num [bit]

private theorem range_16 (j : ℕ) (lo : 4613≤j) (hi : j≤4644)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4613 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4614 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4615 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4616 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4617 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4618 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4619 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4620 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4621 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4622 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4623 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4624 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4625 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4626 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4627 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4628 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4629 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4630 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4631 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4632 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4633 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4634 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4635 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4636 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4637 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4638 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4639 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4640 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4641 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4642 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4643 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4644 (by decide) using 1 <;> norm_num [bit]

private theorem range_17 (j : ℕ) (lo : 4645≤j) (hi : j≤4676)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4645 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4646 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4647 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4648 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4649 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4650 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4651 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4652 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4653 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4654 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4655 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4656 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4657 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4658 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4659 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4660 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4661 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4662 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4663 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4664 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4665 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4666 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4667 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4668 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4669 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4670 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4671 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4672 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4673 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4674 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4675 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4676 (by decide) using 1 <;> norm_num [bit]

private theorem range_18 (j : ℕ) (lo : 4677≤j) (hi : j≤4708)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4677 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4678 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4679 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4680 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4681 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4682 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4683 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4684 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4685 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4686 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4687 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4688 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4689 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4690 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4691 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4692 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4693 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4694 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4695 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4696 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4697 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4698 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4699 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4700 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4701 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4702 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4703 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4704 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4705 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4706 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4707 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4708 (by decide) using 1 <;> norm_num [bit]

private theorem range_19 (j : ℕ) (lo : 4709≤j) (hi : j≤4740)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4709 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4710 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4711 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4712 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4713 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4714 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4715 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4716 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4717 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4718 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4719 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4720 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4721 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4722 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4723 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4724 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4725 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4726 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4727 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4728 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4729 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4730 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4731 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4732 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4733 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4734 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4735 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4736 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4737 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4738 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4739 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4740 (by decide) using 1 <;> norm_num [bit]

private theorem range_20 (j : ℕ) (lo : 4741≤j) (hi : j≤4772)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4741 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4742 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4743 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4744 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4745 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4746 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4747 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4748 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4749 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4750 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4751 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4752 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4753 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4754 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4755 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4756 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4757 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4758 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4759 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4760 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4761 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4762 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4763 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4764 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4765 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4766 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4767 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4768 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4769 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4770 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4771 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4772 (by decide) using 1 <;> norm_num [bit]

private theorem range_21 (j : ℕ) (lo : 4773≤j) (hi : j≤4804)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4773 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4774 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4775 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4776 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4777 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4778 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4779 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4780 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4781 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4782 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4783 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4784 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4785 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4786 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4787 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4788 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4789 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4790 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4791 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4792 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4793 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4794 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4795 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4796 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4797 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4798 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4799 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4800 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4801 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4802 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4803 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4804 (by decide) using 1 <;> norm_num [bit]

private theorem range_22 (j : ℕ) (lo : 4805≤j) (hi : j≤4836)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4805 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4806 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4807 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4808 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4809 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4810 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4811 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4812 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4813 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4814 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4815 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4816 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4817 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4818 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4819 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4820 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4821 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4822 using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4823 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4824 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4825 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4826 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4827 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4828 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4829 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4830 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4831 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4832 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4833 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4834 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4835 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4836 (by decide) using 1 <;> norm_num [bit]

private theorem range_23 (j : ℕ) (lo : 4837≤j) (hi : j≤4868)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert branch_11_4837 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4838 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4839 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4840 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4841 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4842 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4843 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4844 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4845 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4846 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4847 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4848 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4849 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4850 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4851 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4852 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4853 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4854 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4855 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4856 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4857 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4858 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4859 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4860 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4861 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4862 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4863 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4864 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4865 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4866 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4867 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4868 (by decide) using 1 <;> norm_num [bit]

private theorem range_24 (j : ℕ) (lo : 4869≤j) (hi : j≤4900)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4869 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4870 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4871 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4872 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4873 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4874 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4875 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4876 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4877 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4878 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4879 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4880 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4881 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4882 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4883 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4884 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4885 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4886 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4887 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4888 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4889 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4890 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4891 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4892 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4893 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4894 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4895 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4896 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4897 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4898 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4899 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4900 (by decide) using 1 <;> norm_num [bit]

private theorem range_25 (j : ℕ) (lo : 4901≤j) (hi : j≤4932)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4901 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4902 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4903 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4904 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4905 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4906 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4907 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4908 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4909 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4910 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4911 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4912 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4913 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4914 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4915 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4916 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4917 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4918 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4919 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4920 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4921 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4922 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4923 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4924 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4925 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4926 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4927 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4928 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4929 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4930 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4931 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4932 (by decide) using 1 <;> norm_num [bit]

private theorem range_26 (j : ℕ) (lo : 4933≤j) (hi : j≤4964)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4933 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4934 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4935 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4936 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4937 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4938 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4939 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4940 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4941 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4942 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4943 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_4944 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4945 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4946 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4947 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4948 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4949 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4950 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4951 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4952 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4953 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4954 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4955 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4956 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4957 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4958 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4959 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4960 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4961 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4962 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4963 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4964 (by decide) using 1 <;> norm_num [bit]

private theorem range_27 (j : ℕ) (lo : 4965≤j) (hi : j≤4996)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4965 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4966 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4967 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4968 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4969 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4970 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4971 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4972 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4973 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4974 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4975 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4976 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4977 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4978 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4979 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4980 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4981 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4982 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4983 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4984 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4985 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4986 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4987 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4988 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4989 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4990 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4991 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4992 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4993 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4994 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4995 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4996 (by decide) using 1 <;> norm_num [bit]

private theorem range_28 (j : ℕ) (lo : 4997≤j) (hi : j≤5028)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 4997 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4998 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 4999 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5000 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5001 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5002 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5003 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5004 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5005 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5006 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5007 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5008 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5009 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5010 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5011 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5012 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5013 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5014 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5015 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5016 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5017 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5018 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5019 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5020 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5021 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5022 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5023 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5024 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5025 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5026 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5027 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5028 (by decide) using 1 <;> norm_num [bit]

private theorem range_29 (j : ℕ) (lo : 5029≤j) (hi : j≤5060)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 5029 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5030 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5031 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5032 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5033 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5034 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5035 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5036 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5037 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5038 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5039 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5040 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5041 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5042 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5043 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5044 (by decide) using 1 <;> norm_num [bit]
  · convert fixed_cell_11_5045 using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5046 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5047 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5048 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5049 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5050 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5051 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5052 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5053 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5054 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5055 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5056 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5057 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5058 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5059 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5060 (by decide) using 1 <;> norm_num [bit]

private theorem range_30 (j : ℕ) (lo : 5061≤j) (hi : j≤5092)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 5061 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5062 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5063 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5064 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5065 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5066 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5067 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5068 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5069 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5070 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5071 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5072 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5073 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5074 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5075 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5076 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5077 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5078 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5079 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5080 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5081 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5082 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5083 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5084 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5085 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5086 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5087 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5088 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5089 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5090 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5091 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5092 (by decide) using 1 <;> norm_num [bit]

private theorem range_31 (j : ℕ) (lo : 5093≤j) (hi : j≤5122)
    (c1 : j≠4101) (c2 : j≠4105) (c3 : j≠4113) (c4 : j≠4129) :
    EndpointCellBound 11 ((j:ℚ)/2048) ((10245-(j:ℚ))/2048) := by
  interval_cases j
  · convert CellTransport.word_cell_bound 11 5093 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5094 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5095 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5096 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5097 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5098 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5099 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5100 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5101 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5102 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5103 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5104 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5105 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5106 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5107 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5108 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5109 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5110 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5111 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5112 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5113 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5114 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5115 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5116 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5117 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5118 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5119 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5120 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5121 (by decide) using 1 <;> norm_num [bit]
  · convert CellTransport.word_cell_bound 11 5122 (by decide) using 1 <;> norm_num [bit]

theorem verified_endpoint_cells : EndpointIndexedChecks := by
  intro j lo hi c1 c2 c3 c4
  by_cases h32 : j≤4612
  · by_cases h16 : j≤4356
    · by_cases h8 : j≤4228
      · by_cases h4 : j≤4164
        · by_cases h2 : j≤4132
          · exact range_0 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_1 j (by omega) (by omega) c1 c2 c3 c4
        · by_cases h2 : j≤4196
          · exact range_2 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_3 j (by omega) (by omega) c1 c2 c3 c4
      · by_cases h4 : j≤4292
        · by_cases h2 : j≤4260
          · exact range_4 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_5 j (by omega) (by omega) c1 c2 c3 c4
        · by_cases h2 : j≤4324
          · exact range_6 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_7 j (by omega) (by omega) c1 c2 c3 c4
    · by_cases h8 : j≤4484
      · by_cases h4 : j≤4420
        · by_cases h2 : j≤4388
          · exact range_8 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_9 j (by omega) (by omega) c1 c2 c3 c4
        · by_cases h2 : j≤4452
          · exact range_10 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_11 j (by omega) (by omega) c1 c2 c3 c4
      · by_cases h4 : j≤4548
        · by_cases h2 : j≤4516
          · exact range_12 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_13 j (by omega) (by omega) c1 c2 c3 c4
        · by_cases h2 : j≤4580
          · exact range_14 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_15 j (by omega) (by omega) c1 c2 c3 c4
  · by_cases h16 : j≤4868
    · by_cases h8 : j≤4740
      · by_cases h4 : j≤4676
        · by_cases h2 : j≤4644
          · exact range_16 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_17 j (by omega) (by omega) c1 c2 c3 c4
        · by_cases h2 : j≤4708
          · exact range_18 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_19 j (by omega) (by omega) c1 c2 c3 c4
      · by_cases h4 : j≤4804
        · by_cases h2 : j≤4772
          · exact range_20 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_21 j (by omega) (by omega) c1 c2 c3 c4
        · by_cases h2 : j≤4836
          · exact range_22 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_23 j (by omega) (by omega) c1 c2 c3 c4
    · by_cases h8 : j≤4996
      · by_cases h4 : j≤4932
        · by_cases h2 : j≤4900
          · exact range_24 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_25 j (by omega) (by omega) c1 c2 c3 c4
        · by_cases h2 : j≤4964
          · exact range_26 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_27 j (by omega) (by omega) c1 c2 c3 c4
      · by_cases h4 : j≤5060
        · by_cases h2 : j≤5028
          · exact range_28 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_29 j (by omega) (by omega) c1 c2 c3 c4
        · by_cases h2 : j≤5092
          · exact range_30 j (by omega) (by omega) c1 c2 c3 c4
          · exact range_31 j (by omega) (by omega) c1 c2 c3 c4

#print axioms verified_endpoint_cells

end
end FusibleNumber.TheoremC.HeightBridge.EB
