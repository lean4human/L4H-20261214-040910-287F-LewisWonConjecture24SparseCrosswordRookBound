-- trureturing-ref: 1a79b59307c88c8355c1a3b87c60860b145f766b
import Target
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

open D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
open D5.S3.Combinatorics.CrosswordRookCounts

private theorem lewisWonRookCount_eq {n : ℕ} (white : Finset (LewisWonCrosswordCell n)) :
    lewisWonRookCount white = rookCount white := rfl

private theorem lewisWonBlackCount_eq {n : ℕ} (white : Finset (LewisWonCrosswordCell n)) :
    lewisWonBlackCount white = blackCount white := by
  first
  | rfl
  | simp [lewisWonBlackCount, blackCount, Finset.card_sdiff, Finset.subset_univ,
      Fintype.card_prod, pow_two]

private theorem lewisWonScale_eq (n k : ℕ) : lewisWonScale n k = centeredScale n k := by
  first
  | rfl
  | simp [lewisWonScale, centeredScale, div_pow, mul_comm, mul_left_comm, mul_assoc]

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨_, _, sparse, _, witness⟩ :=
    D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.result
  constructor
  · intro K hK
    simpa only [lewisWonBlackCount_eq, lewisWonRookCount_eq, lewisWonScale_eq] using
      (sparse K hK).1
  · obtain ⟨K, G, _, hK, _, black, limit⟩ := witness
    exact ⟨K, G, hK, by simpa only [lewisWonBlackCount_eq] using black,
      by simpa only [lewisWonRookCount_eq, lewisWonScale_eq] using limit⟩
