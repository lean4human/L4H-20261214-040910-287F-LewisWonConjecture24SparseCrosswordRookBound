import Mathlib

open Filter Asymptotics
open scoped Topology

abbrev LewisWonCrosswordCell (n : ℕ) := Fin n × Fin n

def lewisWonSameAcross {n : ℕ} (white : Finset (LewisWonCrosswordCell n))
    (a b : LewisWonCrosswordCell n) : Prop :=
  a.1 = b.1 ∧ ∀ j : Fin n, min a.2 b.2 ≤ j → j ≤ max a.2 b.2 → (a.1, j) ∈ white

def lewisWonSameDown {n : ℕ} (white : Finset (LewisWonCrosswordCell n))
    (a b : LewisWonCrosswordCell n) : Prop :=
  a.2 = b.2 ∧ ∀ i : Fin n, min a.1 b.1 ≤ i → i ≤ max a.1 b.1 → (i, a.2) ∈ white

def lewisWonCompletePlacement {n : ℕ} (white rooks : Finset (LewisWonCrosswordCell n)) : Prop :=
  rooks ⊆ white ∧
    (∀ a ∈ rooks, ∀ b ∈ rooks, a ≠ b →
      ¬ lewisWonSameAcross white a b ∧ ¬ lewisWonSameDown white a b) ∧
    ∀ a ∈ white,
      (∃ b ∈ rooks, lewisWonSameAcross white a b) ∧ (∃ b ∈ rooks, lewisWonSameDown white a b)

open Classical in
noncomputable def lewisWonRookCount {n : ℕ} (white : Finset (LewisWonCrosswordCell n)) : ℕ :=
  (white.powerset.filter (fun rooks => lewisWonCompletePlacement white rooks)).card

def lewisWonBlackCount {n : ℕ} (white : Finset (LewisWonCrosswordCell n)) : ℕ :=
  n * n - white.card

noncomputable def lewisWonScale (n k : ℕ) : ℝ :=
  ((n : ℝ) / 2) ^ (4 * k) * (Nat.factorial (n - 3 * k) : ℝ)

def wishpool_target_prop : Prop :=
  (∀ K : ℕ → ℕ, (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ)) →
    ∀ᶠ n in atTop, ∀ white : Finset (LewisWonCrosswordCell n),
      lewisWonBlackCount white = K n → (lewisWonRookCount white : ℝ) ≤ lewisWonScale n (K n)) ∧
  (∃ (K : ℕ → ℕ) (G : (n : ℕ) → Finset (LewisWonCrosswordCell n)),
    (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ)) ∧
    (∀ n, lewisWonBlackCount (G n) = K n) ∧
    Tendsto (fun n => (lewisWonRookCount (G n) : ℝ) / lewisWonScale n (K n)) atTop (𝓝 1))
