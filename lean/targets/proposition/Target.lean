import Mathlib

def wishpool_target_prop : Prop := (
  ∀ (n : ℕ), 0 < n →
    let Phase := (Fin n → ℝ) × (Fin n → ℝ)
    let momentumMap : Phase → (Fin n → ℝ) := fun z k =>
      -- Zero-based indices for the companion coordinates.
      let w : ℕ → ℝ := fun j => if h : j < n then z.1 ⟨j, h⟩ else 0
      let companion : Fin n → Fin n → ℝ := fun i j =>
        if j.val = 0 then -z.1 i
        else if j.val = i.val + 1 then 1 else 0
      let cometric : Fin n → Fin n → ℝ := fun i j =>
        let s := i.val + j.val + 1
        if s < n then 0 else if s = n then 1 else w (s - n - 1)
      -- A₀ = Id and Aₖ₊₁ = M Aₖ + wₖ₊₁ Id in the paper's indexing.
      let adjugateCoeff : ℕ → Fin n → Fin n → ℝ := fun r =>
        Nat.rec (motive := fun _ => Fin n → Fin n → ℝ)
          (fun i j : Fin n => if i = j then (1 : ℝ) else 0)
          (fun s prev i j =>
            (Finset.sum Finset.univ (fun l : Fin n => companion i l * prev l j)) +
              (if i = j then w s else 0))
          r
      let dualApplied : Fin n → ℝ := fun i =>
        Finset.sum Finset.univ (fun j : Fin n => adjugateCoeff k.val j i * z.2 j)
      (1 / 2 : ℝ) *
        Finset.sum Finset.univ (fun i : Fin n =>
          Finset.sum Finset.univ (fun j : Fin n =>
            cometric i j * dualApplied i * z.2 j))
    ∀ (a : Fin n → ℝ) (x : Phase),
      momentumMap x = a →
        ¬ IsCompact (connectedComponentIn {y : Phase | momentumMap y = a} x)
)
