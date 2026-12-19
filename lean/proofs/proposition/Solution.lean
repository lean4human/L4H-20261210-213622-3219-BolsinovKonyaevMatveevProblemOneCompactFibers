import Target

private def wExt3219 {n : ℕ} (w : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then w ⟨j, h⟩ else 0

private def comp3219 {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if j.val = 0 then -w i
  else if j.val = i.val + 1 then 1 else 0

private def g3219 {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  let s := i.val + j.val + 1
  if s < n then 0 else if s = n then 1 else wExt3219 w (s - n - 1)

private def adj3219 {n : ℕ} (w : Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0 => fun i j => if i = j then (1 : ℝ) else 0
  | s + 1 => fun i j =>
      (Finset.sum Finset.univ (fun l : Fin n => comp3219 w i l * adj3219 w s l j)) +
        (if i = j then wExt3219 w s else 0)

private lemma adj3219_comm {n : ℕ} (w : Fin n → ℝ) (r : ℕ) :
    ∀ i j : Fin n,
      Finset.sum Finset.univ (fun l : Fin n => adj3219 w r i l * comp3219 w l j) =
      Finset.sum Finset.univ (fun l : Fin n => comp3219 w i l * adj3219 w r l j) := by
  induction r with
  | zero =>
    intro i j
    simp [adj3219]
  | succ s ih =>
    intro i j
    have hL : Finset.sum Finset.univ (fun l : Fin n => adj3219 w (s + 1) i l * comp3219 w l j) =
        Finset.sum Finset.univ (fun m : Fin n =>
          comp3219 w i m * Finset.sum Finset.univ (fun l : Fin n => adj3219 w s m l * comp3219 w l j)) +
        wExt3219 w s * comp3219 w i j := by
      simp only [adj3219, add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hR : Finset.sum Finset.univ (fun l : Fin n => comp3219 w i l * adj3219 w (s + 1) l j) =
        Finset.sum Finset.univ (fun m : Fin n =>
          comp3219 w i m * Finset.sum Finset.univ (fun l : Fin n => comp3219 w m l * adj3219 w s l j)) +
        wExt3219 w s * comp3219 w i j := by
      simp only [adj3219, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      ring
    rw [hL, hR]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ih m j]

private lemma adj3219_row0 {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) (j : Fin n) :
    adj3219 w k ⟨0, hn⟩ j = if j.val = k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [adj3219]
    by_cases hj : j.val = 0
    · have hjeq : (⟨0, hn⟩ : Fin n) = j := Fin.ext hj.symm
      simp [hjeq, hj]
    · have hjne : (⟨0, hn⟩ : Fin n) ≠ j := fun h => hj (congrArg Fin.val h).symm
      simp [hjne, hj]
  | succ s ih =>
    have hs : s < n := by omega
    have hstep : adj3219 w (s + 1) ⟨0, hn⟩ j =
        Finset.sum Finset.univ (fun l : Fin n => adj3219 w s ⟨0, hn⟩ l * comp3219 w l j) +
          (if (⟨0, hn⟩ : Fin n) = j then wExt3219 w s else 0) := by
      simp only [adj3219, ← adj3219_comm]
    rw [hstep]
    have hsum : Finset.sum Finset.univ (fun l : Fin n => adj3219 w s ⟨0, hn⟩ l * comp3219 w l j) =
        comp3219 w ⟨s, hs⟩ j := by
      trans Finset.sum Finset.univ (fun l : Fin n => if l = ⟨s, hs⟩ then comp3219 w l j else 0)
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [ih (by omega) l]
        by_cases hl : l = ⟨s, hs⟩
        · subst hl; simp
        · have hlv : l.val ≠ s := fun h => hl (Fin.ext h)
          simp [hl, hlv]
      · simp
    rw [hsum]
    unfold comp3219 wExt3219
    by_cases hj0 : j.val = 0
    · have hjeq : (⟨0, hn⟩ : Fin n) = j := Fin.ext hj0.symm
      have hjne : j.val ≠ s + 1 := by omega
      simp [hj0, hjeq, hs, hjne]
    · have hjne : (⟨0, hn⟩ : Fin n) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
      simp [hj0, hjne]

private lemma adj3219_n_eq_zero {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (i j : Fin n) :
    adj3219 w n i j = 0 := by
  have hmain : ∀ (iv : ℕ) (hiv : iv < n) (j : Fin n), adj3219 w n ⟨iv, hiv⟩ j = 0 := by
    intro iv
    induction iv with
    | zero =>
      intro hiv j
      rw [adj3219_row0 hn w n le_rfl j]
      have : j.val ≠ n := ne_of_lt j.isLt
      simp [this]
    | succ m ih =>
      intro hiv j
      have hm : m < n := by omega
      have hcomm := adj3219_comm w n ⟨m, hm⟩ j
      have hL : Finset.sum Finset.univ (fun l : Fin n => adj3219 w n ⟨m, hm⟩ l * comp3219 w l j) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [ih hm l, zero_mul]
      have hR : Finset.sum Finset.univ (fun l : Fin n => comp3219 w ⟨m, hm⟩ l * adj3219 w n l j) =
          -w ⟨m, hm⟩ * adj3219 w n ⟨0, hn⟩ j + adj3219 w n ⟨m + 1, hiv⟩ j := by
        have hsplit : ∀ l : Fin n,
            comp3219 w ⟨m, hm⟩ l * adj3219 w n l j =
              (if l = ⟨0, hn⟩ then -w ⟨m, hm⟩ * adj3219 w n l j else 0) +
              (if l = ⟨m + 1, hiv⟩ then adj3219 w n l j else 0) := by
          intro l
          unfold comp3219
          by_cases hl0 : l.val = 0
          · have hle : l = ⟨0, hn⟩ := Fin.ext hl0
            have hlne : l ≠ ⟨m + 1, hiv⟩ := fun h => by have := congrArg Fin.val h; simp [hl0] at this
            simp [hl0, hle, hlne]
          · have hlne0 : l ≠ ⟨0, hn⟩ := fun h => hl0 (congrArg Fin.val h)
            by_cases hlm : l.val = m + 1
            · have hle : l = ⟨m + 1, hiv⟩ := Fin.ext hlm
              simp [hl0, hlne0, hlm, hle]
            · have hlne : l ≠ ⟨m + 1, hiv⟩ := fun h => hlm (congrArg Fin.val h)
              simp [hl0, hlne0, hlm, hlne]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        simp
      rw [hL, hR] at hcomm
      have h0 : adj3219 w n ⟨0, hn⟩ j = 0 := by
        rw [adj3219_row0 hn w n le_rfl j]
        simp [ne_of_lt j.isLt]
      rw [h0, mul_zero, zero_add] at hcomm
      exact hcomm.symm
  exact hmain i.val i.isLt j

private noncomputable def B3219 {n : ℕ} (w : Fin n → ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | j + 1 => Polynomial.X * B3219 w j + Polynomial.C (wExt3219 w j)

private noncomputable def P3219 {n : ℕ} (w : Fin n → ℝ) : Polynomial ℝ :=
  B3219 w n

private lemma B3219_monic_and_deg {n : ℕ} (w : Fin n → ℝ) (j : ℕ) :
    (B3219 w j).Monic ∧ (B3219 w j).natDegree = j := by
  induction j with
  | zero => exact ⟨Polynomial.monic_one, by simp [B3219]⟩
  | succ k ih =>
    unfold B3219
    have h1 : (Polynomial.X * B3219 w k).Monic := Polynomial.monic_X.mul ih.1
    have hdeg1 : (Polynomial.X * B3219 w k).natDegree = k + 1 := by
      rw [Polynomial.natDegree_X_mul ih.1.ne_zero, ih.2]
    have hlt_deg : (Polynomial.C (wExt3219 w k)).degree < (Polynomial.X * B3219 w k).degree := by
      rw [Polynomial.degree_eq_natDegree h1.ne_zero, hdeg1]
      calc (Polynomial.C (wExt3219 w k)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
        _ < ((k + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.succ_pos k)
    have hlt_nd : (Polynomial.C (wExt3219 w k)).natDegree < (Polynomial.X * B3219 w k).natDegree := by
      rw [Polynomial.natDegree_C, hdeg1]; omega
    exact ⟨h1.add_of_left hlt_deg, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_nd, hdeg1]⟩

private lemma B3219_monic {n : ℕ} (w : Fin n → ℝ) (j : ℕ) : (B3219 w j).Monic :=
  (B3219_monic_and_deg w j).1

private lemma B3219_natDegree {n : ℕ} (w : Fin n → ℝ) (j : ℕ) : (B3219 w j).natDegree = j :=
  (B3219_monic_and_deg w j).2

private lemma B3219_coeff {n : ℕ} (w : Fin n → ℝ) (j r : ℕ) :
    (B3219 w j).coeff r =
      if j < r then 0 else if r = j then 1 else wExt3219 w (j - 1 - r) := by
  induction j generalizing r with
  | zero =>
    unfold B3219
    cases r with
    | zero => simp
    | succ m => simp [Polynomial.coeff_one]
  | succ k ih =>
    unfold B3219
    rw [Polynomial.coeff_add, Polynomial.coeff_C]
    cases r with
    | zero =>
      simp [Polynomial.coeff_X_mul_zero]
    | succ m =>
      rw [Polynomial.coeff_X_mul]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
      rw [ih m]
      by_cases h1 : k < m
      · have h1' : k + 1 < m + 1 := by omega
        simp [h1, h1']
      · have h1' : ¬ (k + 1 < m + 1) := by omega
        by_cases h2 : m = k
        · have h2' : m + 1 = k + 1 := by omega
          simp [h1, h1', h2, h2']
        · have h2' : m + 1 ≠ k + 1 := by omega
          have hsub : k - 1 - m = k + 1 - 1 - (m + 1) := by omega
          simp [h1, h1', h2, h2', hsub]

private lemma B3219_eq_sum_g {n : ℕ} (w : Fin n → ℝ) (j : Fin n) :
    B3219 w j.val = Finset.sum Finset.univ (fun k : Fin n =>
      Polynomial.C (g3219 w k j) * Polynomial.X ^ (n - 1 - k.val)) := by
  ext r
  rw [B3219_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hr : r < n
  · have hsum : Finset.sum Finset.univ (fun k : Fin n =>
        g3219 w k j * (if r = n - 1 - k.val then (1 : ℝ) else 0)) =
        g3219 w ⟨n - 1 - r, by omega⟩ j := by
      trans Finset.sum Finset.univ (fun k : Fin n =>
        if k = ⟨n - 1 - r, by omega⟩ then g3219 w k j else 0)
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hklt := k.isLt
        have hnr : n - 1 - r < n := by omega
        by_cases hk : k = ⟨n - 1 - r, hnr⟩
        · subst hk
          have heq : r = n - 1 - (n - 1 - r) := by omega
          simp only [← heq, ↓reduceIte, mul_one]
        · have hne : r ≠ n - 1 - k.val := by
            intro h; apply hk; exact Fin.ext (by dsimp; omega)
          simp only [hk, hne, ↓reduceIte, mul_zero]
      · simp
    rw [hsum]
    unfold g3219
    dsimp only
    by_cases h1 : j.val < r
    · have hs : (n - 1 - r) + j.val + 1 < n := by omega
      simp only [h1, hs, ↓reduceIte]
    · have hs1 : ¬ ((n - 1 - r) + j.val + 1 < n) := by omega
      by_cases h2 : r = j.val
      · have hs2 : (n - 1 - r) + j.val + 1 = n := by omega
        simp only [h1, hs1, hs2, ↓reduceIte]
        simp [h2]
      · have hs2 : (n - 1 - r) + j.val + 1 ≠ n := by omega
        have hsub : j.val - 1 - r = (n - 1 - r) + j.val + 1 - n - 1 := by omega
        simp only [h1, hs1, h2, hs2, ↓reduceIte, hsub]
  · have hjlt := j.isLt
    have h1 : j.val < r := by omega
    simp only [h1, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have : r ≠ n - 1 - k.val := by omega
    simp [this]

private noncomputable def R3219 {n : ℕ} (w : Fin n → ℝ) (l j : Fin n) : Polynomial ℝ :=
  Finset.sum Finset.univ (fun k : Fin n =>
    Polynomial.C (Finset.sum Finset.univ (fun m : Fin n => adj3219 w k.val l m * g3219 w m j)) *
      Polynomial.X ^ (n - 1 - k.val))

private lemma R3219_zero {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (j : Fin n) :
    R3219 w ⟨0, hn⟩ j = B3219 w j.val := by
  rw [B3219_eq_sum_g]
  unfold R3219
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  trans Finset.sum Finset.univ (fun m : Fin n => if m = k then g3219 w m j else 0)
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [adj3219_row0 hn w k.val (le_of_lt k.isLt) m]
    by_cases hm : m = k
    · subst hm; simp
    · have hmv : m.val ≠ k.val := fun h => hm (Fin.ext h)
      simp [hm, hmv]
  · simp

private lemma R3219_step {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (l : ℕ) (hl : l + 1 < n) (j : Fin n) :
    R3219 w ⟨l + 1, hl⟩ j =
      Polynomial.X * R3219 w ⟨l, by omega⟩ j +
      Polynomial.C (w ⟨l, by omega⟩) * R3219 w ⟨0, hn⟩ j -
      P3219 w * Polynomial.C (g3219 w ⟨l, by omega⟩ j) := by
  have hl' : l < n := by omega
  have hMR : ∀ k : Fin n,
      -w ⟨l, hl'⟩ * (Finset.sum Finset.univ (fun m : Fin n => adj3219 w k.val ⟨0, hn⟩ m * g3219 w m j)) +
      (Finset.sum Finset.univ (fun m : Fin n => adj3219 w k.val ⟨l + 1, hl⟩ m * g3219 w m j)) =
      (Finset.sum Finset.univ (fun m : Fin n => adj3219 w (k.val + 1) ⟨l, hl'⟩ m * g3219 w m j)) -
        wExt3219 w k.val * g3219 w ⟨l, hl'⟩ j := by
    intro k
    have hcomp : ∀ m : Fin n,
        Finset.sum Finset.univ (fun r : Fin n => comp3219 w ⟨l, hl'⟩ r * adj3219 w k.val r m) =
        -w ⟨l, hl'⟩ * adj3219 w k.val ⟨0, hn⟩ m + adj3219 w k.val ⟨l + 1, hl⟩ m := by
      intro m
      have hsplit : ∀ r : Fin n,
          comp3219 w ⟨l, hl'⟩ r * adj3219 w k.val r m =
            (if r = ⟨0, hn⟩ then -w ⟨l, hl'⟩ * adj3219 w k.val r m else 0) +
            (if r = ⟨l + 1, hl⟩ then adj3219 w k.val r m else 0) := by
        intro r
        unfold comp3219
        by_cases hr0 : r.val = 0
        · have hre : r = ⟨0, hn⟩ := Fin.ext hr0
          have hrne : r ≠ ⟨l + 1, hl⟩ := fun h => by have := congrArg Fin.val h; simp [hr0] at this
          simp [hr0, hre, hrne]
        · have hrne0 : r ≠ ⟨0, hn⟩ := fun h => hr0 (congrArg Fin.val h)
          by_cases hrl : r.val = l + 1
          · have hre : r = ⟨l + 1, hl⟩ := Fin.ext hrl
            simp [hr0, hrne0, hrl, hre]
          · have hrne : r ≠ ⟨l + 1, hl⟩ := fun h => hrl (congrArg Fin.val h)
            simp [hr0, hrne0, hrl, hrne]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp
    have hsum : Finset.sum Finset.univ (fun m : Fin n => adj3219 w (k.val + 1) ⟨l, hl'⟩ m * g3219 w m j) =
        Finset.sum Finset.univ (fun m : Fin n =>
          (-w ⟨l, hl'⟩ * adj3219 w k.val ⟨0, hn⟩ m + adj3219 w k.val ⟨l + 1, hl⟩ m) * g3219 w m j) +
        wExt3219 w k.val * g3219 w ⟨l, hl'⟩ j := by
      simp only [adj3219, hcomp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum, add_sub_cancel_right]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hP : P3219 w = Polynomial.X ^ n +
      Finset.sum Finset.univ (fun k : Fin n => Polynomial.C (wExt3219 w k.val) * Polynomial.X ^ (n - 1 - k.val)) := by
    ext r
    unfold P3219
    rw [B3219_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hr : r < n
    · have hsum : Finset.sum Finset.univ (fun k : Fin n =>
          wExt3219 w k.val * (if r = n - 1 - k.val then (1 : ℝ) else 0)) =
          wExt3219 w (n - 1 - r) := by
        trans Finset.sum Finset.univ (fun k : Fin n =>
          if k = ⟨n - 1 - r, by omega⟩ then wExt3219 w k.val else 0)
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hklt := k.isLt
          have hnr : n - 1 - r < n := by omega
          by_cases hk : k = ⟨n - 1 - r, hnr⟩
          · subst hk
            have heq : r = n - 1 - (n - 1 - r) := by omega
            simp only [← heq, ↓reduceIte, mul_one]
          · have hne : r ≠ n - 1 - k.val := by intro h; apply hk; exact Fin.ext (by dsimp; omega)
            simp only [hk, hne, ↓reduceIte, mul_zero]
        · simp
      rw [hsum]
      have h1 : ¬ (n < r) := by omega
      have h2 : r ≠ n := by omega
      simp [h1, h2]
    · by_cases hrn : r = n
      · rw [hrn]
        have hsum : Finset.sum Finset.univ (fun k : Fin n =>
            wExt3219 w k.val * (if n = n - 1 - k.val then (1 : ℝ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have : n ≠ n - 1 - k.val := by omega
          simp [this]
        rw [hsum]
        simp
      · have h1 : n < r := by omega
        have hsum : Finset.sum Finset.univ (fun k : Fin n =>
            wExt3219 w k.val * (if r = n - 1 - k.val then (1 : ℝ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have : r ≠ n - 1 - k.val := by omega
          simp [this]
        rw [hsum]
        simp [h1, hrn]
  have hshift : Polynomial.X * R3219 w ⟨l, hl'⟩ j -
      Polynomial.X ^ n * Polynomial.C (g3219 w ⟨l, hl'⟩ j) =
      Finset.sum Finset.univ (fun k : Fin n =>
        Polynomial.C (Finset.sum Finset.univ (fun m : Fin n =>
          adj3219 w (k.val + 1) ⟨l, hl'⟩ m * g3219 w m j)) *
          Polynomial.X ^ (n - 1 - k.val)) := by
    ext r
    unfold R3219
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    cases r with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero]
      have hL : (if (0 : ℕ) = n then (1 : ℝ) else 0) * g3219 w ⟨l, hl'⟩ j = 0 := by
        have : (0 : ℕ) ≠ n := by omega
        simp [this]
      have hR : Finset.sum Finset.univ (fun k : Fin n =>
          (Finset.sum Finset.univ (fun m : Fin n => adj3219 w (k.val + 1) ⟨l, hl'⟩ m * g3219 w m j)) *
            (if (0 : ℕ) = n - 1 - k.val then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hklt := k.isLt
        by_cases hk : 0 = n - 1 - k.val
        · have hkv : k.val + 1 = n := by omega
          rw [hkv]
          have h0 : Finset.sum Finset.univ (fun m : Fin n => adj3219 w n ⟨l, hl'⟩ m * g3219 w m j) = 0 :=
            Finset.sum_eq_zero fun m _ => by rw [adj3219_n_eq_zero hn, zero_mul]
          rw [h0, zero_mul]
        · simp [hk]
      rw [hL, hR, sub_zero]
    | succ m =>
      rw [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hmn : m + 1 < n
      · have hL1 : Finset.sum Finset.univ (fun k : Fin n =>
            (Finset.sum Finset.univ (fun r' : Fin n => adj3219 w k.val ⟨l, hl'⟩ r' * g3219 w r' j)) *
              (if m = n - 1 - k.val then (1 : ℝ) else 0)) =
            Finset.sum Finset.univ (fun r' : Fin n => adj3219 w (n - 1 - m) ⟨l, hl'⟩ r' * g3219 w r' j) := by
          trans Finset.sum Finset.univ (fun k : Fin n =>
            if k = ⟨n - 1 - m, by omega⟩ then
              Finset.sum Finset.univ (fun r' : Fin n => adj3219 w k.val ⟨l, hl'⟩ r' * g3219 w r' j)
            else 0)
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hklt := k.isLt
            have hnm : n - 1 - m < n := by omega
            by_cases hk : k = ⟨n - 1 - m, hnm⟩
            · subst hk
              have heq : m = n - 1 - (n - 1 - m) := by omega
              simp only [← heq, ↓reduceIte, mul_one]
            · have hne : m ≠ n - 1 - k.val := by intro h; apply hk; exact Fin.ext (by dsimp; omega)
              simp only [hk, hne, ↓reduceIte, mul_zero]
          · simp
        have hR1 : Finset.sum Finset.univ (fun k : Fin n =>
            (Finset.sum Finset.univ (fun r' : Fin n => adj3219 w (k.val + 1) ⟨l, hl'⟩ r' * g3219 w r' j)) *
              (if m + 1 = n - 1 - k.val then (1 : ℝ) else 0)) =
            Finset.sum Finset.univ (fun r' : Fin n => adj3219 w (n - 1 - m) ⟨l, hl'⟩ r' * g3219 w r' j) := by
          trans Finset.sum Finset.univ (fun k : Fin n =>
            if k = ⟨n - 2 - m, by omega⟩ then
              Finset.sum Finset.univ (fun r' : Fin n => adj3219 w (k.val + 1) ⟨l, hl'⟩ r' * g3219 w r' j)
            else 0)
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hklt := k.isLt
            have hnm2 : n - 2 - m < n := by omega
            by_cases hk : k = ⟨n - 2 - m, hnm2⟩
            · subst hk
              have heq : m + 1 = n - 1 - (n - 2 - m) := by omega
              simp only [↓reduceIte, heq, mul_one]
            · have hne : m + 1 ≠ n - 1 - k.val := by intro h; apply hk; exact Fin.ext (by dsimp; omega)
              simp only [hk, hne, ↓reduceIte, mul_zero]
          · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have : n - 2 - m + 1 = n - 1 - m := by omega
            rw [this]
        have hne : m + 1 ≠ n := by omega
        rw [hL1, hR1]
        simp [hne]
      · by_cases hmeq : m + 1 = n
        · have hm0 : m = n - 1 := by omega
          have hL1 : Finset.sum Finset.univ (fun k : Fin n =>
              (Finset.sum Finset.univ (fun r' : Fin n => adj3219 w k.val ⟨l, hl'⟩ r' * g3219 w r' j)) *
                (if m = n - 1 - k.val then (1 : ℝ) else 0)) = g3219 w ⟨l, hl'⟩ j := by
            trans Finset.sum Finset.univ (fun k : Fin n =>
              if k = ⟨0, hn⟩ then g3219 w ⟨l, hl'⟩ j else 0)
            · refine Finset.sum_congr rfl fun k _ => ?_
              have hklt := k.isLt
              by_cases hk : k = ⟨0, hn⟩
              · subst hk; simp [hm0, adj3219]
              · have hne : m ≠ n - 1 - k.val := by
                  intro h; apply hk; exact Fin.ext (by dsimp; omega)
                simp only [hk, hne, ↓reduceIte, mul_zero]
            · simp
          have hR1 : Finset.sum Finset.univ (fun k : Fin n =>
              (Finset.sum Finset.univ (fun r' : Fin n => adj3219 w (k.val + 1) ⟨l, hl'⟩ r' * g3219 w r' j)) *
                (if m + 1 = n - 1 - k.val then (1 : ℝ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have : m + 1 ≠ n - 1 - k.val := by omega
            simp [this]
          rw [hL1, hR1]
          simp [hmeq]
        · have hL1 : Finset.sum Finset.univ (fun k : Fin n =>
              (Finset.sum Finset.univ (fun r' : Fin n => adj3219 w k.val ⟨l, hl'⟩ r' * g3219 w r' j)) *
                (if m = n - 1 - k.val then (1 : ℝ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have : m ≠ n - 1 - k.val := by omega
            simp [this]
          have hR1 : Finset.sum Finset.univ (fun k : Fin n =>
              (Finset.sum Finset.univ (fun r' : Fin n => adj3219 w (k.val + 1) ⟨l, hl'⟩ r' * g3219 w r' j)) *
                (if m + 1 = n - 1 - k.val then (1 : ℝ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have : m + 1 ≠ n - 1 - k.val := by omega
            simp [this]
          rw [hL1, hR1]
          simp [hmeq]
  have hcomb : -Polynomial.C (w ⟨l, hl'⟩) * R3219 w ⟨0, hn⟩ j + R3219 w ⟨l + 1, hl⟩ j =
      (Polynomial.X * R3219 w ⟨l, hl'⟩ j - Polynomial.X ^ n * Polynomial.C (g3219 w ⟨l, hl'⟩ j)) -
      (Finset.sum Finset.univ (fun k : Fin n =>
        Polynomial.C (wExt3219 w k.val) * Polynomial.X ^ (n - 1 - k.val))) *
        Polynomial.C (g3219 w ⟨l, hl'⟩ j) := by
    rw [hshift]
    unfold R3219
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmk := hMR k
    have hC := congrArg Polynomial.C hmk
    simp only [map_add, map_sub, map_mul, map_neg] at hC
    calc -Polynomial.C (w ⟨l, hl'⟩) *
            (Polynomial.C (Finset.sum Finset.univ fun m => adj3219 w k.val ⟨0, hn⟩ m * g3219 w m j) *
              Polynomial.X ^ (n - 1 - k.val)) +
          Polynomial.C (Finset.sum Finset.univ fun m => adj3219 w k.val ⟨l + 1, hl⟩ m * g3219 w m j) *
            Polynomial.X ^ (n - 1 - k.val)
        = (-Polynomial.C (w ⟨l, hl'⟩) *
            Polynomial.C (Finset.sum Finset.univ fun m => adj3219 w k.val ⟨0, hn⟩ m * g3219 w m j) +
          Polynomial.C (Finset.sum Finset.univ fun m => adj3219 w k.val ⟨l + 1, hl⟩ m * g3219 w m j)) *
            Polynomial.X ^ (n - 1 - k.val) := by ring
      _ = (Polynomial.C (Finset.sum Finset.univ fun m => adj3219 w (k.val + 1) ⟨l, hl'⟩ m * g3219 w m j) -
          Polynomial.C (wExt3219 w k.val) * Polynomial.C (g3219 w ⟨l, hl'⟩ j)) *
            Polynomial.X ^ (n - 1 - k.val) := by rw [hC]
      _ = _ := by ring
  rw [hP]
  linear_combination hcomb

private lemma degree_sum_lt_of_forall {α : Type} (s : Finset α) (f : α → Polynomial ℝ) (n : ℕ)
    (h : ∀ x ∈ s, (f x).degree < (n : WithBot ℕ)) :
    (Finset.sum s f).degree < (n : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [WithBot.bot_lt_coe]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx)))

private lemma R3219_mod_P {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (l j : Fin n) :
    (B3219 w l.val * B3219 w j.val) %ₘ P3219 w = R3219 w l j := by
  have hPmon : (P3219 w).Monic := B3219_monic w n
  have hPdeg : (P3219 w).degree = n := by
    rw [Polynomial.degree_eq_natDegree hPmon.ne_zero]; unfold P3219; rw [B3219_natDegree]
  have hRdeg : ∀ a b : Fin n, (R3219 w a b).degree < (P3219 w).degree := by
    intro a b
    rw [hPdeg]
    unfold R3219
    refine degree_sum_lt_of_forall _ _ n fun k _ => ?_
    calc (Polynomial.C _ * Polynomial.X ^ (n - 1 - k.val)).degree
        ≤ (Polynomial.C _).degree + (Polynomial.X ^ (n - 1 - k.val)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (n - 1 - k.val : ℕ) := by
          rw [Polynomial.degree_X_pow]
          exact add_le_add Polynomial.degree_C_le le_rfl
      _ = ((n - 1 - k.val : ℕ) : WithBot ℕ) := zero_add _
      _ < (n : WithBot ℕ) := by exact_mod_cast (show n - 1 - k.val < n by omega)
  have hdvd : ∀ a : Fin n, P3219 w ∣ (B3219 w a.val * B3219 w j.val - R3219 w a j) := by
    intro a
    rcases a with ⟨av, hav⟩
    induction av with
    | zero =>
      change P3219 w ∣ (B3219 w 0 * B3219 w j.val - R3219 w ⟨0, hn⟩ j)
      rw [R3219_zero hn]
      simp [B3219]
    | succ m ih =>
      rcases ih (by omega) with ⟨q, hq⟩
      rw [R3219_step hn w m hav j]
      have hB : B3219 w (m + 1) = Polynomial.X * B3219 w m + Polynomial.C (w ⟨m, by omega⟩) := by
        change Polynomial.X * B3219 w m + Polynomial.C (wExt3219 w m) = _
        simp [wExt3219, show m < n by omega]
      rw [hB, R3219_zero hn]
      refine ⟨Polynomial.X * q + Polynomial.C (g3219 w ⟨m, by omega⟩ j), ?_⟩
      calc (Polynomial.X * B3219 w m + Polynomial.C (w ⟨m, by omega⟩)) * B3219 w j.val -
            (Polynomial.X * R3219 w ⟨m, by omega⟩ j +
              Polynomial.C (w ⟨m, by omega⟩) * B3219 w j.val -
              P3219 w * Polynomial.C (g3219 w ⟨m, by omega⟩ j))
          = Polynomial.X * (B3219 w m * B3219 w j.val - R3219 w ⟨m, by omega⟩ j) +
            P3219 w * Polynomial.C (g3219 w ⟨m, by omega⟩ j) := by ring
        _ = Polynomial.X * (P3219 w * q) + P3219 w * Polynomial.C (g3219 w ⟨m, by omega⟩ j) := by
            rw [hq]
        _ = P3219 w * (Polynomial.X * q + Polynomial.C (g3219 w ⟨m, by omega⟩ j)) := by ring
  rcases hdvd l with ⟨q, hq⟩
  have heq : B3219 w l.val * B3219 w j.val = P3219 w * q + R3219 w l j := by
    linear_combination hq
  rw [heq, Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd hPmon).mpr ⟨q, rfl⟩, zero_add,
    (Polynomial.modByMonic_eq_self_iff hPmon).mpr (hRdeg l j)]

private noncomputable def Q3219 {n : ℕ} (w p : Fin n → ℝ) : Polynomial ℝ :=
  Finset.sum Finset.univ (fun j : Fin n => Polynomial.C (p j) * B3219 w j.val)

private noncomputable def Hpoly3219 {n : ℕ} (a : Fin n → ℝ) : Polynomial ℝ :=
  Finset.sum Finset.univ (fun k : Fin n => Polynomial.C (a k) * Polynomial.X ^ (n - 1 - k.val))

private noncomputable def mom3219 {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) (k : Fin n) : ℝ :=
  (1 / 2 : ℝ) *
    Finset.sum Finset.univ (fun i : Fin n =>
      Finset.sum Finset.univ (fun j : Fin n =>
        g3219 z.1 i j *
          (Finset.sum Finset.univ (fun l : Fin n => adj3219 z.1 k.val l i * z.2 l)) * z.2 j))

private lemma Hpoly_mom_eq_mod {n : ℕ} (hn : 0 < n) (w p : Fin n → ℝ) :
    Hpoly3219 (mom3219 (w, p)) = (Polynomial.C (1 / 2 : ℝ) * (Q3219 w p) ^ 2) %ₘ P3219 w := by
  have hPmon : (P3219 w).Monic := B3219_monic w n
  have hQ2 : Polynomial.C (1 / 2 : ℝ) * (Q3219 w p) ^ 2 =
      Finset.sum Finset.univ (fun l : Fin n =>
        Finset.sum Finset.univ (fun j : Fin n =>
          Polynomial.C ((1 / 2 : ℝ) * p l * p j) * (B3219 w l.val * B3219 w j.val))) := by
    unfold Q3219
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul]
    ring
  rw [hQ2]
  have hmod_sum : ∀ {α : Type} (s : Finset α) (f : α → Polynomial ℝ),
      (Finset.sum s f) %ₘ P3219 w = Finset.sum s (fun x => f x %ₘ P3219 w) := by
    intro α s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.zero_modByMonic]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]
  rw [hmod_sum]
  have hinner : ∀ l : Fin n,
      (Finset.sum Finset.univ (fun j : Fin n =>
        Polynomial.C ((1 / 2 : ℝ) * p l * p j) * (B3219 w l.val * B3219 w j.val))) %ₘ P3219 w =
      Finset.sum Finset.univ (fun j : Fin n =>
        Polynomial.C ((1 / 2 : ℝ) * p l * p j) * R3219 w l j) := by
    intro l
    rw [hmod_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : (Polynomial.C ((1 / 2 : ℝ) * p l * p j) * (B3219 w l.val * B3219 w j.val)) %ₘ P3219 w =
        Polynomial.C ((1 / 2 : ℝ) * p l * p j) * ((B3219 w l.val * B3219 w j.val) %ₘ P3219 w) := by
      have hdiv := Polynomial.modByMonic_add_div (B3219 w l.val * B3219 w j.val) (P3219 w)
      set rem := (B3219 w l.val * B3219 w j.val) %ₘ P3219 w
      set quo := (B3219 w l.val * B3219 w j.val) /ₘ P3219 w
      have hrew : Polynomial.C ((1 / 2 : ℝ) * p l * p j) * (B3219 w l.val * B3219 w j.val) =
          P3219 w * (Polynomial.C ((1 / 2 : ℝ) * p l * p j) * quo) +
          Polynomial.C ((1 / 2 : ℝ) * p l * p j) * rem := by
        calc Polynomial.C ((1 / 2 : ℝ) * p l * p j) * (B3219 w l.val * B3219 w j.val)
            = Polynomial.C ((1 / 2 : ℝ) * p l * p j) * (rem + P3219 w * quo) := by rw [hdiv]
          _ = _ := by ring
      rw [hrew, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hPmon).mpr ⟨_, rfl⟩, zero_add]
      apply (Polynomial.modByMonic_eq_self_iff hPmon).mpr
      calc (Polynomial.C ((1 / 2 : ℝ) * p l * p j) * rem).degree
          ≤ (Polynomial.C ((1 / 2 : ℝ) * p l * p j)).degree + rem.degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + rem.degree := add_le_add Polynomial.degree_C_le le_rfl
        _ = rem.degree := zero_add _
        _ < (P3219 w).degree := Polynomial.degree_modByMonic_lt _ hPmon
    rw [hmul, R3219_mod_P hn]
  simp_rw [hinner]
  unfold Hpoly3219 mom3219 R3219
  ext r
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hL :
      (∑ k : Fin n,
        ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          g3219 w i j * (∑ l : Fin n, adj3219 w k.val l i * p l) * p j) *
          if r = n - 1 - k.val then 1 else 0) =
      ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        (1 / 2 : ℝ) * p l * p j * adj3219 w k.val l i * g3219 w i j *
          if r = n - 1 - k.val then 1 else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    trans (∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
      (1 / 2 : ℝ) * p l * p j * adj3219 w k.val l i * g3219 w i j *
        if r = n - 1 - k.val then 1 else 0)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
  have hR :
      (∑ l : Fin n, ∑ j : Fin n,
        (1 / 2 : ℝ) * p l * p j *
          ∑ k : Fin n, (∑ i : Fin n, adj3219 w k.val l i * g3219 w i j) *
            if r = n - 1 - k.val then 1 else 0) =
      ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        (1 / 2 : ℝ) * p l * p j * adj3219 w k.val l i * g3219 w i j *
          if r = n - 1 - k.val then 1 else 0 := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    trans (∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
      (1 / 2 : ℝ) * p l * p j * adj3219 w k.val l i * g3219 w i j *
        if r = n - 1 - k.val then 1 else 0)
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
  exact hL.trans hR.symm

private lemma Hpoly3219_injective {n : ℕ} (a b : Fin n → ℝ) (h : Hpoly3219 a = Hpoly3219 b) :
    a = b := by
  ext k
  have hc := congrArg (fun P : Polynomial ℝ => P.coeff (n - 1 - k.val)) h
  unfold Hpoly3219 at hc
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
  have hsum : ∀ f : Fin n → ℝ,
      Finset.sum Finset.univ (fun i : Fin n => f i * (if n - 1 - k.val = n - 1 - i.val then (1 : ℝ) else 0)) =
      f k := by
    intro f
    trans Finset.sum Finset.univ (fun i : Fin n => if i = k then f i else 0)
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hilt := i.isLt
      have hklt := k.isLt
      by_cases hi : i = k
      · subst hi; simp
      · have hne : n - 1 - k.val ≠ n - 1 - i.val := by
          intro h'; apply hi; exact Fin.ext (by omega)
        simp only [hi, hne, ↓reduceIte, mul_zero]
    · simp
  rw [hsum a, hsum b] at hc
  exact hc

private def recoverP3219 {n : ℕ} (w : Fin n → ℝ) (q : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
    if h : n - 1 - d < n then
      q ⟨n - 1 - d, h⟩ -
        Finset.sum (Finset.univ : Finset (Fin d)) (fun r =>
          recoverP3219 w q (r.val + 1) * wExt3219 w (d - 1 - r.val))
    else 0
termination_by m => m
decreasing_by
  have := r.isLt
  omega

private def pFromQ3219 {n : ℕ} (w : Fin n → ℝ) (q : Fin n → ℝ) (j : Fin n) : ℝ :=
  recoverP3219 w q (n - j.val)

private lemma continuous_recoverP3219 {n : ℕ} (w : ℝ → Fin n → ℝ) (q : ℝ → Fin n → ℝ)
    (hw : Continuous w) (hq : Continuous q) (m : ℕ) :
    Continuous (fun t => recoverP3219 (w t) (q t) m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      have : (fun t => recoverP3219 (w t) (q t) 0) = fun _ => (0 : ℝ) := by
        funext t; rw [recoverP3219]
      rw [this]; exact continuous_const
    | succ d =>
      have hfun : (fun t => recoverP3219 (w t) (q t) (d + 1)) = fun t =>
          if h : n - 1 - d < n then
            q t ⟨n - 1 - d, h⟩ -
              Finset.sum (Finset.univ : Finset (Fin d)) (fun r =>
                recoverP3219 (w t) (q t) (r.val + 1) * wExt3219 (w t) (d - 1 - r.val))
          else 0 := by
        funext t; rw [recoverP3219]
      rw [hfun]
      split_ifs with h
      · refine ((continuous_apply ⟨n - 1 - d, h⟩).comp hq).sub ?_
        refine continuous_finset_sum _ fun r _ => ?_
        have hrlt : r.val + 1 < d + 1 := by have := r.isLt; omega
        refine (ih (r.val + 1) hrlt).mul ?_
        unfold wExt3219
        split_ifs with hw_idx
        · exact (continuous_apply ⟨d - 1 - r.val, hw_idx⟩).comp hw
        · exact continuous_const
      · exact continuous_const

private lemma Q3219_pFromQ {n : ℕ} (w q : Fin n → ℝ) :
    Q3219 w (pFromQ3219 w q) =
      Finset.sum Finset.univ (fun j : Fin n => Polynomial.C (q j) * Polynomial.X ^ j.val) := by
  ext r
  unfold Q3219
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hr : r < n
  · have hRHS : Finset.sum Finset.univ (fun j : Fin n => q j * (if r = j.val then (1 : ℝ) else 0)) =
        q ⟨r, hr⟩ := by
      trans Finset.sum Finset.univ (fun j : Fin n => if j = ⟨r, hr⟩ then q j else 0)
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = ⟨r, hr⟩
        · subst hj; simp
        · have hne : r ≠ j.val := fun h => hj (Fin.ext h.symm)
          simp only [hj, hne, ↓reduceIte, mul_zero]
      · simp
    rw [hRHS]
    set d := n - 1 - r
    have hdr : n - 1 - d = r := by omega
    have hsplit : Finset.sum Finset.univ (fun j : Fin n => pFromQ3219 w q j * (B3219 w j.val).coeff r) =
        pFromQ3219 w q ⟨r, hr⟩ +
          Finset.sum (Finset.univ : Finset (Fin d)) (fun k =>
            recoverP3219 w q (k.val + 1) * wExt3219 w (d - 1 - k.val)) := by
      have hterm : ∀ j : Fin n,
          pFromQ3219 w q j * (B3219 w j.val).coeff r =
            (if j = ⟨r, hr⟩ then pFromQ3219 w q j else 0) +
            (if r < j.val then pFromQ3219 w q j * wExt3219 w (j.val - 1 - r) else 0) := by
        intro j
        rw [B3219_coeff]
        by_cases hlt : j.val < r
        · have hne : j ≠ ⟨r, hr⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hgt : ¬ (r < j.val) := by omega
          simp only [hlt, hne, hgt, ↓reduceIte, mul_zero, add_zero]
        · by_cases heq : r = j.val
          · have hj : j = ⟨r, hr⟩ := Fin.ext heq.symm
            subst hj
            simp
          · have hne : j ≠ ⟨r, hr⟩ := fun h => heq (congrArg Fin.val h).symm
            have hgt : r < j.val := by omega
            simp only [hlt, heq, hne, hgt, ↓reduceIte, zero_add]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (j : Fin n) hj =>
        ⟨n - 1 - j.val, by rw [Finset.mem_filter] at hj; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_filter] at hj1 hj2
        have h1 := j1.isLt
        have h2 := j2.isLt
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact Fin.ext (by omega)
      · intro k _
        have hklt := k.isLt
        refine ⟨⟨n - 1 - k.val, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
        · exact Fin.ext (by dsimp; omega)
      · intro j hj
        rw [Finset.mem_filter] at hj
        have hjlt := j.isLt
        unfold pFromQ3219
        have h1 : n - j.val = n - 1 - j.val + 1 := by omega
        have h2 : j.val - 1 - r = d - 1 - (n - 1 - j.val) := by omega
        dsimp only
        rw [h1, h2]
    rw [hsplit]
    unfold pFromQ3219
    have hnd : n - r = d + 1 := by omega
    rw [hnd, recoverP3219]
    have hlt : n - 1 - d < n := by omega
    simp only [hlt, ↓reduceDIte]
    have hfin : (⟨n - 1 - d, hlt⟩ : Fin n) = ⟨r, hr⟩ := Fin.ext hdr
    rw [hfin]
    ring
  · have hRHS : Finset.sum Finset.univ (fun j : Fin n => q j * (if r = j.val then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hjlt := j.isLt
      have : r ≠ j.val := by omega
      simp [this]
    rw [hRHS]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [B3219_coeff]
    have hjlt := j.isLt
    have : j.val < r := by omega
    simp [this]

private lemma pFromQ_Q3219 {n : ℕ} (w p : Fin n → ℝ) :
    pFromQ3219 w (fun j => (Q3219 w p).coeff j.val) = p := by
  have hQ : Q3219 w (pFromQ3219 w (fun j => (Q3219 w p).coeff j.val)) = Q3219 w p := by
    rw [Q3219_pFromQ]
    ext r
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hr : r < n
    · trans Finset.sum Finset.univ (fun j : Fin n => if j = ⟨r, hr⟩ then (Q3219 w p).coeff j.val else 0)
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = ⟨r, hr⟩
        · subst hj; simp
        · have hne : r ≠ j.val := fun h => hj (Fin.ext h.symm)
          simp only [hj, hne, ↓reduceIte, mul_zero]
      · simp
    · symm
      have h0 : (Q3219 w p).coeff r = 0 := by
        unfold Q3219
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_C_mul, B3219_coeff]
        have hjlt := j.isLt
        have : j.val < r := by omega
        simp [this]
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hjlt := j.isLt
      have : r ≠ j.val := by omega
      simp [this]
  set p' := pFromQ3219 w (fun j => (Q3219 w p).coeff j.val)
  ext j
  have hsub : ∀ (d : ℕ) (hd : d < n), p' ⟨n - 1 - d, by omega⟩ = p ⟨n - 1 - d, by omega⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      have hc := congrArg (fun P : Polynomial ℝ => P.coeff (n - 1 - d)) hQ
      unfold Q3219 at hc
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hc
      have hsplit : ∀ f : Fin n → ℝ,
          Finset.sum Finset.univ (fun k : Fin n => f k * (B3219 w k.val).coeff (n - 1 - d)) =
          f ⟨n - 1 - d, by omega⟩ +
            Finset.sum (Finset.univ.filter (fun k : Fin n => n - 1 - d < k.val))
              (fun k => f k * wExt3219 w (k.val - 1 - (n - 1 - d))) := by
        intro f
        have hterm : ∀ k : Fin n,
            f k * (B3219 w k.val).coeff (n - 1 - d) =
              (if k = ⟨n - 1 - d, by omega⟩ then f k else 0) +
              (if n - 1 - d < k.val then f k * wExt3219 w (k.val - 1 - (n - 1 - d)) else 0) := by
          intro k
          rw [B3219_coeff]
          by_cases h1 : k.val < n - 1 - d
          · have hne : k ≠ ⟨n - 1 - d, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hgt : ¬ (n - 1 - d < k.val) := by omega
            simp only [h1, hne, hgt, ↓reduceIte, mul_zero, add_zero]
          · by_cases h2 : n - 1 - d = k.val
            · have hk : k = ⟨n - 1 - d, by omega⟩ := Fin.ext h2.symm
              have hgt : ¬ (n - 1 - d < k.val) := by omega
              rw [if_neg h1, if_pos h2, if_pos hk, if_neg hgt]; ring
            · have hne : k ≠ ⟨n - 1 - d, by omega⟩ := fun h => h2 (congrArg Fin.val h).symm
              have hgt : n - 1 - d < k.val := by omega
              simp only [h1, h2, hne, hgt, ↓reduceIte, zero_add]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_filter]
      rw [hsplit p', hsplit p] at hc
      have htail : Finset.sum (Finset.univ.filter (fun k : Fin n => n - 1 - d < k.val))
            (fun k => p' k * wExt3219 w (k.val - 1 - (n - 1 - d))) =
          Finset.sum (Finset.univ.filter (fun k : Fin n => n - 1 - d < k.val))
            (fun k => p k * wExt3219 w (k.val - 1 - (n - 1 - d))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_filter] at hk
        have hklt := k.isLt
        have hd' : n - 1 - k.val < d := by omega
        have heq := ih (n - 1 - k.val) hd' (by omega)
        have hk_eq : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rw [hk_eq] at heq
        rw [heq]
      rw [htail] at hc
      linarith
  have hjlt := j.isLt
  have := hsub (n - 1 - j.val) (by omega)
  have hj_eq : (⟨n - 1 - (n - 1 - j.val), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  rwa [hj_eq] at this

private lemma not_isCompact_of_unbounded_curve {n : ℕ}
    (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) (x : (Fin n → ℝ) × (Fin n → ℝ))
    (γ : ℝ → (Fin n → ℝ) × (Fin n → ℝ))
    (hcont : Continuous γ) (h0 : γ 0 = x) (hmem : ∀ t : ℝ, γ t ∈ S)
    (i : Fin n) (hunb : ∀ M : ℝ, ∃ t : ℝ, M < |(γ t).1 i|) :
    ¬ IsCompact (connectedComponentIn S x) := by
  intro hcomp
  have hrange : Set.range γ ⊆ connectedComponentIn S x := by
    have hpre : IsPreconnected (Set.range γ) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image γ hcont.continuousOn
    have hsub : Set.range γ ⊆ S := by rintro _ ⟨t, rfl⟩; exact hmem t
    exact hpre.subset_connectedComponentIn ⟨0, h0⟩ hsub
  have himg_comp : IsCompact ((fun y : (Fin n → ℝ) × (Fin n → ℝ) => |y.1 i|) '' connectedComponentIn S x) :=
    hcomp.image (continuous_abs.comp ((continuous_apply i).comp continuous_fst))
  rcases himg_comp.isBounded.subset_closedBall (0 : ℝ) with ⟨M, hM⟩
  rcases hunb (|M| + 1) with ⟨t, ht⟩
  have hmem_img : |(γ t).1 i| ∈ (fun y : (Fin n → ℝ) × (Fin n → ℝ) => |y.1 i|) '' connectedComponentIn S x :=
    ⟨γ t, hrange ⟨t, rfl⟩, rfl⟩
  have hball := hM hmem_img
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_abs] at hball
  have hle : M ≤ |M| := le_abs_self M
  linarith

private lemma adj3219_eq_natrec {n : ℕ} (w : Fin n → ℝ) (s : ℕ) :
    adj3219 w s =
    Nat.rec (motive := fun _ => Fin n → Fin n → ℝ) (fun i j => if i = j then 1 else 0)
      (fun s prev i j =>
        ∑ l, (if l.val = 0 then -w i else if l.val = i.val + 1 then 1 else 0) * prev l j +
          if i = j then if h : s < n then w ⟨s, h⟩ else 0 else 0)
      s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    funext i j
    simp only [adj3219, ih, comp3219, wExt3219]

private lemma target_mom_eq_mom3219 {n : ℕ} (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    (fun k : Fin n =>
      (1 : ℝ) / 2 *
        ∑ i : Fin n,
          ∑ j : Fin n,
            ((if i.val + j.val + 1 < n then (0 : ℝ)
                else if i.val + j.val + 1 = n then 1
                else if h : i.val + j.val + 1 - n - 1 < n then x.1 ⟨i.val + j.val + 1 - n - 1, h⟩ else 0) *
                ∑ m : Fin n,
                  Nat.rec (motive := fun _ => Fin n → Fin n → ℝ) (fun i j => if i = j then 1 else 0)
                      (fun s prev i j =>
                        ∑ l, (if l.val = 0 then -x.1 i else if l.val = i.val + 1 then 1 else 0) * prev l j +
                          if i = j then if h : s < n then x.1 ⟨s, h⟩ else 0 else 0)
                      k.val m i *
                    x.2 m) *
              x.2 j) =
    mom3219 x := by
  funext k
  simp only [mom3219, g3219, wExt3219, ← adj3219_eq_natrec]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  dsimp only
  intro a x hx
  have hfiber_eq :
      {y : (Fin n → ℝ) × (Fin n → ℝ) |
        (fun k : Fin n =>
          (1 : ℝ) / 2 *
            ∑ i : Fin n,
              ∑ j : Fin n,
                ((if i.val + j.val + 1 < n then (0 : ℝ)
                    else if i.val + j.val + 1 = n then 1
                    else if h : i.val + j.val + 1 - n - 1 < n then y.1 ⟨i.val + j.val + 1 - n - 1, h⟩ else 0) *
                    ∑ m : Fin n,
                      Nat.rec (motive := fun _ => Fin n → Fin n → ℝ) (fun i j => if i = j then 1 else 0)
                          (fun s prev i j =>
                            ∑ l, (if l.val = 0 then -y.1 i else if l.val = i.val + 1 then 1 else 0) * prev l j +
                              if i = j then if h : s < n then y.1 ⟨s, h⟩ else 0 else 0)
                          k.val m i *
                        y.2 m) *
                  y.2 j) = a} =
      {y : (Fin n → ℝ) × (Fin n → ℝ) | mom3219 y = a} := by
    ext y
    simp only [Set.mem_setOf_eq, target_mom_eq_mom3219]
  rw [hfiber_eq]
  rw [target_mom_eq_mom3219] at hx
  change ¬ IsCompact (connectedComponentIn {y | mom3219 y = a} x)
  set w0 := x.1
  set p0 := x.2
  set P0 := P3219 w0
  set Q0 := Q3219 w0 p0
  set Ha := Hpoly3219 a
  have hP0_mon : P0.Monic := B3219_monic w0 n
  have hmod0 : (Polynomial.C (1 / 2 : ℝ) * Q0 ^ 2) %ₘ P0 = Ha := by
    change (Polynomial.C (1 / 2 : ℝ) * Q0 ^ 2) %ₘ P0 = Hpoly3219 a
    rw [← hx]
    exact (Hpoly_mom_eq_mod hn w0 p0).symm
  set R0 := (Polynomial.C (1 / 2 : ℝ) * Q0 ^ 2) /ₘ P0
  have hdiv0 : Polynomial.C (1 / 2 : ℝ) * Q0 ^ 2 = Ha + P0 * R0 := by
    have h := Polynomial.modByMonic_add_div (Polynomial.C (1 / 2 : ℝ) * Q0 ^ 2) P0
    rw [hmod0] at h
    exact h.symm
  have hQ0_deg : ∀ m, n ≤ m → Q0.coeff m = 0 := by
    intro m hm
    unfold Q0 Q3219
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_C_mul, B3219_coeff]
    have hjlt := j.isLt
    have : j.val < m := by omega
    simp [this]
  have hHa_deg : Ha.degree < (n : WithBot ℕ) := by
    unfold Ha Hpoly3219
    refine degree_sum_lt_of_forall _ _ n fun k _ => ?_
    calc (Polynomial.C (a k) * Polynomial.X ^ (n - 1 - k.val)).degree
        ≤ (Polynomial.C (a k)).degree + (Polynomial.X ^ (n - 1 - k.val)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (n - 1 - k.val : ℕ) := by
          rw [Polynomial.degree_X_pow]; exact add_le_add Polynomial.degree_C_le le_rfl
      _ = ((n - 1 - k.val : ℕ) : WithBot ℕ) := zero_add _
      _ < (n : WithBot ℕ) := by exact_mod_cast (show n - 1 - k.val < n by omega)
  by_cases hR0 : R0 = 0
  · let wt : ℝ → Fin n → ℝ := fun t i => w0 i + if i = ⟨0, hn⟩ then t else 0
    let qt : ℝ → Fin n → ℝ := fun _ j => Q0.coeff j.val
    let γ : ℝ → (Fin n → ℝ) × (Fin n → ℝ) := fun t => (wt t, pFromQ3219 (wt t) (qt t))
    have hwt_cont : Continuous wt := by
      refine continuous_pi fun i => ?_
      exact continuous_const.add (by split_ifs <;> [exact continuous_id; exact continuous_const])
    have hqt_cont : Continuous qt := continuous_const
    have hγ_cont : Continuous γ :=
      hwt_cont.prodMk (continuous_pi fun j => continuous_recoverP3219 wt qt hwt_cont hqt_cont (n - j.val))
    have hγ0 : γ 0 = x := by
      have hw0 : wt 0 = w0 := by ext i; simp [wt]
      ext
      · exact congrFun hw0 _
      · dsimp only [γ]; rw [hw0]; exact congrFun (pFromQ_Q3219 w0 p0) _
    have hγ_mem : ∀ t : ℝ, mom3219 (γ t) = a := by
      intro t
      apply Hpoly3219_injective
      rw [Hpoly_mom_eq_mod hn]
      have hQt : Q3219 (wt t) (pFromQ3219 (wt t) (qt t)) = Q0 := by
        rw [Q3219_pFromQ]
        ext r
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hr : r < n
        · trans Finset.sum Finset.univ (fun j : Fin n => if j = ⟨r, hr⟩ then Q0.coeff j.val else 0)
          · refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j = ⟨r, hr⟩
            · subst hj; simp [qt]
            · have hne : r ≠ j.val := fun h => hj (Fin.ext h.symm)
              simp only [hj, hne, ↓reduceIte, mul_zero]
          · simp
        · rw [hQ0_deg r (by omega)]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hjlt := j.isLt
          have : r ≠ j.val := by omega
          simp [this]
      rw [hQt, hdiv0, hR0, mul_zero, add_zero]
      have hPt_mon : (P3219 (wt t)).Monic := B3219_monic (wt t) n
      have hPt_deg : (P3219 (wt t)).degree = n := by
        rw [Polynomial.degree_eq_natDegree hPt_mon.ne_zero]; unfold P3219; rw [B3219_natDegree]
      exact (Polynomial.modByMonic_eq_self_iff hPt_mon).mpr (by rw [hPt_deg]; exact hHa_deg)
    refine not_isCompact_of_unbounded_curve {y | mom3219 y = a} x γ hγ_cont hγ0 hγ_mem ⟨0, hn⟩ ?_
    intro M
    refine ⟨|M| + |w0 ⟨0, hn⟩| + 1, ?_⟩
    dsimp only [γ, wt]
    simp only [↓reduceIte]
    have h1 : w0 ⟨0, hn⟩ + (|M| + |w0 ⟨0, hn⟩| + 1) > M := by
      have := neg_abs_le (w0 ⟨0, hn⟩)
      have := le_abs_self M
      linarith
    have := le_abs_self (w0 ⟨0, hn⟩ + (|M| + |w0 ⟨0, hn⟩| + 1))
    linarith
  · have hR0_deg : R0.natDegree < n := by
      have hQ0_nd : Q0.natDegree ≤ n - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => hQ0_deg m (by omega)
      have hLHS_nd : (Polynomial.C (1 / 2 : ℝ) * Q0 ^ 2).natDegree ≤ 2 * (n - 1) := by
        calc (Polynomial.C (1 / 2 : ℝ) * Q0 ^ 2).natDegree
            ≤ (Polynomial.C (1 / 2 : ℝ)).natDegree + (Q0 ^ 2).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 0 + (Q0 ^ 2).natDegree := by rw [Polynomial.natDegree_C]
          _ = (Q0 ^ 2).natDegree := zero_add _
          _ ≤ 2 * Q0.natDegree := Polynomial.natDegree_pow_le
          _ ≤ 2 * (n - 1) := Nat.mul_le_mul_left 2 hQ0_nd
      have hP0_nd : P0.natDegree = n := B3219_natDegree w0 n
      have hP0R0_nd : (P0 * R0).natDegree = n + R0.natDegree := by
        rw [Polynomial.natDegree_mul hP0_mon.ne_zero hR0, hP0_nd]
      have hHa_nd : Ha.natDegree < n := by
        by_cases hHa0 : Ha = 0
        · rw [hHa0, Polynomial.natDegree_zero]; exact hn
        · rw [Polynomial.degree_eq_natDegree hHa0] at hHa_deg
          exact WithBot.coe_lt_coe.mp hHa_deg
      have hadd_nd : (Ha + P0 * R0).natDegree = n + R0.natDegree := by
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hP0R0_nd]
      rw [hdiv0, hadd_nd] at hLHS_nd
      omega
    have hR0_coeff : ∀ m, n ≤ m → R0.coeff m = 0 := fun m hm =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let wt : ℝ → Fin n → ℝ := fun t i =>
      w0 i + t * Q0.coeff (n - 1 - i.val) + (t ^ 2 / 2) * R0.coeff (n - 1 - i.val)
    let qt : ℝ → Fin n → ℝ := fun t j =>
      Q0.coeff j.val + t * R0.coeff j.val
    let γ : ℝ → (Fin n → ℝ) × (Fin n → ℝ) := fun t => (wt t, pFromQ3219 (wt t) (qt t))
    have hwt_cont : Continuous wt :=
      continuous_pi fun i =>
        (continuous_const.add (continuous_id.mul continuous_const)).add
          (((continuous_id.pow 2).div_const 2).mul continuous_const)
    have hqt_cont : Continuous qt :=
      continuous_pi fun j => continuous_const.add (continuous_id.mul continuous_const)
    have hγ_cont : Continuous γ :=
      hwt_cont.prodMk (continuous_pi fun j => continuous_recoverP3219 wt qt hwt_cont hqt_cont (n - j.val))
    have hγ0 : γ 0 = x := by
      have hw0 : wt 0 = w0 := by ext i; simp [wt]
      have hq0 : qt 0 = fun j => Q0.coeff j.val := by ext j; simp [qt]
      ext
      · exact congrFun hw0 _
      · dsimp only [γ]; rw [hw0, hq0]; exact congrFun (pFromQ_Q3219 w0 p0) _
    have hγ_mem : ∀ t : ℝ, mom3219 (γ t) = a := by
      intro t
      apply Hpoly3219_injective
      rw [Hpoly_mom_eq_mod hn]
      have hQt : Q3219 (wt t) (pFromQ3219 (wt t) (qt t)) = Q0 + Polynomial.C t * R0 := by
        rw [Q3219_pFromQ]
        ext r
        rw [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hr : r < n
        · trans Finset.sum Finset.univ (fun j : Fin n => if j = ⟨r, hr⟩ then qt t j else 0)
          · refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j = ⟨r, hr⟩
            · subst hj; simp
            · have hne : r ≠ j.val := fun h => hj (Fin.ext h.symm)
              simp only [hj, hne, ↓reduceIte, mul_zero]
          · simp [qt]
        · rw [hQ0_deg r (by omega), hR0_coeff r (by omega), mul_zero, add_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hjlt := j.isLt
          have : r ≠ j.val := by omega
          simp [this]
      have hPt : P3219 (wt t) = P0 + Polynomial.C t * Q0 + Polynomial.C (t ^ 2 / 2) * R0 := by
        ext r
        unfold P3219 P0 P3219
        rw [B3219_coeff, Polynomial.coeff_add, Polynomial.coeff_add, B3219_coeff,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        by_cases hr : r < n
        · have h1 : ¬ (n < r) := by omega
          have h2 : r ≠ n := by omega
          simp only [h1, h2, ↓reduceIte]
          unfold wExt3219
          have hidx : n - 1 - r < n := by omega
          simp only [hidx, ↓reduceDIte]
          dsimp only [wt]
          have hsub : n - 1 - (n - 1 - r) = r := by omega
          rw [hsub]
        · rw [hQ0_deg r (by omega), hR0_coeff r (by omega), mul_zero, mul_zero, add_zero, add_zero]
          split_ifs <;> first | rfl | omega
      rw [hQt, hPt]
      have hident : Polynomial.C (1 / 2 : ℝ) * (Q0 + Polynomial.C t * R0) ^ 2 =
          (P0 + Polynomial.C t * Q0 + Polynomial.C (t ^ 2 / 2) * R0) * R0 + Ha := by
        have hC : Polynomial.C (t ^ 2 / 2 : ℝ) = Polynomial.C (1 / 2 : ℝ) * Polynomial.C t ^ 2 := by
          simp only [← map_pow, ← map_mul]; congr 1; ring
        rw [hC]
        calc Polynomial.C (1 / 2 : ℝ) * (Q0 + Polynomial.C t * R0) ^ 2
            = Polynomial.C (1 / 2 : ℝ) * Q0 ^ 2 +
              Polynomial.C t * Q0 * R0 + Polynomial.C (1 / 2 : ℝ) * Polynomial.C t ^ 2 * R0 ^ 2 := by
              have h2 : (2 : Polynomial ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
                rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
                  ← map_mul]; norm_num
              linear_combination Q0 * R0 * Polynomial.C t * h2
          _ = (Ha + P0 * R0) + Polynomial.C t * Q0 * R0 +
              Polynomial.C (1 / 2 : ℝ) * Polynomial.C t ^ 2 * R0 ^ 2 := by rw [hdiv0]
          _ = _ := by ring
      rw [hident, Polynomial.add_modByMonic]
      have hPt_mon : (P0 + Polynomial.C t * Q0 + Polynomial.C (t ^ 2 / 2) * R0).Monic := by
        rw [← hPt]; exact B3219_monic (wt t) n
      have hPt_deg : (P0 + Polynomial.C t * Q0 + Polynomial.C (t ^ 2 / 2) * R0).degree = (n : WithBot ℕ) := by
        rw [← hPt]
        change (B3219 (wt t) n).degree = (n : WithBot ℕ)
        rw [Polynomial.degree_eq_natDegree (B3219_monic (wt t) n).ne_zero, B3219_natDegree]
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPt_mon).mpr ⟨R0, rfl⟩, zero_add]
      exact (Polynomial.modByMonic_eq_self_iff hPt_mon).mpr (by rw [hPt_deg]; exact hHa_deg)
    set d := R0.natDegree
    have hd_lt : d < n := hR0_deg
    have hcoeff_ne : R0.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
    set idx : Fin n := ⟨n - 1 - d, by omega⟩
    refine not_isCompact_of_unbounded_curve {y | mom3219 y = a} x γ hγ_cont hγ0 hγ_mem idx ?_
    intro M
    set c0 := w0 idx
    set c1 := Q0.coeff d
    set c2 := R0.coeff d / 2
    have hc2_ne : c2 ≠ 0 := div_ne_zero hcoeff_ne (by norm_num)
    have hc2_pos : 0 < |c2| := abs_pos.mpr hc2_ne
    set t : ℝ := max 1 ((|M| + |c0| + |c1| + 1) / |c2|)
    refine ⟨t, ?_⟩
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht2 : (|M| + |c0| + |c1| + 1) / |c2| ≤ t := le_max_right _ _
    have hmul : |M| + |c0| + |c1| + 1 ≤ |c2| * t := by
      have := (div_le_iff₀ hc2_pos).mp ht2
      linarith
    have hval : (γ t).1 idx = c0 + c1 * t + c2 * t ^ 2 := by
      dsimp only [γ, wt, idx, c0, c1, c2]
      have hsub : n - 1 - (n - 1 - d) = d := by omega
      rw [hsub]; ring
    rw [hval]
    have htri : |c2| * t ^ 2 - (|c0| + |c1| * t) ≤ |c0 + c1 * t + c2 * t ^ 2| := by
      have h1 : |c2 * t ^ 2| - |c0 + c1 * t| ≤ |c0 + c1 * t + c2 * t ^ 2| := by
        have := abs_sub_abs_le_abs_sub (c2 * t ^ 2) (-(c0 + c1 * t))
        have hrew : c2 * t ^ 2 - -(c0 + c1 * t) = c0 + c1 * t + c2 * t ^ 2 := by ring
        rw [hrew, abs_neg] at this
        exact this
      have h2 : |c2 * t ^ 2| = |c2| * t ^ 2 := by
        rw [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ t by linarith)]
      have h3 : |c0 + c1 * t| ≤ |c0| + |c1| * t := by
        calc |c0 + c1 * t| ≤ |c0| + |c1 * t| := abs_add_le _ _
          _ = |c0| + |c1| * t := by rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t by linarith)]
      linarith
    have hquad : |M| + 1 ≤ |c2| * t ^ 2 - (|c0| + |c1| * t) := by
      have h1 : |c0| + |c1| * t ≤ (|c0| + |c1|) * t := by
        have := abs_nonneg c0
        nlinarith
      have h2 : (|M| + |c0| + |c1| + 1) * t ≤ |c2| * t ^ 2 := by
        nlinarith
      have h3 : |M| + 1 ≤ (|M| + 1) * t := by
        have := abs_nonneg M
        nlinarith
      linarith
    have hMle : M ≤ |M| := le_abs_self M
    linarith
