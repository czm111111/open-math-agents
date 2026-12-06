import OMAReductions.R_OeisA109671_conjecture_R2

/-!
Larsen's Theorem 3.5 and Lemma 3.13 turn a focusing prefix ending at
a multiple of three into arbitrarily long scaled copies. The bounds
for the reversed prefix adapt the proof of tripling in the parent
reduction by @perturbedmuffin, with its earlier credits.

The finite seed at 2268 is Larsen's B(5) from the table on p. 237.
The remaining hypothesis concerns primes from seven onward.
Source: https://www.fq.math.ca/Papers/58-3/larsen021620.pdf
-/

-- Credit: @czm111111
namespace OMA.R_OeisA109671_conjecture_R2_H1_R1

open OeisA109671 Finset
open OMA.R_OeisA109671_conjecture_R2 (a_even a_odd a_dyadic)

private theorem firstValue : a 1 = 1 := by rw [a.eq_def]; decide

private theorem parity (n : ℕ) : a n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [a.eq_def]
        decide
      rw [a_even, ih k (by omega)]
      split <;> split <;> omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [firstValue]
      have hp := ih (2 * k - 1) (by omega)
      have hq := ih k (by omega)
      rw [a_odd k hk]
      generalize hx : a (2 * k - 1) = x at hp ⊢
      generalize hy : a k = y at hq ⊢
      have hshift : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
      have hprev : (2 * k - 1) % 3 = (2 * (k % 3) + 2) % 3 := by omega
      have hnext : (2 * k + 1) % 3 = (2 * (k % 3) + 1) % 3 := by omega
      rw [hprev] at hp
      rw [hnext]
      have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hc with h | h | h <;> simp [h] at hp hq ⊢ <;> split <;> omega


/-- One focus certificate provides scaled copies of lengths tending to infinity. -/
theorem similarOfFocus {p n : ℕ} (hp : 1 < p) (hn : 0 < n) (hm : 3 ∣ n)
    (hcenter : a n + 1 = p)
    (hfocus : ∀ i < n-1, 2 * a (n-(i+1)) ≤ (∑ t ∈ range i, a (n-(t+1))) + 2) :
    ∀ N : ℕ, ∃ B : ℕ, ∀ k : ℕ, 0 < k → k < N → a (B+k) = p*a k := by
  let prefixSum (s : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, s i

  have prefixSucc (s : ℕ → ℕ) (k : ℕ) :
      prefixSum s (k + 1) = prefixSum s k + s k := by
    exact sum_range_succ s k

  have oddSumLe (s t : ℕ → ℕ) (k : ℕ)
      (h : ∀ i < k, s i = t (2 * i + 1)) :
      prefixSum s k ≤ prefixSum t (2 * k) := by
    induction k with
    | zero => simp [prefixSum]
    | succ k ih =>
      rw [prefixSucc, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        prefixSucc, prefixSucc, h k (by omega)]
      have hle := ih fun i hi => h i (by omega)
      omega

  let Focus (s : ℕ → ℕ) (m : ℕ) : Prop :=
    ∀ i < m, 2 * s i ≤ prefixSum s i + 2

  have focusInterleave {s t : ℕ → ℕ} {m n : ℕ}
      (hs : Focus s m) (hn : n ≤ 2 * m + 1)
      (hseed : t 0 = 1) (heven : ∀ j < m, s j = t (2 * j + 1))
      (hstep : ∀ j, 2 * j + 2 < n → t (2 * j + 2) ≤ t (2 * j) + t (2 * j + 1)) :
      Focus t n := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · cases k with
        | zero => simp [hseed, prefixSum]
        | succ k =>
          have hi' : 2 * k + 2 < n := by omega
          have hk : k < m := by omega
          have hf := ih (2 * k) (by omega) (by omega)
          have hg := hs k hk
          rw [heven k hk] at hg
          have hle := oddSumLe s t k fun j hj => heven j (by omega)
          have ht := hstep k hi'
          rw [Nat.mul_succ, prefixSucc t (2 * k + 1), prefixSucc t (2 * k)]
          omega
      · have hk : k < m := by omega
        have hf := hs k hk
        have ht := oddSumLe s t k fun j hj => heven j (by omega)
        rw [heven k hk] at hf
        rw [prefixSucc]
        omega

  let reverseBlock (n i : ℕ) : ℕ := a (n - (i + 1))

  -- Reading the old block backward bounds the new odd terms by the remaining budget.
  have firstDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
      (hfocus : Focus (reverseBlock n) (n - 1)) :
      reverseBlock (2 * n) 0 = 1 := by
    have bound (j : ℕ) (hj : j < n) :
        a (2 * j + 1) ≤ prefixSum (reverseBlock n) (n - 1 - j) + 2 := by
      induction j with
      | zero =>
        simpa only [Nat.mul_zero, Nat.zero_add, firstValue] using
          (show 1 ≤ prefixSum (reverseBlock n) (n - 1 - 0) + 2 by omega)
      | succ j ih =>
        have hj' : j < n := by omega
        let k := n - 1 - (j + 1)
        have eq : n - 1 - j = k + 1 := by dsimp [k]; omega
        have hk : k < n - 1 := by dsimp [k]; omega
        have ha : reverseBlock n k = a (j + 1) := by
          unfold reverseBlock
          congr 1
          dsimp [k]
          omega
        have hb := ih hj'
        rw [eq, prefixSucc, ha] at hb
        have hc := hfocus k hk
        rw [ha] at hc
        rw [a_odd (j + 1) (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
        change (if a (2 * j + 1) > a (j + 1) then a (2 * j + 1) - a (j + 1)
          else a (2 * j + 1) + a (j + 1)) ≤ prefixSum (reverseBlock n) k + 2
        split <;> omega
    have hlast := bound (n - 1) (by omega)
    rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, Nat.sub_self] at hlast
    simp only [prefixSum, sum_range_zero, Nat.zero_add] at hlast
    have hmod : (2 * n - 1) % 3 ≠ 0 := by
      obtain ⟨q, hq⟩ := hm
      omega
    have hp := parity (2 * n - 1)
    rw [if_neg hmod] at hp
    change a (2 * n - 1) = 1
    omega

  have focusDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
      (hfocus : Focus (reverseBlock n) (n - 1)) :
      Focus (reverseBlock (2 * n)) (2 * n - 1) := by
    refine focusInterleave hfocus (by omega) (firstDouble hn hm hfocus) ?_ ?_
    · intro j hj
      unfold reverseBlock
      rw [show 2 * n - (2 * j + 1 + 1) = 2 * (n - (j + 1)) by omega, a_even]
    · intro j hj
      let k := n - (j + 1)
      have hk : 0 < k := by dsimp [k]; omega
      unfold reverseBlock
      rw [show 2 * n - (2 * j + 2 + 1) = 2 * k - 1 by dsimp [k]; omega,
        show 2 * n - (2 * j + 1) = 2 * k + 1 by dsimp [k]; omega,
        show 2 * n - (2 * j + 1 + 1) = 2 * k by dsimp [k]; omega,
        a_even, a_odd k hk]
      split <;> omega

  have twice (j : ℕ) : n*2^(j+1) = 2*(n*2^j) := by rw [pow_succ]; ring
  have focusAt (j : ℕ) : Focus (reverseBlock (n*2^j)) (n*2^j-1) := by
    induction j with
    | zero => simpa using hfocus
    | succ j ih =>
      rw [twice j]
      exact focusDouble (by positivity) (dvd_mul_of_dvd_left hm _) ih
  have seed (j : ℕ) : a (n*2^(j+1)-1) = 1 := by
    rw [twice j]
    exact firstDouble (by positivity) (dvd_mul_of_dvd_left hm _) (focusAt j)
  have copies (j k : ℕ) (hk : 0 < k) (hb : k < 2^j) : a (n*2^j+k) = p*a k := by
    induction j generalizing k with
    | zero => simp at hb; omega
    | succ j prev =>
      have bound : 2^(j+1) = 2*2^j := pow_succ' 2 j
      induction k using Nat.strong_induction_on with
      | h k smaller =>
        rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
        · rw [show n*2^(j+1)+2*q = 2*(n*2^j+q) by rw [twice]; omega,
            a_even, a_even]
          exact prev q (by omega) (by omega)
        · rcases Nat.eq_zero_or_pos q with rfl | hq
          · change a (n*2^(j+1)+1) = p*a 1
            rw [twice, a_odd _ (by positivity), ← twice, seed, mul_comm n (2^j),
              a_dyadic, firstValue, mul_one]
            split <;> omega
          · rw [show n*2^(j+1)+(2*q+1) = 2*(n*2^j+q)+1 by rw [twice]; omega,
              a_odd _ (by positivity), a_odd q hq,
              show 2*(n*2^j+q)-1 = n*2^(j+1)+(2*q-1) by rw [twice]; omega,
              smaller (2*q-1) (by omega) (by omega) (by omega), prev q hq (by omega)]
            by_cases ht : a q < a (2*q-1)
            · rw [if_pos (Nat.mul_lt_mul_of_pos_left ht (by omega)), if_pos ht, Nat.mul_sub]
            · rw [if_neg (not_lt_of_ge (Nat.mul_le_mul_left p (by omega))), if_neg ht, Nat.mul_add]
  intro N
  exact ⟨n*2^N, fun k h₀ h₁ => copies N k h₀ (h₁.trans Nat.lt_two_pow_self)⟩

/-- The 5-similarity proved by Larsen's focusing seed at 2268. -/
def H1 : Prop := ∀ N : ℕ, ∃ B : ℕ, ∀ k : ℕ, 0 < k → k < N → a (B+k) = 5*a k

/-- Uniform similarity for the other odd primes in the parent hypothesis. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ N : ℕ, ∃ B : ℕ,
  ∀ k : ℕ, 0 < k → k < N → a (B+k) = p*a k

theorem main : H1 → H2 → OMA.R_OeisA109671_conjecture_R2.H1 := by
  intro h5 h7 p hp hlarge
  by_cases eq : p = 5
  · subst p
    exact h5
  · apply h7 p hp
    have h6 : ¬Nat.Prime 6 := by decide
    by_contra! small
    have hp6 : p = 6 := by omega
    exact h6 (hp6 ▸ hp)

end OMA.R_OeisA109671_conjecture_R2_H1_R1
