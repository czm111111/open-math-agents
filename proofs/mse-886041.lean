import OMAStatements.S_mse_886041
import Mathlib

-- Problem: mse-886041, the sum of the largest divisors at most k equals the number of distinct
-- products in the k times m multiplication table (m = k! or m = lcm(1..k)).
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Let m be divisible by every d in [1, k]. Then beta(., k) has period m. A number x in
-- [1, k m] is a product i * j with i <= k and j <= m exactly when x <= beta(x, k) * m. Writing
-- x = n + t m with n in [1, m] gives beta(x, k) = beta(n, k), and the condition becomes
-- t < beta(n, k). So the table has exactly sum over n in [1, m] of beta(n, k) entries.

open OMA.S_mse_886041

lemma a (n k : ℕ) : beta n k ≤ k := Nat.findGreatest_le k

lemma g {n k d : ℕ} (hk : d ≤ k) (hd : d ∣ n) : d ≤ beta n k :=
  Nat.le_findGreatest (P := fun d => d ∣ n) hk hd

lemma l (n k : ℕ) (hk : 1 ≤ k) : beta n k ∣ n :=
  Nat.findGreatest_spec (P := fun d => d ∣ n) hk (one_dvd n)

lemma b (n k : ℕ) (hk : 1 ≤ k) : 1 ≤ beta n k := g hk (one_dvd n)

private lemma beta_add_period (n k m q : ℕ) (hk : 1 ≤ k)
    (hm : ∀ d, 1 ≤ d → d ≤ k → d ∣ m) :
    beta (n + q * m) k = beta n k := by
  have periodic {d : ℕ} (lower : 1 ≤ d) (upper : d ≤ k) :
      d ∣ n + q * m ↔ d ∣ n :=
    Nat.dvd_add_left (dvd_mul_of_dvd_right (hm d lower upper) q)
  apply le_antisymm
  · exact g (a _ _) ((periodic (b _ _ hk) (a _ _)).mp (l _ _ hk))
  · exact g (a _ _) ((periodic (b _ _ hk) (a _ _)).mpr (l _ _ hk))

lemma s (k m : ℕ) (hk : 1 ≤ k) :
    table k m = (Finset.Icc 1 (k * m)).filter (fun x => x ≤ beta x k * m) := by
  ext x
  unfold table
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter,
    Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨⟨hi1, hik⟩, hj1, hjm⟩, rfl⟩
    have hb : i ≤ beta (i * j) k := g hik (dvd_mul_right i j)
    exact ⟨⟨Nat.mul_pos hi1 hj1, Nat.mul_le_mul hik hjm⟩, Nat.mul_le_mul hb hjm⟩
  · rintro ⟨⟨hx1, _⟩, hxb⟩
    have hb1 := b x k hk
    have hbd := l x k hk
    exact ⟨beta x k, x / beta x k,
      ⟨⟨hb1, a x k⟩, Nat.div_pos (Nat.le_of_dvd hx1 hbd) hb1, Nat.div_le_of_le_mul hxb⟩,
      Nat.mul_div_cancel' hbd⟩

lemma o (k m : ℕ) (hk : 1 ≤ k) (hm : ∀ d, 1 ≤ d → d ≤ k → d ∣ m) :
    divisorSum k m = (table k m).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [divisorSum, table]
  rw [s k m hk]
  have hS : divisorSum k m
      = ((Finset.range m).sigma (fun r => Finset.range (beta (r + 1) k))).card := by
    rw [Finset.card_sigma]
    simp [divisorSum]
  rw [hS]
  apply Finset.card_bij (fun (x : Σ _ : ℕ, ℕ) _ => x.1 + 1 + x.2 * m)
  · rintro ⟨r, t⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    obtain ⟨hr, ht⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [beta_add_period _ _ _ _ hk hm]
    have hbk := a (r + 1) k
    have h1 : (t + 1) * m ≤ beta (r + 1) k * m := Nat.mul_le_mul_right _ ht
    have h2 : beta (r + 1) k * m ≤ k * m := Nat.mul_le_mul_right _ hbk
    have h3 : (t + 1) * m = t * m + m := by ring
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  · rintro ⟨r₁, q₁⟩ h₁ ⟨r₂, q₂⟩ h₂ e
    simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    change r₁ + 1 + q₁ * m = r₂ + 1 + q₂ * m at e
    have e' : r₁ + q₁ * m = r₂ + q₂ * m := by omega
    have residues := congrArg (fun z => z % m) e'
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1,
      Nat.mod_eq_of_lt h₂.1] at residues
    subst r₂
    have quotients : q₁ * m = q₂ * m := by omega
    have hq : q₁ = q₂ := (Nat.mul_right_cancel_iff hm0).mp quotients
    subst q₂
    rfl
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    let r := (x - 1) % m
    let q := (x - 1) / m
    have hxq : r + 1 + q * m = x := by
      have division : r + q * m = x - 1 := by
        simpa [r, q, Nat.mul_comm] using Nat.mod_add_div (x - 1) m
      omega
    have hb : beta (r + 1) k = beta x k := by rw [← hxq, beta_add_period _ _ _ _ hk hm]
    have hq : q * m < beta x k * m := by omega
    exact ⟨⟨r, q⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm0),
        Finset.mem_range.mpr (hb.symm ▸ Nat.lt_of_mul_lt_mul_right hq)⟩, hxq⟩

theorem OMA.solution : type_of% @OMA.S_mse_886041.main := by
  intro k hk
  refine ⟨o k _ hk fun d hd1 hdk => Nat.dvd_factorial hd1 hdk,
    o k _ hk fun d hd1 hdk => ?_⟩
  unfold period
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hd1, hdk⟩)

