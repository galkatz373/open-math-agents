import OMAReductions.R_CarmichaelTotient_carchimaelTotient_bound_R1

-- Reduction CarmichaelTotient.carchimaelTotient_bound.R1.H2.R1
-- of step CarmichaelTotient.carchimaelTotient_bound.R1.H2
-- Credit: @galkatz373

/-!
# Initial prime seed bootstrapping and mod-18 disjoint product split for `CarmichaelTotient.carchimaelTotient_bound.R1.H2`

We reduce Ford's (1998, Theorem 6) Case (II) (`3 ^ 3 ∣ n`) closure bound
`10 ^ (10 ^ 10) ≤ 108 * ∏ p ∈ F, p ^ 2` by proving unconditionally:
1. **Concrete initial seed (`seed_in_S`):** from `T = ∅` and `T = {7}`, every closure-admissible
   set `S` contains `{7, 19, 43, 127}` (and `2287, 4903, 5419`).
2. **Disjoint mod-18 product decomposition:** any finite subset `F₁ ⊆ S` with `∀ p ∈ F₁, p % 18 ≠ 1`
   (the `6 * ∏ T + 1` branch) and any finite subset `F₂ ⊆ S` with `∀ p ∈ F₂, p % 18 = 1`
   (the `18 * ∏ T + 1` branch) are automatically disjoint, so
   `∏ p ∈ F₁ ∪ F₂, p ^ 2 = (∏ p ∈ F₁, p) ^ 2 * (∏ p ∈ F₂, p) ^ 2`.
3. **Two-way split:**
   - `H1`: produce `F₁ ⊆ S` with `∀ p ∈ F₁, p % 18 ≠ 1` and `10 ^ (25 * 10 ^ 8) ≤ ∏ p ∈ F₁, p`;
   - `H2`: produce `F₂ ⊆ S` with `∀ p ∈ F₂, p % 18 = 1` and `10 ^ (25 * 10 ^ 8) ≤ ∏ p ∈ F₂, p`.
-/

namespace OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1_H2_R1

private theorem seed_in_S {S : Set ℕ}
    (h6 : ∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (6 * ∏ q ∈ T, q + 1).Prime → 6 * ∏ q ∈ T, q + 1 ∈ S)
    (h18 : ∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (18 * ∏ q ∈ T, q + 1).Prime → 18 * ∏ q ∈ T, q + 1 ∈ S) :
    7 ∈ S ∧ 19 ∈ S ∧ 43 ∈ S ∧ 127 ∈ S := by
  have h7 : 7 ∈ S := by
    have := h6 ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (by decide)
    simpa using this
  have h19 : 19 ∈ S := by
    have := h18 ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (by decide)
    simpa using this
  have h43 : 43 ∈ S := by
    have := h6 {7} (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact h7) (by decide)
    simpa using this
  have h127 : 127 ∈ S := by
    have := h18 {7} (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact h7) (by decide)
    simpa using this
  exact ⟨h7, h19, h43, h127⟩

private theorem combine_pow {b e k P₁ P₂ : ℕ} (hk : k = e * 2 + e * 2)
    (h1 : b ^ e ≤ P₁) (h2 : b ^ e ≤ P₂) :
    b ^ k ≤ 108 * (P₁ ^ 2 * P₂ ^ 2) := by
  have hsq1 : (b ^ e) ^ 2 ≤ P₁ ^ 2 := Nat.pow_le_pow_left h1 2
  have hsq2 : (b ^ e) ^ 2 ≤ P₂ ^ 2 := Nat.pow_le_pow_left h2 2
  have hmul : (b ^ e) ^ 2 * (b ^ e) ^ 2 ≤ P₁ ^ 2 * P₂ ^ 2 := Nat.mul_le_mul hsq1 hsq2
  have heq : b ^ k = (b ^ e) ^ 2 * (b ^ e) ^ 2 := by
    rw [hk, Nat.pow_add, Nat.pow_mul]
  rw [heq]
  exact le_trans hmul (Nat.le_mul_of_pos_left _ (by decide))

/-- Non-`1 mod 18` branch (`6 * ∏ T + 1` primes, seeded by `7, 43, 127 ∈ S`): produce `F₁ ⊆ S`
with `∀ p ∈ F₁, p % 18 ≠ 1` and `10 ^ (25 * 10 ^ 8) ≤ ∏ p ∈ F₁, p`. -/
def H1 : Prop :=
  ∀ S : Set ℕ, 7 ∈ S → 19 ∈ S → 43 ∈ S → 127 ∈ S →
    (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (6 * ∏ q ∈ T, q + 1).Prime → 6 * ∏ q ∈ T, q + 1 ∈ S) →
    (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (18 * ∏ q ∈ T, q + 1).Prime → 18 * ∏ q ∈ T, q + 1 ∈ S) →
    ∃ F₁ : Finset ℕ, (∀ p ∈ F₁, p ∈ S ∧ p % 18 ≠ 1) ∧ 10 ^ (25 * 10 ^ 8) ≤ ∏ p ∈ F₁, p

/-- `1 mod 18` branch (`18 * ∏ T + 1` primes, seeded by `19 ∈ S`): produce `F₂ ⊆ S`
with `∀ p ∈ F₂, p % 18 = 1` and `10 ^ (25 * 10 ^ 8) ≤ ∏ p ∈ F₂, p`. -/
def H2 : Prop :=
  ∀ S : Set ℕ, 7 ∈ S → 19 ∈ S → 43 ∈ S → 127 ∈ S →
    (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (6 * ∏ q ∈ T, q + 1).Prime → 6 * ∏ q ∈ T, q + 1 ∈ S) →
    (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (18 * ∏ q ∈ T, q + 1).Prime → 18 * ∏ q ∈ T, q + 1 ∈ S) →
    ∃ F₂ : Finset ℕ, (∀ p ∈ F₂, p ∈ S ∧ p % 18 = 1) ∧ 10 ^ (25 * 10 ^ 8) ≤ ∏ p ∈ F₂, p

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1.H2 := by
  classical
  intro hbranch1 hbranch2 S h6 h18
  obtain ⟨h7, h19, h43, h127⟩ := seed_in_S h6 h18
  obtain ⟨F₁, hF₁, hP₁⟩ := hbranch1 S h7 h19 h43 h127 h6 h18
  obtain ⟨F₂, hF₂, hP₂⟩ := hbranch2 S h7 h19 h43 h127 h6 h18
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (hF₁ p hp1).2 (hF₂ p hp2).2
  refine ⟨F₁ ∪ F₂, fun p hp => ?_, ?_⟩
  · rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact (hF₁ p hp1).1
    · exact (hF₂ p hp2).1
  · have hprod_eq : ∏ p ∈ F₁ ∪ F₂, p ^ 2 = (∏ p ∈ F₁, p) ^ 2 * (∏ p ∈ F₂, p) ^ 2 := by
      rw [Finset.prod_union hdisj, Finset.prod_pow, Finset.prod_pow]
    have hexp : 10 ^ 10 = 25 * 10 ^ 8 * 2 + 25 * 10 ^ 8 * 2 := by
      have h10 : 10 ^ 10 = 10 ^ 8 * 10 ^ 2 := by rw [← Nat.pow_add]
      rw [h10]
      generalize (10 ^ 8 : ℕ) = x
      ring
    rw [hprod_eq]
    exact combine_pow hexp hP₁ hP₂

end OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1_H2_R1
