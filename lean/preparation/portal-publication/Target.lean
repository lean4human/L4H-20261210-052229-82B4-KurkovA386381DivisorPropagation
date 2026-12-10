import Mathlib

/-- The triangle in OEIS A386363. Only positions with column at most row are used. -/
def kurkovA386363 : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _n + 1, 0 => 0
  | n + 1, 1 => kurkovA386363 n n
  | n + 1, k + 2 => kurkovA386363 (n + 1) (k + 1) + (n - 1) * kurkovA386363 n (n - (k + 1))
termination_by n k => (n, k)

/-- The diagonal in OEIS A386381. -/
def kurkovA386381 (n : ℕ) : ℕ := kurkovA386363 n n

/-- OEIS A386381 Conjecture 1 and its stated particular case. -/
def wishpool_target_prop : Prop :=
  (∀ (k m : ℕ) (d : ℤ), 0 < d → d ∣ (kurkovA386381 k : ℤ) →
    d ∣ (kurkovA386381 (k + m * d.toNat) : ℤ)) ∧
  (∀ k m : ℕ, kurkovA386381 k ∣ kurkovA386381 (k + m * kurkovA386381 k))
