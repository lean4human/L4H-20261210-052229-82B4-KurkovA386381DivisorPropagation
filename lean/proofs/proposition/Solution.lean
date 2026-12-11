import Target

/-!
Proof of OEIS A386381 Conjecture 1: if `d > 0` divides `a(k)`, then `d` divides `a(k + m d)`;
in particular `a(k) ∣ a(k + m a(k))`.

Row `r` of the triangle A386363 agrees, at the interior columns, with an integer-valued polynomial
built from Newton (binomial) expansions. Reducing it modulo `d` gives a function `E d r` on the
integers. `E d (r + d) = a(d + 1) · E d r` holds by uniqueness of solutions of the difference
recursion. Taking the diagonal values gives `a(n + d) ≡ a(d + 1) · a(n) (mod d)`, and induction on
`m` finishes.

The Lean proof is adapted from
`D5.S3.Arith.Congruence.ReflectedRows.KurkovWeightedEntringerDivisibility` together with
`int_newton_of_fwdDiff_iter_eq_zero` from `D5.S3.VertexAlgebra.Analysis.IntegerNewton`, both at
60e05b8f00446405fcf3d4251896a4c004852ef7 (the-omega-institute/trureturing, Apache License 2.0).
Changes: stated against this topic's frozen `kurkovA386363` and `kurkovA386381`, which are textually
the same as the source `triangle` and `a`; auxiliary declarations carry the prefix `ku_`; and the
auxiliary polynomial definitions are marked `noncomputable` one by one.
-/

open scoped BigOperators
open Finset Polynomial Function

/-- A sequence killed by its N-th difference is its finite Newton polynomial,
also at negative integers. For N = 0 both sides are zero. -/
theorem ku_int_newton {V : Type*} [AddCommGroup V] (q : ℤ → V) (N : ℕ)
    (hq : (fwdDiff (1 : ℤ))^[N] q = 0) (m : ℤ) :
    q m = ∑ j ∈ range N,
      (Ring.choose m j : ℤ) • ((fwdDiff (1 : ℤ))^[j] q) 0 := by
  induction N generalizing q m with
  | zero =>
    have hz : q = 0 := by simpa using hq
    simp [hz]
  | succ N ih =>
    let d : ℤ → V := fwdDiff (1 : ℤ) q
    have hd : (fwdDiff (1 : ℤ))^[N] d = 0 := by
      simpa only [d, Function.iterate_succ_apply] using hq
    let p : ℤ → V := fun x => q 0 + ∑ j ∈ range N,
      (Ring.choose x (j+1) : ℤ) • ((fwdDiff (1 : ℤ))^[j] d) 0
    have hp0 : p 0 = q 0 := by simp [p]
    have hpstep (x : ℤ) : p (x+1) = p x + d x := by
      rw [ih d hd x]
      dsimp only [p]
      simp_rw [Ring.choose_succ_succ, add_smul]
      rw [sum_add_distrib]
      abel
    have hqstep (x : ℤ) : q (x+1) = q x + d x := by
      dsimp [d, fwdDiff]
      abel
    have hqp (x : ℤ) : q x = p x := by
      refine Int.induction_on x hp0.symm ?_ ?_
      · intro i hi
        rw [hqstep, hpstep, hi]
      · intro i hi
        have hi' : q ((-(i : ℤ)-1)+1) = p ((-(i : ℤ)-1)+1) := by
          simpa using hi
        rw [hqstep, hpstep] at hi'
        exact add_right_cancel hi'
    calc
      q m = p m := hqp m
      _ = (∑ j ∈ range N,
          (Ring.choose m (j+1) : ℤ) • ((fwdDiff (1 : ℤ))^[j] d) 0) + q 0 := by
        dsimp only [p]
        abel
      _ = ∑ j ∈ range (N+1),
          (Ring.choose m j : ℤ) • ((fwdDiff (1 : ℤ))^[j] q) 0 := by
        rw [sum_range_succ']
        simp only [Ring.choose_zero_right, one_smul, Function.iterate_zero, id_eq]
        congr 1

private noncomputable def ku_B (j : ℕ) : ℚ[X] := (j.factorial : ℚ)⁻¹ • descPochhammer ℚ j

private theorem ku_B_eval (j : ℕ) (x : ℤ) :
    (ku_B j).eval (x : ℚ) = (Ring.choose x j : ℤ) := by
  rw [ku_B, eval_smul, ← descPochhammer_eval_cast]
  rw [Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose]
  simp only [nsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  field_simp

private theorem ku_B_degree (j : ℕ) : (ku_B j).natDegree ≤ j := by
  exact (natDegree_smul_le _ _).trans (by rw [descPochhammer_natDegree])

private theorem ku_ext_int {p q : ℚ[X]} (h : ∀ z : ℤ, p.eval (z : ℚ) = q.eval (z : ℚ)) : p = q := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Int.cast_injective (α := ℚ))).mono
  rintro _ ⟨z, rfl⟩
  exact h z

private theorem ku_diff_vanish (p : ℚ[X]) (r : ℕ) (hr : p.natDegree < r) :
    (fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) = 0 := by
  funext z
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hr) (z : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at h ⊢
  simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, nsmul_eq_mul, mul_one,
    Pi.zero_apply] using h

private noncomputable def ku_S (N : ℤ) (p : ℚ[X]) : ℚ[X] :=
  let g := p.comp (C (N : ℚ) - X)
  ∑ j ∈ range (g.natDegree + 1),
    C (((fwdDiff (1 : ℤ))^[j] (fun z : ℤ => g.eval (z : ℚ))) 0) *
      ((ku_B (j + 1)).comp (X + 1) - C ((ku_B (j + 1)).eval 2))

private theorem ku_S_anchor (N : ℤ) (p : ℚ[X]) : (ku_S N p).eval 1 = 0 := by
  simp [ku_S, eval_finsetSum, show (1 : ℚ) + 1 = 2 by norm_num]

private theorem ku_S_difference (N x : ℤ) (p : ℚ[X]) :
    (ku_S N p).eval (x : ℚ) - (ku_S N p).eval ((x - 1 : ℤ) : ℚ) =
      p.eval ((N - x : ℤ) : ℚ) := by
  let g := p.comp (C (N : ℚ) - X)
  have hn := ku_int_newton
    (fun z : ℤ => g.eval (z : ℚ)) (g.natDegree + 1)
    (ku_diff_vanish g _ (Nat.lt_succ_self _)) x
  have hb (j : ℕ) :
      ((ku_B (j + 1)).comp (X + 1) - C ((ku_B (j + 1)).eval 2)).eval (x : ℚ) -
      ((ku_B (j + 1)).comp (X + 1) - C ((ku_B (j + 1)).eval 2)).eval ((x - 1 : ℤ) : ℚ) =
        (Ring.choose x j : ℤ) := by
    simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C]
    rw [show (x : ℚ) + 1 = ((x + 1 : ℤ) : ℚ) by push_cast; rfl,
      show ((x - 1 : ℤ) : ℚ) + 1 = (x : ℚ) by push_cast; ring,
      ku_B_eval, ku_B_eval, Ring.choose_succ_succ]
    push_cast
    ring
  dsimp only [ku_S]
  simp only [eval_finsetSum, eval_mul, eval_C, ← sum_sub_distrib, ← mul_sub, hb]
  simpa [g, zsmul_eq_mul, mul_comm] using hn.symm

private theorem ku_S_degree (N : ℤ) (p : ℚ[X]) : (ku_S N p).natDegree ≤ p.natDegree + 1 := by
  dsimp only [ku_S]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hg : (p.comp (C (N : ℚ) - X)).natDegree ≤ p.natDegree := by
    have hl : (C (N : ℚ) - X).natDegree ≤ 1 := by
      simpa using (natDegree_sub_le (C (N : ℚ)) X)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hl).trans (by simp))
  have hj' : j + 1 ≤ p.natDegree + 1 := by have := mem_range.mp hj; omega
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_comp_le.trans (by simpa using ku_B_degree (j + 1))).trans hj'
  · simp

private noncomputable def ku_IntegerValued (p : ℚ[X]) : Prop :=
  ∃ f : ℤ → ℤ, ∀ z : ℤ, p.eval (z : ℚ) = (f z : ℚ)

private theorem ku_diff_cast (f : ℤ → ℤ) (j : ℕ) (x : ℤ) :
    ((fwdDiff (1 : ℤ))^[j] (fun z : ℤ => (f z : ℚ))) x =
      (((fwdDiff (1 : ℤ))^[j] f) x : ℚ) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [iterate_succ_apply', fwdDiff, ih, Int.cast_sub]

private theorem ku_S_integerValued (N : ℤ) {p : ℚ[X]} (hp : ku_IntegerValued p) :
    ku_IntegerValued (ku_S N p) := by
  obtain ⟨f, hf⟩ := hp
  let g := p.comp (C (N : ℚ) - X)
  let F : ℤ → ℤ := fun z => f (N - z)
  have hF : (fun z : ℤ => g.eval (z : ℚ)) = fun z : ℤ => (F z : ℚ) := by
    funext z
    simpa [g, F] using hf (N - z)
  refine ⟨fun x => ∑ j ∈ range (g.natDegree + 1),
    ((fwdDiff (1 : ℤ))^[j] F) 0 *
      (Ring.choose (x + 1) (j + 1) - Ring.choose (2 : ℤ) (j + 1)), ?_⟩
  intro x
  dsimp only [ku_S]
  change (∑ j ∈ range (g.natDegree + 1),
    C (((fwdDiff (1 : ℤ))^[j] (fun z : ℤ => g.eval (z : ℚ))) 0) *
      ((ku_B (j + 1)).comp (X + 1) - C ((ku_B (j + 1)).eval 2))).eval (x : ℚ) = _
  simp only [eval_finsetSum, eval_mul, eval_C, eval_sub, eval_comp, eval_add,
    eval_X, eval_one, hF, ku_diff_cast, Int.cast_sum, Int.cast_mul, Int.cast_sub]
  apply sum_congr rfl
  intro j hj
  rw [show (x : ℚ) + 1 = ((x + 1 : ℤ) : ℚ) by push_cast; rfl, ku_B_eval]
  have h2 := ku_B_eval (j + 1) 2
  norm_num only [Int.cast_ofNat] at h2
  rw [h2]

private noncomputable def ku_Integral (p : ℚ[X]) : Prop :=
  ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = p

private theorem ku_factorial_integral (j : ℕ) {p : ℚ[X]}
    (hd : p.natDegree ≤ j) (hp : ku_IntegerValued p) :
    ku_Integral ((j.factorial : ℚ) • p) := by
  obtain ⟨f, hf⟩ := hp
  have hfun : (fun z : ℤ => p.eval (z : ℚ)) = fun z : ℤ => (f z : ℚ) := funext hf
  refine ⟨∑ i ∈ range (j + 1),
    C ((((fwdDiff (1 : ℤ))^[i] f) 0) * (j.factorial / i.factorial : ℕ)) *
      descPochhammer ℤ i, ?_⟩
  apply ku_ext_int
  intro z
  have hn := ku_int_newton
    (fun z : ℤ => p.eval (z : ℚ)) (j + 1)
    (ku_diff_vanish p _ (by omega)) z
  rw [hfun] at hn
  simp only [ku_diff_cast, zsmul_eq_mul] at hn
  simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, descPochhammer_map,
    eval_finsetSum, eval_mul, eval_C, Int.coe_castRingHom, Int.cast_mul,
    Int.cast_natCast, eval_smul, smul_eq_mul]
  rw [hn, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ j := by have := mem_range.mp hi; omega
  have he : (j.factorial / i.factorial : ℕ) * i.factorial = j.factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')
  have hc : ((j.factorial / i.factorial : ℕ) : ℚ) * i.factorial = j.factorial := by
    exact_mod_cast he
  rw [← descPochhammer_eval_cast, Polynomial.eval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose]
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  calc
    _ = (((fwdDiff (1 : ℤ))^[i] f) 0 : ℚ) *
      (((j.factorial / i.factorial : ℕ) : ℚ) * i.factorial) * (Ring.choose z i : ℤ) := by ring
    _ = _ := by rw [hc]; ring

private noncomputable def ku_Q (N : ℤ) : ℕ → ℚ[X]
  | 0 => 1
  | j + 1 => ku_S N (ku_Q (N - 1) j)

private theorem ku_Q_degree (N : ℤ) (j : ℕ) : (ku_Q N j).natDegree ≤ j := by
  induction j generalizing N with
  | zero => simp [ku_Q]
  | succ j ih => exact (ku_S_degree N _).trans (Nat.succ_le_succ (ih (N - 1)))

private theorem ku_Q_integerValued (N : ℤ) (j : ℕ) : ku_IntegerValued (ku_Q N j) := by
  induction j generalizing N with
  | zero => exact ⟨fun _ => 1, by simp [ku_Q]⟩
  | succ j ih => exact ku_S_integerValued N (ih (N - 1))

private theorem ku_Q_integral (N : ℤ) (j : ℕ) :
    ku_Integral ((j.factorial : ℚ) • ku_Q N j) :=
  ku_factorial_integral j (ku_Q_degree N j) (ku_Q_integerValued N j)

private noncomputable def ku_P (r : ℕ) : ℚ[X] :=
  ∑ j ∈ range (r + 1),
    ((r.descFactorial j * kurkovA386381 (r + 1 - j) : ℕ) : ℚ) • ku_Q (r + 2) j

private theorem ku_P_integral (r : ℕ) : ku_Integral (ku_P r) := by
  let q := fun j => Classical.choose (ku_Q_integral (r + 2) j)
  have hq (j : ℕ) : (q j).map (Int.castRingHom ℚ) = (j.factorial : ℚ) • ku_Q (r + 2) j :=
    Classical.choose_spec (ku_Q_integral (r + 2) j)
  refine ⟨∑ j ∈ range (r + 1), C ((r.choose j * kurkovA386381 (r + 1 - j) : ℕ) : ℤ) * q j, ?_⟩
  simp only [ku_P, Polynomial.map_sum]
  apply sum_congr rfl
  intro j hj
  rw [Polynomial.map_mul, map_C, hq, ← smul_eq_C_mul, smul_smul]
  congr 1
  simp only [Int.coe_castRingHom]
  push_cast
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

private theorem ku_P_anchor (r : ℕ) : (ku_P r).eval 1 = (kurkovA386381 (r + 1) : ℚ) := by
  rw [ku_P, sum_range_succ']
  simp [ku_Q, eval_finsetSum, ku_S_anchor]

private theorem ku_P_difference (r : ℕ) (x : ℤ) :
    (ku_P (r + 1)).eval (x : ℚ) - (ku_P (r + 1)).eval ((x - 1 : ℤ) : ℚ) =
      (r + 1 : ℚ) * (ku_P r).eval (((r : ℤ) + 3 - x : ℤ) : ℚ) := by
  rw [ku_P, sum_range_succ']
  simp only [eval_add, eval_smul, smul_eq_mul, ku_Q, eval_one,
    Nat.descFactorial_zero, one_mul, Nat.sub_zero, mul_one]
  rw [show ∀ u v c : ℚ, (u + c) - (v + c) = u - v by intros; ring]
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, ← sum_sub_distrib, ← mul_sub, ku_S_difference]
  simp only [ku_P, eval_finsetSum, eval_smul, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [Nat.succ_descFactorial_succ]
  have hn : r + 1 + 1 - (j + 1) = r + 1 - j := by omega
  simp only [hn, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hN : (r : ℤ) + 1 + 2 - 1 = (r : ℤ) + 2 := by ring
  have hX : ((r : ℤ) + 1 + 2 - x : ℤ) = (r : ℤ) + 3 - x := by ring
  rw [hN, hX]
  ring

private noncomputable def ku_rowPoly (r : ℕ) : ℤ[X] := Classical.choose (ku_P_integral r)

private theorem ku_rowPoly_cast_eval (r : ℕ) (x : ℤ) :
    (((ku_rowPoly r).eval x : ℤ) : ℚ) = (ku_P r).eval (x : ℚ) := by
  have h := Classical.choose_spec (ku_P_integral r)
  rw [← h, eval_intCast_map]
  rfl

private theorem ku_rowPoly_anchor (r : ℕ) : (ku_rowPoly r).eval 1 = (kurkovA386381 (r + 1) : ℤ) := by
  have h := ku_P_anchor r
  have hc := ku_rowPoly_cast_eval r 1
  norm_num only [Int.cast_one] at hc
  rw [← hc] at h
  exact_mod_cast h

private theorem ku_rowPoly_difference (r : ℕ) (x : ℤ) :
    (ku_rowPoly (r + 1)).eval x - (ku_rowPoly (r + 1)).eval (x - 1) =
      (r + 1 : ℤ) * (ku_rowPoly r).eval ((r : ℤ) + 3 - x) := by
  have h := ku_P_difference r x
  simp only [← ku_rowPoly_cast_eval] at h
  exact_mod_cast h

private theorem ku_rowPoly_zero (x : ℤ) : (ku_rowPoly 0).eval x = 1 := by
  have h := ku_rowPoly_cast_eval 0 x
  norm_num [ku_P, ku_Q, kurkovA386381, kurkovA386363] at h
  exact_mod_cast h

private theorem ku_triangle_last (r : ℕ) : kurkovA386381 (r + 2) = kurkovA386363 (r + 2) (r + 1) := by
  simp [kurkovA386381, kurkovA386363]

private theorem ku_rowPoly_interior (r k : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r + 1) :
    (ku_rowPoly r).eval (k : ℤ) = (kurkovA386363 (r + 2) k : ℤ) := by
  induction r generalizing k with
  | zero =>
    have : k = 1 := by omega
    subst k
    norm_num [ku_rowPoly_zero, kurkovA386363]
  | succ r ih =>
    induction k using Nat.strong_induction_on with
    | h k ik =>
      by_cases h1 : k = 1
      · subst k
        simpa [kurkovA386381, kurkovA386363] using ku_rowPoly_anchor (r + 1)
      have hk2 : 2 ≤ k := by omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
      have he := ku_rowPoly_difference r (2 + j)
      have hp := ik (1 + j) (by omega) (by omega) (by omega)
      have hq := ih (r + 1 - j) (by omega) (by omega)
      have hx : (r : ℤ) + 3 - (2 + j) = ((r + 1 - j : ℕ) : ℤ) := by
        have hj : j ≤ r + 1 := by omega
        rw [Nat.cast_sub hj]
        push_cast
        ring
      rw [hx, show (2 : ℤ) + j - 1 = ((1 + j : ℕ) : ℤ) by push_cast; ring,
        hp, hq] at he
      have hs : kurkovA386363 (r + 1 + 2) (2 + j) =
          kurkovA386363 (r + 1 + 2) (1 + j) + (r + 1) * kurkovA386363 (r + 2) (r + 1 - j) := by
        have h1 : r + 2 - 1 = r + 1 := by omega
        have h2 : r + 2 - (j + 1) = r + 1 - j := by omega
        simpa only [h1, h2, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using kurkovA386363.eq_4 (r + 2) j
      rw [hs]
      push_cast
      linear_combination he

private theorem ku_rowPoly_diagonal (r : ℕ) :
    (ku_rowPoly r).eval (r + 1 : ℤ) = (kurkovA386381 (r + 2) : ℤ) := by
  rw [ku_triangle_last]
  exact_mod_cast ku_rowPoly_interior r (r + 1) (by omega) le_rfl

private noncomputable def ku_E (d r : ℕ) (x : ℤ) : ZMod d :=
  (ku_rowPoly r).eval₂ (Int.castRingHom (ZMod d)) (x : ZMod d)

private theorem ku_E_period (d r : ℕ) (x : ℤ) : ku_E d r (x + d) = ku_E d r x := by
  simp only [ku_E, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

private theorem ku_E_cast (d r : ℕ) (x : ℤ) :
    ku_E d r x = (((ku_rowPoly r).eval x : ℤ) : ZMod d) :=
  eval₂_at_apply (Int.castRingHom (ZMod d)) x

private theorem ku_E_anchor (d r : ℕ) : ku_E d r 1 = (kurkovA386381 (r + 1) : ZMod d) := by
  rw [ku_E_cast, ku_rowPoly_anchor]
  simp only [Int.cast_natCast]

private theorem ku_E_diagonal (d r : ℕ) : ku_E d r (r + 1) = (kurkovA386381 (r + 2) : ZMod d) := by
  rw [ku_E_cast, ku_rowPoly_diagonal]
  simp only [Int.cast_natCast]

private theorem ku_E_difference (d r : ℕ) (x : ℤ) :
    ku_E d (r + 1) x - ku_E d (r + 1) (x - 1) =
      (r + 1 : ZMod d) * ku_E d r ((r : ℤ) + 3 - x) := by
  have h := congrArg (Int.castRingHom (ZMod d)) (ku_rowPoly_difference r x)
  simp only [ku_E_cast]
  simpa using h

private theorem ku_integer_difference_ext {V : Type*} [AddCommGroup V] (f g : ℤ → V)
    (ha : f 1 = g 1)
    (hd : ∀ x, f x - f (x - 1) = g x - g (x - 1)) : ∀ x, f x = g x := by
  have h0 : f 0 = g 0 := by
    have h := hd 1
    norm_num only [sub_self] at h
    rw [ha] at h
    exact sub_right_inj.mp h
  intro x
  refine Int.induction_on x h0 ?_ ?_
  · intro i hi
    have h := hd (i + 1)
    rw [show (i : ℤ) + 1 - 1 = i by ring, hi] at h
    exact sub_left_inj.mp h
  · intro i hi
    have h := hd (-(i : ℤ))
    rw [hi] at h
    exact sub_right_inj.mp h

private theorem ku_E_shift (d : ℕ) (hd : 0 < d) (r : ℕ) (x : ℤ) :
    ku_E d (r + d) x = (kurkovA386381 (d + 1) : ZMod d) * ku_E d r x := by
  induction r generalizing x with
  | zero =>
    have he (y : ℤ) : ku_E d d y - ku_E d d (y - 1) = 0 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simpa [ZMod.natCast_self] using ku_E_difference (t + 1) t y
    have hz (y : ℤ) : ku_E d 0 y = 1 := by simp [ku_E, ku_rowPoly_zero]
    simp only [Nat.zero_add]
    rw [hz, mul_one]
    apply ku_integer_difference_ext (fun y => ku_E d d y) (fun _ => (kurkovA386381 (d + 1) : ZMod d))
    · exact ku_E_anchor d d
    · intro y
      rw [he, sub_self]
  | succ r ih =>
    have ha : ku_E d (r + 1 + d) 1 = (kurkovA386381 (d + 1) : ZMod d) * ku_E d (r + 1) 1 := by
      calc
        _ = (kurkovA386381 (r + d + 2) : ZMod d) := by rw [ku_E_anchor]; congr 2 <;> omega
        _ = ku_E d (r + d) ((r : ℤ) + 1 + d) := by
          convert (ku_E_diagonal d (r + d)).symm using 1 <;> push_cast <;> congr 1 <;> ring
        _ = (kurkovA386381 (d + 1) : ZMod d) * ku_E d r ((r : ℤ) + 1 + d) := ih _
        _ = (kurkovA386381 (d + 1) : ZMod d) * ku_E d r ((r : ℤ) + 1) := by rw [ku_E_period]
        _ = _ := by rw [ku_E_diagonal, ku_E_anchor]
    apply ku_integer_difference_ext (fun y => ku_E d (r + 1 + d) y)
      (fun y => (kurkovA386381 (d + 1) : ZMod d) * ku_E d (r + 1) y) ha
    intro y
    have hs : r + 1 + d = (r + d) + 1 := by omega
    rw [hs, ku_E_difference, ih, ← mul_sub, ku_E_difference]
    push_cast
    rw [ZMod.natCast_self, add_zero]
    have hx : (r : ℤ) + d + 3 - y = ((r : ℤ) + 3 - y) + d := by ring
    rw [hx, ku_E_period]
    ring

private theorem ku_sequence_shift (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    (kurkovA386381 (n + d) : ZMod d) = (kurkovA386381 (d + 1) : ZMod d) * (kurkovA386381 n : ZMod d) := by
  by_cases h1 : n = 1
  · subst n
    simp [kurkovA386381, kurkovA386363, Nat.add_comm]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
  have h := ku_E_shift d hd r ((r : ℤ) + 1 + d)
  rw [ku_E_period d r] at h
  have hl : ku_E d (r + d) ((r : ℤ) + 1 + d) = (kurkovA386381 (2 + r + d) : ZMod d) := by
    have hx : (r : ℤ) + 1 + d = ((r + d : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hx, ku_E_diagonal]
    congr 2 <;> omega
  rw [hl, ku_E_diagonal] at h
  simpa only [Nat.add_comm 2 r] using h

private theorem ku_divisor_propagation (k m d : ℕ) (hd : 0 < d) (h : d ∣ kurkovA386381 k) :
    d ∣ kurkovA386381 (k + m * d) := by
  by_cases hk : k = 0
  · subst k
    have hd1 : d = 1 := Nat.dvd_one.mp (by simpa [kurkovA386381, kurkovA386363] using h)
    simp [hd1]
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply (ZMod.natCast_eq_zero_iff _ d).mp
    have hs := ku_sequence_shift d (k + m * d) hd (by omega)
    have hz := (ZMod.natCast_eq_zero_iff _ d).mpr ih
    rw [hz, mul_zero] at hs
    simpa only [Nat.succ_mul, Nat.add_assoc] using hs

private theorem ku_triangle_ge_first (n k : ℕ) (hk : 1 ≤ k) :
    kurkovA386363 (n + 1) 1 ≤ kurkovA386363 (n + 1) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [kurkovA386363.eq_4]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)

private theorem ku_a_positive (n : ℕ) : 0 < kurkovA386381 n := by
  induction n with
  | zero => norm_num [kurkovA386381, kurkovA386363]
  | succ n ih =>
    have h := ku_triangle_ge_first n (n + 1) (by omega)
    have h' : kurkovA386381 n ≤ kurkovA386381 (n + 1) := by simpa only [kurkovA386381, kurkovA386363.eq_3] using h
    exact ih.trans_le h'

/-- Conjecture 1, including its stated particular consequence. The positive
integer modulus is converted to a natural only in the nonnegative index. -/
theorem ku_result :
    (∀ (k m : ℕ) (d : ℤ), 0 < d → d ∣ (kurkovA386381 k : ℤ) →
      d ∣ (kurkovA386381 (k + m * d.toNat) : ℤ)) ∧
    (∀ k m : ℕ, kurkovA386381 k ∣ kurkovA386381 (k + m * kurkovA386381 k)) := by
  constructor
  · intro k m d hd h
    have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
    have hn : d.toNat ∣ kurkovA386381 k := by exact_mod_cast (hd' ▸ h)
    have hp := ku_divisor_propagation k m d.toNat (by omega) hn
    rw [← hd']
    exact_mod_cast hp
  · intro k m
    exact ku_divisor_propagation k m (kurkovA386381 k) (ku_a_positive k) (dvd_refl _)

theorem wishpool_solution : wishpool_target_prop := ku_result
