import Mathlib

/-!
# Master Euler-Product, Linear, Quadratic & Unitary Primorial Convex Hulls

Using hyperbolic separated convexity for `g(t) = log (cosh t)`, this module proves that primorials
`P_r = ∏_{i=1}^r p_i` are the exact lower convex-hull vertices of:
- Arbitrary `k`-th power Jordan–Dedekind Euler products `(J_k(n)/n^k, ψ_k(n)/n^k)` (`primorial_convex_hull_euler_prod`)
- Linear `(φ(n)/n, ψ(n)/n)` and `(φ(n)/n, σ₁(n)/n)` (`primorial_convex_hull_sigma_nat`, facets `P₂ = 6`, `P₃ = 30`)
- Quadratic `(φ(n)σ₁(n)/n², σ₂(n)/n²)` (`primorial_convex_hull_quadratic_ratio`, facets `P₀ = 1`, `P₁ = 2`, `P₂ = 6`)
- Unitary `(φ*(n)/n, σ*(n)/n)` (`primorial_convex_hull_unitary_ratio`)
-/

namespace PrimorialConvexHulls

/-! ### Part 1: Hyperbolic Convexity Master Lemma (`g(t) = log (cosh t)`) -/

private noncomputable def logCosh (t : ℝ) : ℝ := Real.log (Real.cosh t)

private lemma logCosh_zero : logCosh 0 = 0 := by simp [logCosh]

private lemma logCosh_neg (t : ℝ) : logCosh (-t) = logCosh t := by
  simp [logCosh, Real.cosh_neg]

private lemma logCosh_nonneg (t : ℝ) : 0 ≤ logCosh t :=
  Real.log_nonneg (Real.one_le_cosh t)

private lemma hasDerivAt_logCosh (t : ℝ) :
    HasDerivAt logCosh (Real.sinh t / Real.cosh t) t := by
  have hpos : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
  change HasDerivAt (fun y => Real.log (Real.cosh y)) (Real.sinh t / Real.cosh t) t
  exact (Real.hasDerivAt_cosh t).log hpos

private lemma tanh_mono : Monotone (fun t : ℝ => Real.sinh t / Real.cosh t) := by
  apply monotone_of_deriv_nonneg
  · exact Real.differentiable_sinh.div Real.differentiable_cosh fun t => ne_of_gt (Real.cosh_pos t)
  · intro t
    have hpos : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
    have hd : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
        ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / (Real.cosh t) ^ 2) t :=
      (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hpos
    rw [hd.deriv]
    have hcs := Real.cosh_sq_sub_sinh_sq t
    have hnum : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      linarith [sq (Real.cosh t), sq (Real.sinh t)]
    rw [hnum]
    positivity

/-- Increment monotonicity of `logCosh`: for `a ≤ b` and `0 ≤ d`,
`logCosh (a + d) - logCosh a ≤ logCosh (b + d) - logCosh b`. -/
private lemma logCosh_inc_mono {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    logCosh (a + d) - logCosh a ≤ logCosh (b + d) - logCosh b := by
  let f : ℝ → ℝ := (logCosh ∘ fun y => y + d) - logCosh
  have hderiv : ∀ x : ℝ, HasDerivAt f (Real.sinh (x + d) / Real.cosh (x + d) - Real.sinh x / Real.cosh x) x := by
    intro x
    have hd1 : HasDerivAt (logCosh ∘ fun y => y + d) (Real.sinh (x + d) / Real.cosh (x + d) * 1) x :=
      (hasDerivAt_logCosh (x + d)).comp x ((hasDerivAt_id x).add_const d)
    rw [mul_one] at hd1
    exact hd1.sub (hasDerivAt_logCosh x)
  have hf_mono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hderiv x).differentiableAt
    · intro x
      rw [(hderiv x).deriv]
      linarith [tanh_mono (show x ≤ x + d by linarith)]
  exact hf_mono hab

private lemma logCosh_superadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logCosh a + logCosh b ≤ logCosh (a + b) := by
  have h := logCosh_inc_mono ha hb
  rw [zero_add, logCosh_zero, sub_zero] at h
  linarith

private lemma logCosh_peel {a b m : ℝ} (ha : a ≤ m) (hb : b ≤ m) :
    logCosh a + logCosh b ≤ logCosh m + logCosh (a + b - m) := by
  have h := logCosh_inc_mono (show a + b - m ≤ a by linarith) (show 0 ≤ m - a by linarith)
  have h1 : a + b - m + (m - a) = b := by ring
  have h2 : a + (m - a) = m := by ring
  rw [h1, h2] at h
  linarith

private lemma logCosh_le_tangent_left {a b m : ℝ} (hab : a ≤ b) (hbm : b ≤ m) :
    logCosh b - logCosh a ≤ (Real.sinh m / Real.cosh m) * (b - a) := by
  let c := Real.sinh m / Real.cosh m
  let h : ℝ → ℝ := (fun y => c * y) - logCosh
  have hderiv : ∀ x : ℝ, HasDerivAt h (c - Real.sinh x / Real.cosh x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => c * y) (c * 1) x := (hasDerivAt_id x).const_mul c
    rw [mul_one] at h1
    exact h1.sub (hasDerivAt_logCosh x)
  have hmono : MonotoneOn h (Set.Iic m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic m)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm : x ≤ m := Set.mem_Iic.mp (interior_subset hx)
      rw [(hderiv x).deriv]
      linarith [tanh_mono hxm]
  have := hmono (Set.mem_Iic.mpr (le_trans hab hbm)) (Set.mem_Iic.mpr hbm) hab
  change c * a - logCosh a ≤ c * b - logCosh b at this
  linarith

private lemma logCosh_ge_tangent_right {x m : ℝ} (hmx : m ≤ x) :
    (Real.sinh m / Real.cosh m) * (x - m) ≤ logCosh x - logCosh m := by
  let c := Real.sinh m / Real.cosh m
  let h : ℝ → ℝ := logCosh - (fun y => c * y)
  have hderiv : ∀ t : ℝ, HasDerivAt h (Real.sinh t / Real.cosh t - c) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => c * y) (c * 1) t := (hasDerivAt_id t).const_mul c
    rw [mul_one] at h1
    exact (hasDerivAt_logCosh t).sub h1
  have hmono : MonotoneOn h (Set.Ici m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici m)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmt : m ≤ t := Set.mem_Ici.mp (interior_subset ht)
      rw [(hderiv t).deriv]
      linarith [tanh_mono hmt]
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hmx) hmx
  change logCosh m - c * m ≤ logCosh x - c * x at this
  linarith

private lemma logCosh_div_mono : MonotoneOn (logCosh / id) (Set.Ioi 0) := by
  have haux : ∀ x : ℝ, 0 ≤ x → logCosh x ≤ x * (Real.sinh x / Real.cosh x) := by
    intro x hx
    have h := logCosh_le_tangent_left (show (0 : ℝ) ≤ x from hx) le_rfl
    rw [logCosh_zero, sub_zero, sub_zero] at h
    linarith
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact ((Real.continuous_cosh.log fun x => ne_of_gt (Real.cosh_pos x)).continuousOn).div
      continuousOn_id fun x hx => ne_of_gt hx
  · intro x hx
    have hxpos : 0 < x := interior_subset hx
    exact ((hasDerivAt_logCosh x).div (hasDerivAt_id x) (ne_of_gt hxpos)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxpos : 0 < x := interior_subset hx
    have hd := (hasDerivAt_logCosh x).div (hasDerivAt_id x) (ne_of_gt hxpos)
    rw [hd.deriv]
    have hnum : 0 ≤ Real.sinh x / Real.cosh x * x - logCosh x * 1 := by
      linarith [haux x (le_of_lt hxpos)]
    exact div_nonneg hnum (sq_nonneg x)

private lemma logCosh_le_secant {t m : ℝ} (ht0 : 0 ≤ t) (htm : t ≤ m) (hm : 0 < m) :
    logCosh t ≤ (logCosh m / m) * t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [logCosh_zero]
  have hle : logCosh t / t ≤ logCosh m / m := logCosh_div_mono ht_pos hm htm
  have : logCosh t / t * t ≤ logCosh m / m * t := mul_le_mul_of_nonneg_right hle (le_of_lt ht_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt ht_pos)] at this

private lemma logCosh_ge_secant {t m : ℝ} (hmt : m ≤ t) (hm : 0 < m) :
    (logCosh m / m) * t ≤ logCosh t := by
  have ht_pos : 0 < t := lt_of_lt_of_le hm hmt
  have hle : logCosh m / m ≤ logCosh t / t := logCosh_div_mono hm ht_pos hmt
  have : logCosh m / m * t ≤ logCosh t / t * t := mul_le_mul_of_nonneg_right hle (le_of_lt ht_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt ht_pos)] at this

/-- Peeling lemma: for any finite set of numbers in `[0, m]`, there exist `N : ℕ` and
`r' ∈ [0, m]` with `∑ v = N * m + r'` and `∑ logCosh v ≤ N * logCosh m + logCosh r'`. -/
private lemma logCosh_finset_peel {κ : Type*} [DecidableEq κ] (m : ℝ) (hm : 0 ≤ m)
    (B : Finset κ) (v : κ → ℝ) (hB : ∀ j ∈ B, 0 ≤ v j ∧ v j ≤ m) :
    ∃ (N : ℕ) (r' : ℝ), 0 ≤ r' ∧ r' ≤ m ∧ ∑ j ∈ B, v j = (N : ℝ) * m + r' ∧
      ∑ j ∈ B, logCosh (v j) ≤ (N : ℝ) * logCosh m + logCosh r' := by
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, le_rfl, hm, by simp, by simp [logCosh_zero]⟩
  | @insert j s hjs ih =>
    have ⟨hj0, hjm⟩ := hB j (Finset.mem_insert_self j s)
    have ⟨N, r', hr0, hrm, hsum, hle⟩ := ih fun z hz => hB z (Finset.mem_insert_of_mem hz)
    by_cases hcase : v j + r' ≤ m
    · refine ⟨N, v j + r', by linarith, hcase, ?_, ?_⟩
      · rw [Finset.sum_insert hjs]; linarith
      · rw [Finset.sum_insert hjs]
        linarith [logCosh_superadd hj0 hr0]
    · refine ⟨N + 1, v j + r' - m, by linarith, by linarith, ?_, ?_⟩
      · rw [Finset.sum_insert hjs]; push_cast; linarith
      · rw [Finset.sum_insert hjs]; push_cast
        linarith [logCosh_peel hjm hrm]

/-- **Core Hyperbolic Inequality:**
For any two finite sets of nonnegative reals `A` (all `≥ m`) and `B` (all `≤ m`),
`∑ y ∈ B, logCosh y ≤ ∑ x ∈ A, logCosh x + logCosh (∑ y ∈ B, y - ∑ x ∈ A, x)`. -/
private lemma logCosh_separated_sum_le {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (m : ℝ) (hm : 0 < m)
    (hA : ∀ i ∈ A, m ≤ u i) (hB : ∀ j ∈ B, 0 ≤ v j ∧ v j ≤ m) :
    ∑ j ∈ B, logCosh (v j) ≤ ∑ i ∈ A, logCosh (u i) + logCosh (∑ j ∈ B, v j - ∑ i ∈ A, u i) := by
  classical
  set SA := ∑ i ∈ A, u i
  set SB := ∑ j ∈ B, v j
  -- Case 1: SB ≤ SA
  by_cases h1 : SB ≤ SA
  · have hB_le : ∑ j ∈ B, logCosh (v j) ≤ (logCosh m / m) * SB := by
      calc ∑ j ∈ B, logCosh (v j)
          ≤ ∑ j ∈ B, (logCosh m / m) * v j :=
            Finset.sum_le_sum fun j hj => logCosh_le_secant (hB j hj).1 (hB j hj).2 hm
        _ = (logCosh m / m) * SB := by rw [← Finset.mul_sum]
    have hA_ge : (logCosh m / m) * SA ≤ ∑ i ∈ A, logCosh (u i) := by
      calc (logCosh m / m) * SA
          = ∑ i ∈ A, (logCosh m / m) * u i := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ A, logCosh (u i) :=
            Finset.sum_le_sum fun i hi => logCosh_ge_secant (hA i hi) hm
    have hsec_nn : 0 ≤ logCosh m / m := div_nonneg (logCosh_nonneg m) (le_of_lt hm)
    have hSB_SA : (logCosh m / m) * SB ≤ (logCosh m / m) * SA := mul_le_mul_of_nonneg_left h1 hsec_nn
    linarith [logCosh_nonneg (SB - SA)]
  -- Case 2: SB - SA ≥ m
  have h1lt : SA < SB := lt_of_not_ge h1
  by_cases h2 : m ≤ SB - SA
  · have hB_le : ∑ j ∈ B, logCosh (v j) ≤ (logCosh m / m) * SB := by
      calc ∑ j ∈ B, logCosh (v j)
          ≤ ∑ j ∈ B, (logCosh m / m) * v j :=
            Finset.sum_le_sum fun j hj => logCosh_le_secant (hB j hj).1 (hB j hj).2 hm
        _ = (logCosh m / m) * SB := by rw [← Finset.mul_sum]
    have hA_ge : (logCosh m / m) * SA ≤ ∑ i ∈ A, logCosh (u i) := by
      calc (logCosh m / m) * SA
          = ∑ i ∈ A, (logCosh m / m) * u i := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ A, logCosh (u i) :=
            Finset.sum_le_sum fun i hi => logCosh_ge_secant (hA i hi) hm
    have hr_ge : (logCosh m / m) * (SB - SA) ≤ logCosh (SB - SA) := logCosh_ge_secant h2 hm
    linarith
  -- Case 3: 0 < SB - SA < m — peel B into N copies of m plus r' ∈ [0, m], then use tangent at m!
  have h2lt : SB - SA < m := lt_of_not_ge h2
  set r := SB - SA
  have hr0 : 0 ≤ r := le_of_lt (sub_pos.mpr h1lt)
  have hrm : r ≤ m := le_of_lt h2lt
  obtain ⟨N, r', hr'0, hr'm, hsum_l, hle_l⟩ := logCosh_finset_peel m (le_of_lt hm) B v hB
  -- Compare N against A.card
  by_cases hN_lt : N < A.card
  · have hN1 : (N : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast hN_lt
    have hlog_r' : logCosh r' ≤ logCosh m := by
      have hpos_d : 0 ≤ m - r' := by linarith
      have hsup := logCosh_superadd hr'0 hpos_d
      rw [show r' + (m - r') = m by ring] at hsup
      linarith [logCosh_nonneg (m - r')]
    have hA_card : (A.card : ℝ) * logCosh m ≤ ∑ i ∈ A, logCosh (u i) := by
      have : ∑ _i ∈ A, logCosh m ≤ ∑ i ∈ A, logCosh (u i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hsup := logCosh_superadd (le_of_lt hm) (show 0 ≤ u i - m by linarith [hA i hi])
        rw [show m + (u i - m) = u i by ring] at hsup
        linarith [logCosh_nonneg (u i - m)]
      simpa using this
    have hN_le : (N : ℝ) * logCosh m + logCosh r' ≤ (A.card : ℝ) * logCosh m := by
      nlinarith [logCosh_nonneg m]
    linarith [logCosh_nonneg r]
  · -- N ≥ A.card: use tangent slope `c = tanh m`!
    have hN_ge : A.card ≤ N := not_lt.mp hN_lt
    let c := Real.sinh m / Real.cosh m
    have hA_tan : (A.card : ℝ) * logCosh m + c * (SA - (A.card : ℝ) * m) ≤ ∑ i ∈ A, logCosh (u i) := by
      have hsum_tan : ∑ i ∈ A, (logCosh m + c * (u i - m)) ≤ ∑ i ∈ A, logCosh (u i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        linarith [logCosh_ge_tangent_right (hA i hi)]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
                 Finset.sum_sub_distrib] at hsum_tan
      linarith
    have hgm_le : logCosh m ≤ c * m := by
      have := logCosh_le_tangent_left (le_of_lt hm) le_rfl
      rw [logCosh_zero, sub_zero, sub_zero] at this
      exact this
    have hdiff_eq : SA - (A.card : ℝ) * m = ((N : ℝ) - (A.card : ℝ)) * m + r' - r := by
      linarith
    -- Subcase r ≤ r' vs r' < r
    by_cases hrr' : r ≤ r'
    · have h1' : logCosh r' - logCosh r ≤ c * (r' - r) := logCosh_le_tangent_left hrr' hr'm
      have hNA : (0 : ℝ) ≤ (N : ℝ) - (A.card : ℝ) := by
        have : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
        linarith
      have h2' : ((N : ℝ) - (A.card : ℝ)) * logCosh m ≤ ((N : ℝ) - (A.card : ℝ)) * (c * m) :=
        mul_le_mul_of_nonneg_left hgm_le hNA
      have hmul_eq : c * (SA - (A.card : ℝ) * m) = ((N : ℝ) - (A.card : ℝ)) * (c * m) + c * (r' - r) := by
        rw [hdiff_eq]; ring
      have hN_split : (N : ℝ) * logCosh m = (A.card : ℝ) * logCosh m + ((N : ℝ) - (A.card : ℝ)) * logCosh m := by
        ring
      linarith
    · have hrr'lt : r' < r := lt_of_not_ge hrr'
      -- Since r' < r and SA ≥ A.card * m, we must have N ≥ A.card + 1!
      have hSA_ge : (A.card : ℝ) * m ≤ SA := by
        have : ∑ _i ∈ A, m ≤ ∑ i ∈ A, u i := Finset.sum_le_sum fun i hi => hA i hi
        simpa using this
      have hN_gt : A.card < N := by
        by_contra hleN
        have hEq : N = A.card := by omega
        rw [hEq] at hdiff_eq
        linarith
      have hNA1 : (0 : ℝ) ≤ (N : ℝ) - (A.card : ℝ) - 1 := by
        have : (A.card : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_gt
        linarith
      have h1' : ((N : ℝ) - (A.card : ℝ) - 1) * logCosh m ≤ ((N : ℝ) - (A.card : ℝ) - 1) * (c * m) :=
        mul_le_mul_of_nonneg_left hgm_le hNA1
      have h2' : logCosh m - logCosh r ≤ c * (m - r) := logCosh_le_tangent_left hrm le_rfl
      have h3' : logCosh r' ≤ c * r' := by
        have := logCosh_le_tangent_left hr'0 hr'm
        rw [logCosh_zero, sub_zero, sub_zero] at this
        exact this
      have hmul_eq : c * (SA - (A.card : ℝ) * m) =
          ((N : ℝ) - (A.card : ℝ) - 1) * (c * m) + c * (m - r) + c * r' := by
        rw [hdiff_eq]; ring
      have hN_split : (N : ℝ) * logCosh m =
          (A.card : ℝ) * logCosh m + ((N : ℝ) - (A.card : ℝ) - 1) * logCosh m + logCosh m := by
        ring
      linarith

/-! ### Part 2: Dedekind's `ψ` and the Primorial Convex-Hull Theorem -/

/-- Dedekind's arithmetic function `ψ(n) = n * ∏_{p | n} (1 + 1/p)` (with `ψ(0) = 0`). -/
def dedekindPsi (n : ℕ) : ℕ :=
  if n = 0 then 0 else (n / (Nat.primeFactors n).prod id) * ∏ p ∈ n.primeFactors, (p + 1)

lemma dedekindPsi_zero : dedekindPsi 0 = 0 := rfl

lemma dedekindPsi_one : dedekindPsi 1 = 1 := by simp [dedekindPsi]

lemma dedekindPsi_cast_div (n : ℕ) (hn : n ≠ 0) :
    (dedekindPsi n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) := by
  let rad : ℕ := (Nat.primeFactors n).prod id
  have hdvd : rad ∣ n := Nat.prod_primeFactors_dvd n
  have hmul : (n / rad) * rad = n := Nat.div_mul_cancel hdvd
  have hrad_ne : (rad : ℝ) ≠ 0 := by
    have hrad_pos : 0 < rad := Nat.pos_of_ne_zero fun h0 => hn (by rw [← hmul, h0, mul_zero])
    exact_mod_cast hrad_pos.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hdef : dedekindPsi n = (n / rad) * ∏ p ∈ n.primeFactors, (p + 1) := by
    simp only [dedekindPsi, hn, ↓reduceIte, rad]
  rw [hdef]
  push_cast
  have hdiv : ((n / rad : ℕ) : ℝ) = (n : ℝ) / (rad : ℝ) := by
    have hmulR : ((n / rad : ℕ) : ℝ) * (rad : ℝ) = (n : ℝ) := by exact_mod_cast hmul
    rw [eq_div_iff hrad_ne]
    exact hmulR
  rw [hdiv]
  have hprod_eq : (∏ p ∈ n.primeFactors, ((p : ℝ) + 1)) / (rad : ℝ) =
      ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) := by
    have hrad_cast : (rad : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      simp [rad]
    rw [hrad_cast, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [add_div, div_self hp_ne]
  calc (n : ℝ) / (rad : ℝ) * (∏ p ∈ n.primeFactors, ((p : ℝ) + 1)) / (n : ℝ)
      = (∏ p ∈ n.primeFactors, ((p : ℝ) + 1)) / (rad : ℝ) := by field_simp
    _ = ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) := hprod_eq

lemma totient_cast_div (n : ℕ) (hn : n ≠ 0) :
    (Nat.totient n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := Nat.totient_eq_mul_prod_factors n
  have hR : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hQ := congr_arg (fun q : ℚ => (q : ℝ)) h
    simpa [Rat.cast_prod] using hQ
  rw [hR, mul_div_cancel_left₀ _ hnR]
  refine Finset.prod_congr rfl fun p _ => by simp [one_div]

/-- `ψ(n) ≤ σ₁(n)` for every `n : ℕ`. -/
theorem dedekindPsi_le_sigma (n : ℕ) : dedekindPsi n ≤ ArithmeticFunction.sigma 1 n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [dedekindPsi]
  | prime_pow p k hp =>
    cases k with
    | zero => simp [dedekindPsi]
    | succ j =>
      have hne : p ^ (j + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
      simp only [dedekindPsi, hne, ↓reduceIte, Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp,
          Finset.prod_singleton, id_eq, ArithmeticFunction.sigma_one_apply_prime_pow hp]
      have hdiv : p ^ (j + 1) / p = p ^ j := by
        rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
      rw [hdiv]
      have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (j + 2) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hle := Finset.sum_le_sum_of_subset (f := fun i => p ^ i) hsub
      rw [Finset.sum_pair (by omega : j ≠ j + 1), pow_succ p j] at hle
      nlinarith
  | coprime a b ha hb hc iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
    have hpsi_mul : dedekindPsi (a * b) = dedekindPsi a * dedekindPsi b := by
      have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
      have habR : ((a * b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hab0
      have hEqR : (dedekindPsi (a * b) : ℝ) / ((a * b : ℕ) : ℝ) =
          ((dedekindPsi a : ℝ) / a) * ((dedekindPsi b : ℝ) / b) := by
        rw [dedekindPsi_cast_div _ hab0, dedekindPsi_cast_div _ ha0, dedekindPsi_cast_div _ hb0,
            Nat.primeFactors_mul ha0 hb0, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hc)]
      have hcast : (dedekindPsi (a * b) : ℝ) = (dedekindPsi a : ℝ) * (dedekindPsi b : ℝ) := by
        have : ((a * b : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := by push_cast; rfl
        rw [this] at hEqR
        field_simp at hEqR
        linarith
      exact_mod_cast hcast
    rw [hpsi_mul, (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc]
    exact Nat.mul_le_mul iha ihb

/-- Hyperbolic parameterization for any `x > 1`:
letting `t = (1/2) * log ((x + 1) / (x - 1))`, we have
`1 - 1/x = exp (-t) / cosh t` and `1 + 1/x = exp t / cosh t`. -/
private noncomputable def artanhInv (x : ℝ) : ℝ := (1 / 2) * Real.log ((x + 1) / (x - 1))

private lemma artanhInv_pos {x : ℝ} (hx : 1 < x) : 0 < artanhInv x := by
  unfold artanhInv
  have h1 : 1 < (x + 1) / (x - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have := Real.log_pos h1
  linarith

private lemma artanhInv_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    artanhInv y ≤ artanhInv x := by
  unfold artanhInv
  have hle : (y + 1) / (y - 1) ≤ (x + 1) / (x - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hpos : 0 < (y + 1) / (y - 1) := div_pos (by linarith) (by linarith)
  linarith [Real.log_le_log hpos hle]

private lemma one_sub_inv_eq_exp_div_cosh {x : ℝ} (hx : 1 < x) :
    1 - 1 / x = Real.exp (-artanhInv x) / Real.cosh (artanhInv x) := by
  set t := artanhInv x
  have hpos_num : 0 < x + 1 := by linarith
  have hpos_den : 0 < x - 1 := by linarith
  have hexp2t : Real.exp (2 * t) = (x + 1) / (x - 1) := by
    have : 2 * t = Real.log ((x + 1) / (x - 1)) := by simp only [t, artanhInv]; ring
    rw [this, Real.exp_log (div_pos hpos_num hpos_den)]
  have hexp_sq : Real.exp t * Real.exp t = (x + 1) / (x - 1) := by
    rw [← Real.exp_add, show t + t = 2 * t by ring, hexp2t]
  have hcosh : Real.cosh t = (Real.exp t + Real.exp (-t)) / 2 := Real.cosh_eq t
  rw [hcosh, Real.exp_neg]
  have het : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
  have hxne : x ≠ 0 := by linarith
  have hxm : x - 1 ≠ 0 := by linarith
  have h1 : (Real.exp t)⁻¹ / ((Real.exp t + (Real.exp t)⁻¹) / 2) = 2 / (Real.exp t * Real.exp t + 1) := by
    field_simp
  rw [h1, hexp_sq]
  field_simp
  ring

private lemma one_add_inv_eq_exp_div_cosh {x : ℝ} (hx : 1 < x) :
    1 + 1 / x = Real.exp (artanhInv x) / Real.cosh (artanhInv x) := by
  set t := artanhInv x
  have hpos_num : 0 < x + 1 := by linarith
  have hpos_den : 0 < x - 1 := by linarith
  have hexp2t : Real.exp (2 * t) = (x + 1) / (x - 1) := by
    have : 2 * t = Real.log ((x + 1) / (x - 1)) := by simp only [t, artanhInv]; ring
    rw [this, Real.exp_log (div_pos hpos_num hpos_den)]
  have hexp_sq : Real.exp t * Real.exp t = (x + 1) / (x - 1) := by
    rw [← Real.exp_add, show t + t = 2 * t by ring, hexp2t]
  have hcosh : Real.cosh t = (Real.exp t + Real.exp (-t)) / 2 := Real.cosh_eq t
  rw [hcosh, Real.exp_neg]
  have het : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
  have hxne : x ≠ 0 := by linarith
  have hxm : x - 1 ≠ 0 := by linarith
  have h1 : Real.exp t / ((Real.exp t + (Real.exp t)⁻¹) / 2) = 2 * (Real.exp t * Real.exp t) / (Real.exp t * Real.exp t + 1) := by
    field_simp
  rw [h1, hexp_sq]
  field_simp
  ring

/-- **Master Euler-Product Primorial Convex-Hull Theorem (arbitrary exponent `k ≥ 1`):**
Whenever every prime factor of `P` absent from `n` is `≤` every prime factor of `n`
absent from `P` (automatic for every primorial `P = P_r` and every `n ≥ 1`),
```
  (∏_{p|n} (1 - 1/p^k)) / (∏_{p|P} (1 - 1/p^k)) +
  (∏_{p|n} (1 + 1/p^k)) / (∏_{p|P} (1 + 1/p^k)) ≥ 2.
``` -/
theorem primorial_convex_hull_euler_prod (P n k : ℕ) (hk : 1 ≤ k)
    (hsep : ∀ p ∈ P.primeFactors, ∀ q ∈ n.primeFactors, p ∉ n.primeFactors → q ∉ P.primeFactors → p ≤ q) :
    2 ≤ (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ k)) /
          (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ k)) +
        (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ k)) /
          (∏ p ∈ P.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ k)) := by
  classical
  set A := P.primeFactors \ n.primeFactors
  set B := n.primeFactors \ P.primeFactors
  set C := P.primeFactors ∩ n.primeFactors
  have hP_split : P.primeFactors = C ∪ A := by
    ext p; simp only [C, A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hn_split : n.primeFactors = C ∪ B := by
    ext p; simp only [C, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisjA : Disjoint C A := by
    rw [Finset.disjoint_left]; intro p hpC hpA
    exact (Finset.mem_sdiff.mp hpA).2 (Finset.mem_inter.mp hpC).2
  have hdisjB : Disjoint C B := by
    rw [Finset.disjoint_left]; intro p hpC hpB
    exact (Finset.mem_sdiff.mp hpB).2 (Finset.mem_inter.mp hpC).1
  have hpow_gt1 : ∀ p : ℕ, Nat.Prime p → (1 : ℝ) < (p : ℝ) ^ k := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact one_lt_pow₀ hp1 (by omega : k ≠ 0)
  have hC_sub_ne : (∏ p ∈ C, (1 - (1 : ℝ) / (p : ℝ) ^ k)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hgt := hpow_gt1 p (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)
    have : (1 : ℝ) / (p : ℝ) ^ k < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hC_add_ne : (∏ p ∈ C, (1 + (1 : ℝ) / (p : ℝ) ^ k)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hgt := hpow_gt1 p (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)
    positivity
  have hsub_ratio : (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ k)) /
        (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ k)) =
      (∏ q ∈ B, (1 - (1 : ℝ) / (q : ℝ) ^ k)) / (∏ p ∈ A, (1 - (1 : ℝ) / (p : ℝ) ^ k)) := by
    rw [hn_split, hP_split, Finset.prod_union hdisjB, Finset.prod_union hdisjA]
    exact mul_div_mul_left _ _ hC_sub_ne
  have hadd_ratio : (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ k)) /
        (∏ p ∈ P.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ k)) =
      (∏ q ∈ B, (1 + (1 : ℝ) / (q : ℝ) ^ k)) / (∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ) ^ k)) := by
    rw [hn_split, hP_split, Finset.prod_union hdisjB, Finset.prod_union hdisjA]
    exact mul_div_mul_left _ _ hC_add_ne
  rw [hsub_ratio, hadd_ratio]
  -- Parameterize every factor via `t(p) = artanhInv (p ^ k)`
  let tf : ℕ → ℝ := fun p => artanhInv ((p : ℝ) ^ k)
  have hA_gt1 : ∀ p ∈ A, (1 : ℝ) < (p : ℝ) ^ k := fun p hp =>
    hpow_gt1 p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
  have hB_gt1 : ∀ q ∈ B, (1 : ℝ) < (q : ℝ) ^ k := fun q hq =>
    hpow_gt1 q (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)
  have hprod_sub_A : ∏ p ∈ A, (1 - (1 : ℝ) / (p : ℝ) ^ k) =
      Real.exp (-(∑ p ∈ A, tf p)) / ∏ p ∈ A, Real.cosh (tf p) := by
    rw [Finset.prod_congr rfl fun p hp => one_sub_inv_eq_exp_div_cosh (hA_gt1 p hp),
        Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hprod_add_A : ∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ) ^ k) =
      Real.exp (∑ p ∈ A, tf p) / ∏ p ∈ A, Real.cosh (tf p) := by
    rw [Finset.prod_congr rfl fun p hp => one_add_inv_eq_exp_div_cosh (hA_gt1 p hp),
        Finset.prod_div_distrib, ← Real.exp_sum]
  have hprod_sub_B : ∏ q ∈ B, (1 - (1 : ℝ) / (q : ℝ) ^ k) =
      Real.exp (-(∑ q ∈ B, tf q)) / ∏ q ∈ B, Real.cosh (tf q) := by
    rw [Finset.prod_congr rfl fun q hq => one_sub_inv_eq_exp_div_cosh (hB_gt1 q hq),
        Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hprod_add_B : ∏ q ∈ B, (1 + (1 : ℝ) / (q : ℝ) ^ k) =
      Real.exp (∑ q ∈ B, tf q) / ∏ q ∈ B, Real.cosh (tf q) := by
    rw [Finset.prod_congr rfl fun q hq => one_add_inv_eq_exp_div_cosh (hB_gt1 q hq),
        Finset.prod_div_distrib, ← Real.exp_sum]
  rw [hprod_sub_A, hprod_add_A, hprod_sub_B, hprod_add_B]
  set SA := ∑ p ∈ A, tf p
  set SB := ∑ q ∈ B, tf q
  set CA := ∏ p ∈ A, Real.cosh (tf p)
  set CB := ∏ q ∈ B, Real.cosh (tf q)
  have hCA_pos : 0 < CA := Finset.prod_pos fun p _ => Real.cosh_pos _
  have hCB_pos : 0 < CB := Finset.prod_pos fun q _ => Real.cosh_pos _
  have hsum_eq :
      (Real.exp (-SB) / CB) / (Real.exp (-SA) / CA) + (Real.exp SB / CB) / (Real.exp SA / CA) =
        2 * (CA * Real.cosh (SB - SA) / CB) := by
    have h1 : Real.exp (-(SB - SA)) = Real.exp SA / Real.exp SB := by
      rw [show -(SB - SA) = SA - SB by ring, Real.exp_sub]
    rw [Real.cosh_eq, h1, Real.exp_sub, Real.exp_neg, Real.exp_neg]
    have heA : Real.exp SA ≠ 0 := ne_of_gt (Real.exp_pos SA)
    have heB : Real.exp SB ≠ 0 := ne_of_gt (Real.exp_pos SB)
    have hCAne : CA ≠ 0 := ne_of_gt hCA_pos
    have hCBne : CB ≠ 0 := ne_of_gt hCB_pos
    field_simp
    ring
  rw [hsum_eq]
  suffices hlog : ∑ q ∈ B, logCosh (tf q) ≤ ∑ p ∈ A, logCosh (tf p) + logCosh (SB - SA) by
    have hCB_eq : Real.log CB = ∑ q ∈ B, logCosh (tf q) := by
      simp only [CB, logCosh]
      exact Real.log_prod fun q _ => ne_of_gt (Real.cosh_pos _)
    have hCA_eq : Real.log CA = ∑ p ∈ A, logCosh (tf p) := by
      simp only [CA, logCosh]
      exact Real.log_prod fun p _ => ne_of_gt (Real.cosh_pos _)
    have hprod_le : CB ≤ CA * Real.cosh (SB - SA) := by
      rw [← Real.log_le_log_iff hCB_pos (mul_pos hCA_pos (Real.cosh_pos _)),
          Real.log_mul (ne_of_gt hCA_pos) (ne_of_gt (Real.cosh_pos _)),
          hCB_eq, hCA_eq]
      exact hlog
    have h1 : 1 ≤ CA * Real.cosh (SB - SA) / CB := (one_le_div hCB_pos).mpr hprod_le
    linarith
  by_cases hBne : B.Nonempty
  · set m := B.sup' hBne tf
    have hm_pos : 0 < m := by
      rcases hBne with ⟨q0, hq0⟩
      exact lt_of_lt_of_le (artanhInv_pos (hB_gt1 q0 hq0)) (Finset.le_sup' tf hq0)
    have hB_bd : ∀ q ∈ B, 0 ≤ tf q ∧ tf q ≤ m := fun q hq =>
      ⟨le_of_lt (artanhInv_pos (hB_gt1 q hq)), Finset.le_sup' tf hq⟩
    have hA_bd : ∀ p ∈ A, m ≤ tf p := by
      intro p hp
      rw [Finset.sup'_le_iff]
      intro q hq
      have hp_le_q : p ≤ q := hsep p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
        (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).2
      have hpow_le : (p : ℝ) ^ k ≤ (q : ℝ) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) (by exact_mod_cast hp_le_q) k
      exact artanhInv_anti (hA_gt1 p hp) hpow_le
    exact logCosh_separated_sum_le A B tf tf m hm_pos hA_bd hB_bd
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    rw [hBne]
    simp only [Finset.sum_empty]
    have h1 : 0 ≤ ∑ p ∈ A, logCosh (tf p) := Finset.sum_nonneg fun p _ => logCosh_nonneg _
    linarith [logCosh_nonneg (SB - SA)]

/-- **Main Theorem (Exact Primorial Lower Convex Hull for `(φ/n, ψ/n)`):**
Whenever every prime factor of `P` absent from `n` is `≤` every prime factor of `n`
absent from `P` (which holds automatically for every primorial `P = P_k` and every `n ≥ 1`),
```
  (φ(n)/n) / (φ(P)/P) + (ψ(n)/n) / (ψ(P)/P) ≥ 2.
``` -/
theorem primorial_convex_hull_ratio (P n : ℕ) (hP : P ≠ 0) (hn : n ≠ 0)
    (hsep : ∀ p ∈ P.primeFactors, ∀ q ∈ n.primeFactors, p ∉ n.primeFactors → q ∉ P.primeFactors → p ≤ q) :
    2 ≤ ((Nat.totient n : ℝ) / n) / ((Nat.totient P : ℝ) / P) +
        ((dedekindPsi n : ℝ) / n) / ((dedekindPsi P : ℝ) / P) := by
  rw [totient_cast_div n hn, totient_cast_div P hP,
      dedekindPsi_cast_div n hn, dedekindPsi_cast_div P hP]
  simpa using primorial_convex_hull_euler_prod P n 1 le_rfl hsep

/-- Integer form of the Primorial Convex-Hull Theorem for `φ` and `ψ`:
`2 * (φ(P) * ψ(P)) * n ≤ P * (ψ(P) * φ(n) + φ(P) * ψ(n))`. -/
theorem primorial_convex_hull_psi_nat (P n : ℕ) (hP : P ≠ 0)
    (hsep : ∀ p ∈ P.primeFactors, ∀ q ∈ n.primeFactors, p ∉ n.primeFactors → q ∉ P.primeFactors → p ≤ q) :
    2 * (Nat.totient P * dedekindPsi P) * n ≤
      P * (dedekindPsi P * Nat.totient n + Nat.totient P * dedekindPsi n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hrat := primorial_convex_hull_ratio P n hP hn hsep
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hphiP : (0 : ℝ) < (Nat.totient P : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hP)
  have hpsiP : (0 : ℝ) < (dedekindPsi P : ℝ) := by
    have h1 : 0 < dedekindPsi P := by
      simp only [dedekindPsi, hP, ↓reduceIte]
      have hdvd : (Nat.primeFactors P).prod id ∣ P := Nat.prod_primeFactors_dvd P
      have hrad_pos : 0 < (Nat.primeFactors P).prod id :=
        Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      have hdiv_pos : 0 < P / (Nat.primeFactors P).prod id :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hdvd) hrad_pos
      exact Nat.mul_pos hdiv_pos (Finset.prod_pos fun p _ => Nat.succ_pos p)
    exact_mod_cast h1
  have hmul : 2 * ((Nat.totient P : ℝ) * (dedekindPsi P : ℝ)) * (n : ℝ) ≤
      (P : ℝ) * ((dedekindPsi P : ℝ) * (Nat.totient n : ℝ) + (Nat.totient P : ℝ) * (dedekindPsi n : ℝ)) := by
    have hdenom : 0 < ((Nat.totient P : ℝ) / P) * ((dedekindPsi P : ℝ) / P) * (P : ℝ) * (n : ℝ) := by
      positivity
    have h1 := mul_le_mul_of_nonneg_right hrat (le_of_lt hdenom)
    have hPne : (P : ℝ) ≠ 0 := ne_of_gt hPpos
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hphiNe : (Nat.totient P : ℝ) ≠ 0 := ne_of_gt hphiP
    have hpsiNe : (dedekindPsi P : ℝ) ≠ 0 := ne_of_gt hpsiP
    have hsimp_l : 2 * ((Nat.totient P : ℝ) / P * ((dedekindPsi P : ℝ) / P) * P * n) =
        (2 * (Nat.totient P * dedekindPsi P) * n) / P := by field_simp
    have hsimp_r : (((Nat.totient n : ℝ) / n) / ((Nat.totient P : ℝ) / P) +
        ((dedekindPsi n : ℝ) / n) / ((dedekindPsi P : ℝ) / P)) *
        ((Nat.totient P : ℝ) / P * ((dedekindPsi P : ℝ) / P) * P * n) =
        dedekindPsi P * Nat.totient n + Nat.totient P * dedekindPsi n := by field_simp
    rw [hsimp_l, hsimp_r] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hPpos)
    rw [mul_div_cancel₀ _ hPne] at h2
    linarith
  exact_mod_cast hmul

/-- Integer form of the Primorial Convex-Hull Theorem for `φ` and `σ₁`:
`2 * (φ(P) * ψ(P)) * n ≤ P * (ψ(P) * φ(n) + φ(P) * σ₁(n))`. -/
theorem primorial_convex_hull_sigma_nat (P n : ℕ) (hP : P ≠ 0)
    (hsep : ∀ p ∈ P.primeFactors, ∀ q ∈ n.primeFactors, p ∉ n.primeFactors → q ∉ P.primeFactors → p ≤ q) :
    2 * (Nat.totient P * dedekindPsi P) * n ≤
      P * (dedekindPsi P * Nat.totient n + Nat.totient P * ArithmeticFunction.sigma 1 n) := by
  have h1 := primorial_convex_hull_psi_nat P n hP hsep
  have h2 := dedekindPsi_le_sigma n
  calc 2 * (Nat.totient P * dedekindPsi P) * n
      ≤ P * (dedekindPsi P * Nat.totient n + Nat.totient P * dedekindPsi n) := h1
    _ ≤ P * (dedekindPsi P * Nat.totient n + Nat.totient P * ArithmeticFunction.sigma 1 n) :=
        Nat.mul_le_mul_left P (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)

/-- Facet 3 (`P₂ = 6`): `4 * n ≤ 6 * φ(n) + σ₁(n)` (exact equality at `n = 6` and all `n = 6p`, `p ≥ 5` prime). -/
theorem four_mul_self_le_six_mul_totient_add_sigma (n : ℕ) :
    4 * n ≤ 6 * Nat.totient n + ArithmeticFunction.sigma 1 n := by
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  have hsep : ∀ p ∈ (6 : ℕ).primeFactors, ∀ q ∈ n.primeFactors,
      p ∉ n.primeFactors → q ∉ (6 : ℕ).primeFactors → p ≤ q := by
    intro p hp q hq _ hq6
    rw [hpf6] at hp hq6
    have hp_le3 : p ≤ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> omega
    have hq_ge5 : 5 ≤ q := by
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      by_contra hlt
      have hq2 := hq_pr.two_le
      have hlt5 : q < 5 := by omega
      interval_cases q
      · exact hq6 (by decide)
      · exact hq6 (by decide)
      · norm_num at hq_pr
    omega
  have h := primorial_convex_hull_sigma_nat 6 n (by omega) hsep
  have hphi6 : Nat.totient 6 = 2 := by decide
  have hpsi6 : dedekindPsi 6 = 12 := by
    simp only [dedekindPsi, show (6 : ℕ) ≠ 0 by omega, ↓reduceIte, hpf6]
    simp
  rw [hphi6, hpsi6] at h
  omega

/-- Facet 4 (`P₃ = 30`): `24 * n ≤ 45 * φ(n) + 5 * σ₁(n)` (exact equality at `n = 30` and all `n = 30p`, `p ≥ 7` prime). -/
theorem twentyfour_mul_self_le_fortyfive_mul_totient_add_five_mul_sigma (n : ℕ) :
    24 * n ≤ 45 * Nat.totient n + 5 * ArithmeticFunction.sigma 1 n := by
  have hpf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two,
        Nat.Prime.primeFactors Nat.prime_three,
        Nat.Prime.primeFactors Nat.prime_five]
    rfl
  have hsep : ∀ p ∈ (30 : ℕ).primeFactors, ∀ q ∈ n.primeFactors,
      p ∉ n.primeFactors → q ∉ (30 : ℕ).primeFactors → p ≤ q := by
    intro p hp q hq _ hq30
    rw [hpf30] at hp hq30
    have hp_le5 : p ≤ 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> omega
    have hq_ge7 : 7 ≤ q := by
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      by_contra hlt
      have hq2 := hq_pr.two_le
      have hlt7 : q < 7 := by omega
      interval_cases q
      · exact hq30 (by decide)
      · exact hq30 (by decide)
      · norm_num at hq_pr
      · exact hq30 (by decide)
      · norm_num at hq_pr
    omega
  have h := primorial_convex_hull_sigma_nat 30 n (by omega) hsep
  have hphi30 : Nat.totient 30 = 8 := by decide
  have hpsi30 : dedekindPsi 30 = 72 := by
    simp only [dedekindPsi, show (30 : ℕ) ≠ 0 by omega, ↓reduceIte, hpf30]
    simp
  rw [hphi30, hpsi30] at h
  omega


/-! ### Part 4: Track 3B Generalizations — Quadratic `(φ·σ₁, σ₂)` Hull, Unitary `(φ*, σ*)` Hull, and Sharp Bounds -/

/-- `n^2 * ∏_{p|n} (1 + 1/p^2) ≤ σ₂(n)` for every `n ≠ 0`. -/
lemma prod_one_add_inv_sq_le_sigma_two (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ 2) ≤ (ArithmeticFunction.sigma 2 n : ℝ) / (n : ℝ) ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact absurd rfl hn
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ j =>
      have hne : p ^ (j + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp, Finset.prod_singleton,
          ArithmeticFunction.sigma_apply_prime_pow hp]
      have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (j + 2) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hle_nat := Finset.sum_le_sum_of_subset (f := fun i => p ^ (i * 2)) hsub
      rw [Finset.sum_pair (by omega : j ≠ j + 1)] at hle_nat
      have hle_R : ((p ^ (j * 2) + p ^ ((j + 1) * 2) : ℕ) : ℝ) ≤
          ((∑ i ∈ Finset.range (j + 2), p ^ (i * 2) : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hden_pos : (0 : ℝ) < ((p ^ (j + 1) : ℕ) : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos]
      have hEq : (1 + (1 : ℝ) / (p : ℝ) ^ 2) * ((p ^ (j + 1) : ℕ) : ℝ) ^ 2 =
          ((p ^ (j * 2) + p ^ ((j + 1) * 2) : ℕ) : ℝ) := by
        push_cast
        have hpne : (p : ℝ) ≠ 0 := ne_of_gt hppos
        rw [pow_mul, pow_mul, pow_succ]
        field_simp
        ring
      rw [hEq]
      exact hle_R
  | coprime a b ha hb hc iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [Nat.primeFactors_mul ha0 hb0, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hc),
        (ArithmeticFunction.isMultiplicative_sigma (k := 2)).map_mul_of_coprime hc]
    have h1 := iha ha0
    have h2 := ihb hb0
    have hnn1 : 0 ≤ ∏ p ∈ a.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ 2) :=
      Finset.prod_nonneg fun p _ => by positivity
    have hnn2 : 0 ≤ (ArithmeticFunction.sigma 2 b : ℝ) / (b : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul h1 h2 (Finset.prod_nonneg fun p _ => by positivity) (by positivity)
    have hcast : ((ArithmeticFunction.sigma 2 a * ArithmeticFunction.sigma 2 b : ℕ) : ℝ) / ((a * b : ℕ) : ℝ) ^ 2 =
        ((ArithmeticFunction.sigma 2 a : ℝ) / (a : ℝ) ^ 2) * ((ArithmeticFunction.sigma 2 b : ℝ) / (b : ℝ) ^ 2) := by
      push_cast; ring
    linarith

/-- Quadratic (`k = 2`) Primorial Convex-Hull Theorem for `(φ(n) * σ₁(n) / n^2, σ₂(n) / n^2)`:
whenever differing prime factors of `P` and `n` satisfy `p ≤ q`,
```
  2 ≤ (φ(n)*σ₁(n)/n^2) / (∏_{p|P} (1 - 1/p^2)) + (σ₂(n)/n^2) / (∏_{p|P} (1 + 1/p^2)).
``` -/
theorem primorial_convex_hull_quadratic_ratio (P n : ℕ) (hn : n ≠ 0)
    (hsep : ∀ p ∈ P.primeFactors, ∀ q ∈ n.primeFactors, p ∉ n.primeFactors → q ∉ P.primeFactors → p ≤ q) :
    2 ≤ (((Nat.totient n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ)) / (n : ℝ) ^ 2) /
          (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) +
        ((ArithmeticFunction.sigma 2 n : ℝ) / (n : ℝ) ^ 2) /
          (∏ p ∈ P.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ 2)) := by
  have hmain := primorial_convex_hull_euler_prod P n 2 (by omega) hsep
  have hJ2_eq : ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2) =
      ((Nat.totient n : ℝ) * (dedekindPsi n : ℝ)) / (n : ℝ) ^ 2 := by
    have h1 : ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2) =
        (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) * (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => by ring
    rw [h1, ← totient_cast_div n hn, ← dedekindPsi_cast_div n hn]
    ring
  have hJ2_le : ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2) ≤
      ((Nat.totient n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ)) / (n : ℝ) ^ 2 := by
    rw [hJ2_eq]
    have hpsi : (dedekindPsi n : ℝ) ≤ (ArithmeticFunction.sigma 1 n : ℝ) := by
      exact_mod_cast dedekindPsi_le_sigma n
    have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hphi : (0 : ℝ) ≤ (Nat.totient n : ℝ) := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpsi hphi) hn2
  have hsig2_le := prod_one_add_inv_sq_le_sigma_two n hn
  have hden1_pos : 0 < ∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (1 : ℝ) / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hden2_pos : 0 < ∏ p ∈ P.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ 2) :=
    Finset.prod_pos fun p _ => by positivity
  have hd1 := div_le_div_of_nonneg_right hJ2_le (le_of_lt hden1_pos)
  have hd2 := div_le_div_of_nonneg_right hsig2_le (le_of_lt hden2_pos)
  linarith

/-- Quadratic Facet 1 (`P₀ = 1`): `2 * n^2 ≤ φ(n) * σ₁(n) + σ₂(n)`. -/
theorem two_mul_sq_le_totient_mul_sigma_add_sigma_two (n : ℕ) :
    2 * n ^ 2 ≤ Nat.totient n * ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 2 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h := primorial_convex_hull_quadratic_ratio 1 n hn (by simp)
  simp only [Nat.primeFactors_one, Finset.prod_empty, div_one] at h
  have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hn2pos)
  have hR : 2 * (n : ℝ) ^ 2 ≤ (Nat.totient n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ) +
      (ArithmeticFunction.sigma 2 n : ℝ) := by
    have hn2ne : (n : ℝ) ^ 2 ≠ 0 := ne_of_gt hn2pos
    field_simp at hmul
    linarith
  exact_mod_cast hR

/-- Quadratic Facet 2 (`P₁ = 2`): `15 * n^2 ≤ 10 * (φ(n) * σ₁(n)) + 6 * σ₂(n)`. -/
theorem fifteen_mul_sq_le_ten_mul_totient_mul_sigma_add_six_mul_sigma_two (n : ℕ) :
    15 * n ^ 2 ≤ 10 * (Nat.totient n * ArithmeticFunction.sigma 1 n) + 6 * ArithmeticFunction.sigma 2 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsep : ∀ p ∈ (2 : ℕ).primeFactors, ∀ q ∈ n.primeFactors,
      p ∉ n.primeFactors → q ∉ (2 : ℕ).primeFactors → p ≤ q := by
    intro p hp q hq _ _
    rw [Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hp
    rw [hp]
    exact (Nat.prime_of_mem_primeFactors hq).two_le
  have h := primorial_convex_hull_quadratic_ratio 2 n hn hsep
  rw [Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton, Finset.prod_singleton] at h
  have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hR : 15 * (n : ℝ) ^ 2 ≤ 10 * ((Nat.totient n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ)) +
      6 * (ArithmeticFunction.sigma 2 n : ℝ) := by
    norm_num at h
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hn2pos)
    have hn2ne : (n : ℝ) ^ 2 ≠ 0 := ne_of_gt hn2pos
    field_simp at hmul
    linarith
  exact_mod_cast hR

/-- Quadratic Facet 3 (`P₂ = 6`): `100 * n^2 ≤ 75 * (φ(n) * σ₁(n)) + 36 * σ₂(n)`. -/
theorem hundred_mul_sq_le_seventyfive_mul_totient_mul_sigma_add_thirtysix_mul_sigma_two (n : ℕ) :
    100 * n ^ 2 ≤ 75 * (Nat.totient n * ArithmeticFunction.sigma 1 n) + 36 * ArithmeticFunction.sigma 2 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  have hsep : ∀ p ∈ (6 : ℕ).primeFactors, ∀ q ∈ n.primeFactors,
      p ∉ n.primeFactors → q ∉ (6 : ℕ).primeFactors → p ≤ q := by
    intro p hp q hq _ hq6
    rw [hpf6] at hp hq6
    have hp_le3 : p ≤ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> omega
    have hq_ge5 : 5 ≤ q := by
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      by_contra hlt
      have hq2 := hq_pr.two_le
      have hlt5 : q < 5 := by omega
      interval_cases q
      · exact hq6 (by decide)
      · exact hq6 (by decide)
      · norm_num at hq_pr
    omega
  have h := primorial_convex_hull_quadratic_ratio 6 n hn hsep
  rw [hpf6] at h
  have hprod_sub : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - (1 : ℝ) / (p : ℝ) ^ 2) = 2 / 3 := by norm_num
  have hprod_add : ∏ p ∈ ({2, 3} : Finset ℕ), (1 + (1 : ℝ) / (p : ℝ) ^ 2) = 25 / 18 := by norm_num
  rw [hprod_sub, hprod_add] at h
  have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hR : 100 * (n : ℝ) ^ 2 ≤ 75 * ((Nat.totient n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ)) +
      36 * (ArithmeticFunction.sigma 2 n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hn2pos)
    have hn2ne : (n : ℝ) ^ 2 ≠ 0 := ne_of_gt hn2pos
    field_simp at hmul
    linarith
  exact_mod_cast hR

/-- Multilinear convex-combination lifting lemma: any linear lower bound holding for every
squarefree sub-product `∏_{p ∈ T} (1 ± 1/p)` (`T ⊆ S`) automatically lifts to every damped
product `∏_{p ∈ S} (1 ± θ(p)/p)` with `θ(p) ∈ [0, 1]` (in particular unitary `φ*(n)/n` and `σ*(n)/n`). -/
lemma euler_prod_convex_comb (S : Finset ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ p ∈ S, 0 ≤ θ p ∧ θ p ≤ 1) :
    ∀ (a b c : ℝ),
      (∀ T ⊆ S, c ≤ a * (∏ p ∈ T, (1 - (1 : ℝ) / (p : ℝ))) + b * (∏ p ∈ T, (1 + (1 : ℝ) / (p : ℝ)))) →
      c ≤ a * (∏ p ∈ S, (1 - θ p / (p : ℝ))) + b * (∏ p ∈ S, (1 + θ p / (p : ℝ))) := by
  induction S using Finset.induction_on with
  | empty =>
    intro a b c hc
    simpa using hc ∅ (Finset.Subset.refl ∅)
  | @insert p s hps ih =>
    intro a b c hc
    have ⟨ht0, ht1⟩ := hθ p (Finset.mem_insert_self p s)
    have hθs : ∀ q ∈ s, 0 ≤ θ q ∧ θ q ≤ 1 := fun q hq => hθ q (Finset.mem_insert_of_mem hq)
    have h_without := ih hθs a b c fun T hT => hc T (Finset.Subset.trans hT (Finset.subset_insert p s))
    have h_with := ih hθs (a * (1 - (1 : ℝ) / (p : ℝ))) (b * (1 + (1 : ℝ) / (p : ℝ))) c fun T hT => by
      have hpT : p ∉ T := fun hp => hps (hT hp)
      have hsub : insert p T ⊆ insert p s := Finset.insert_subset_insert p hT
      have h1 := hc (insert p T) hsub
      rw [Finset.prod_insert hpT, Finset.prod_insert hpT] at h1
      linarith
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    set Psub := ∏ q ∈ s, (1 - θ q / (q : ℝ))
    set Padd := ∏ q ∈ s, (1 + θ q / (q : ℝ))
    have hdecomp :
        a * ((1 - θ p / (p : ℝ)) * Psub) + b * ((1 + θ p / (p : ℝ)) * Padd) =
          (1 - θ p) * (a * Psub + b * Padd) +
          θ p * (a * (1 - (1 : ℝ) / (p : ℝ)) * Psub + b * (1 + (1 : ℝ) / (p : ℝ)) * Padd) := by
      ring
    rw [hdecomp]
    nlinarith

/-- Unitary Primorial Convex-Hull Theorem: for every `P ≠ 0` whose prime factors precede all
other primes (every primorial `P = P_k`) and every `n ≠ 0`,
```
  (φ*(n)/n) / (φ(P)/P) + (σ*(n)/n) / (ψ(P)/P) ≥ 2.
``` -/
theorem primorial_convex_hull_unitary_ratio (P n : ℕ) (hP : P ≠ 0) (_hn : n ≠ 0)
    (hprim : ∀ p ∈ P.primeFactors, ∀ q : ℕ, Nat.Prime q → q ∉ P.primeFactors → p ≤ q) :
    2 ≤ (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ (n.factorization p))) / ((Nat.totient P : ℝ) / P) +
        (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ (n.factorization p))) / ((dedekindPsi P : ℝ) / P) := by
  let θ : ℕ → ℝ := fun p => (p : ℝ) / (p : ℝ) ^ (n.factorization p)
  have hθ : ∀ p ∈ n.primeFactors, 0 ≤ θ p ∧ θ p ≤ 1 := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hexp : 1 ≤ n.factorization p := by
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact Nat.Prime.factorization_pos_of_dvd hp_pr _hn hdvd
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ (n.factorization p) :=
            pow_le_pow_right₀ (by exact_mod_cast hp_pr.one_le) hexp
  have hrew1 : ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ (n.factorization p)) =
      ∏ p ∈ n.primeFactors, (1 - θ p / (p : ℝ)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp only [θ]
    field_simp
  have hrew2 : ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ (n.factorization p)) =
      ∏ p ∈ n.primeFactors, (1 + θ p / (p : ℝ)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp only [θ]
    field_simp
  rw [hrew1, hrew2]
  have hgoal_rew :
      (∏ p ∈ n.primeFactors, (1 - θ p / (p : ℝ))) / ((Nat.totient P : ℝ) / P) +
      (∏ p ∈ n.primeFactors, (1 + θ p / (p : ℝ))) / ((dedekindPsi P : ℝ) / P) =
        ((Nat.totient P : ℝ) / P)⁻¹ * (∏ p ∈ n.primeFactors, (1 - θ p / (p : ℝ))) +
        ((dedekindPsi P : ℝ) / P)⁻¹ * (∏ p ∈ n.primeFactors, (1 + θ p / (p : ℝ))) := by
    ring
  rw [hgoal_rew]
  refine euler_prod_convex_comb n.primeFactors θ hθ
    (((Nat.totient P : ℝ) / P)⁻¹) (((dedekindPsi P : ℝ) / P)⁻¹) 2 ?_
  intro T hT
  -- Construct `d = ∏ p ∈ T, p` with `d.primeFactors = T`
  let d := ∏ p ∈ T, p
  have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hT hp)
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT_pr p hp).ne_zero
  have hd_pf : d.primeFactors = T := by
    ext q
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      obtain ⟨p, hpT, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
      have hp_pr := hT_pr p hpT
      have hEq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp
      rwa [hEq]
    · intro hqT
      exact ⟨hT_pr q hqT, Finset.dvd_prod_of_mem _ hqT, hd_ne⟩
  have hsep_d : ∀ p ∈ P.primeFactors, ∀ q ∈ d.primeFactors,
      p ∉ d.primeFactors → q ∉ P.primeFactors → p ≤ q := by
    intro p hp q hq _ hqP
    exact hprim p hp q (Nat.prime_of_mem_primeFactors hq) hqP
  have hrat := primorial_convex_hull_ratio P d hP hd_ne hsep_d
  rw [totient_cast_div d hd_ne, dedekindPsi_cast_div d hd_ne, hd_pf] at hrat
  linarith [show ((Nat.totient P : ℝ) / P)⁻¹ * (∏ p ∈ T, (1 - (1 : ℝ) / (p : ℝ))) =
              (∏ p ∈ T, (1 - (1 : ℝ) / (p : ℝ))) / ((Nat.totient P : ℝ) / P) by ring,
            show ((dedekindPsi P : ℝ) / P)⁻¹ * (∏ p ∈ T, (1 + (1 : ℝ) / (p : ℝ))) =
              (∏ p ∈ T, (1 + (1 : ℝ) / (p : ℝ))) / ((dedekindPsi P : ℝ) / P) by ring]


end PrimorialConvexHulls
