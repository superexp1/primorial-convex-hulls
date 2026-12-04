import Mathlib

/-!
# Unified Separated-Convexity Theory of Primorial Convex Hulls

This file formalizes our **Master Abstract Separated-Convexity Lemma**
(`separated_convex_sum_le`) and uses it to prove **three brand-new infinite
primorial convex-hull theorems** surfaced by `fuzlean` Track 4A:

1. **Master Abstract Separated-Convexity Theorem** (`separated_convex_sum_le`):
   For any `g : ℝ → ℝ` with `g 0 = 0`, derivative `g'` on `[0, R)` satisfying
   `0 ≤ g' 0` and `MonotoneOn g' (Set.Ico 0 R)`, any threshold `m ∈ (0, R)`,
   and any finite sets `A` (`u i ∈ [m, R)`) and `B` (`v j ∈ [0, m]`) with
   `∑ B, v - ∑ A, u < R`:
   ```
     ∑ j ∈ B, g (v j) ≤ ∑ i ∈ A, g (u i) +
       if ∑ j ∈ B, v j ≤ ∑ i ∈ A, u i then 0 else g (∑ j ∈ B, v j - ∑ i ∈ A, u i).
   ```

2. **Theorem 3 — Prime-Reciprocal Sum vs Generalized Dedekind `ψ_k` & `σ_k`**
   (`primorial_hull_Lk_psik_ratio`, with `g(t) = t - log(1 + t)`):
   For every `k ≥ 1`, every primorial `P = P_r` (more generally whenever differing
   prime factors satisfy `p ≤ q`), and every `n ≥ 1`:
   ```
     1 + ∑_{p|n} 1/p^k - ∑_{p|P} 1/p^k ≤ (∏_{p|n} (1 + 1/p^k)) / (∏_{p|P} (1 + 1/p^k)).
   ```

3. **Theorem 4 — Reciprocal / Harmonic Primorial UPPER Convex Hull**
   (`primorial_upper_hull_inv_psi_euler`, via our **Two-Curve Pinch** with
   `g(t) = t - log(2 - exp(-t))`):
   For every `k ≥ 1`, every `P, n ≠ 0`, and every real `q > 1` separating
   `P`'s absent primes (`≤ q`) from `n`'s new primes (`≥ q`) — in particular
   every primorial `P = P_r` with `q = p_{r+1}`:
   ```
     (q^k + 1) * (∏_{p|P} (1 + 1/p^k)) / (∏_{p|n} (1 + 1/p^k))
       ≤ 1 + q^k * (∏_{p|n} (1 - 1/p^k)) / (∏_{p|P} (1 - 1/p^k)).
   ```
   Concrete integer corollaries for Euler's `φ` and `σ₁`:
   - `P₀ = 1, q = 2`: `3 * n^2 ≤ σ₁(n) * (n + 2 * φ(n))`
   - `P₁ = 2, q = 3`: `6 * n^2 ≤ σ₁(n) * (n + 6 * φ(n))`
   - `P₂ = 6, q = 5`: `12 * n^2 ≤ σ₁(n) * (n + 15 * φ(n))`

4. **Theorem 5 — Cross-Power `(ψ_k/n^k, ψ_{2k}/n^{2k})` Primorial UPPER Convex Hull**
   (`primorial_upper_hull_psi2k_euler`, via our **Two-Curve Pinch** with
   `g(t) = log(1 + (exp t - 1)^2)`):
   For every `k ≥ 1`, every `P, n ≠ 0`, and every real `q > 1` separating
   `P`'s absent primes (`≤ q`) from `n`'s new primes (`≥ q`) — in particular
   every primorial `P = P_r` with `q = p_{r+1}`:
   ```
     q^k * (∏_{p|n} (1 + 1/p^(2k))) / (∏_{p|P} (1 + 1/p^(2k)))
       ≤ (q^k - 1) + (∏_{p|n} (1 + 1/p^k)) / (∏_{p|P} (1 + 1/p^k)).
   ```
-/

namespace PrimorialConvexHulls

/-! ### Part 1: Master Abstract Separated-Convexity Theorem -/

section AbstractConvex

variable {g g' : ℝ → ℝ} {R : ℝ}

private lemma abs_mono (hR : 0 < R) (hg'0 : 0 ≤ g' 0)
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R)) :
    MonotoneOn g (Set.Ico (0 : ℝ) R) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ico 0 R)
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ico (0 : ℝ) R := interior_subset hx
    rw [(hderiv x hx').deriv]
    exact le_trans hg'0 (hmono' ⟨le_rfl, hR⟩ hx' hx'.1)

private lemma abs_nonneg (hR : 0 < R) (hg0 : g 0 = 0) (hg'0 : 0 ≤ g' 0)
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R))
    {x : ℝ} (hx0 : 0 ≤ x) (hxR : x < R) : 0 ≤ g x := by
  have hm := abs_mono hR hg'0 hderiv hmono'
  have := hm ⟨le_rfl, hR⟩ ⟨hx0, hxR⟩ hx0
  linarith

private lemma abs_inc_mono
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R))
    {a b d : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) (hbd : b + d < R) :
    g (a + d) - g a ≤ g (b + d) - g b := by
  let f : ℝ → ℝ := (g ∘ fun y => y + d) - g
  have hf_deriv : ∀ x ∈ Set.Ico (0 : ℝ) (R - d), HasDerivAt f (g' (x + d) - g' x) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hxd : x + d < R := by linarith [hx.2]
    have hd1 : HasDerivAt (g ∘ fun y => y + d) (g' (x + d) * 1) x :=
      (hderiv (x + d) ⟨by linarith, hxd⟩).comp x ((hasDerivAt_id x).add_const d)
    rw [mul_one] at hd1
    exact hd1.sub (hderiv x ⟨hx0, by linarith⟩)
  have hf_mono : MonotoneOn f (Set.Ico (0 : ℝ) (R - d)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (R - d))
    · intro x hx; exact (hf_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ico (0 : ℝ) (R - d) := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      have h1 : g' x ≤ g' (x + d) :=
        hmono' ⟨hx'.1, by linarith [hx'.2]⟩ ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ (by linarith)
      linarith
  exact hf_mono ⟨ha0, by linarith⟩ ⟨le_trans ha0 hab, by linarith⟩ hab

private lemma abs_superadd (hg0 : g 0 = 0)
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < R) :
    g a + g b ≤ g (a + b) := by
  have h := abs_inc_mono hderiv hmono' le_rfl ha hb hab
  rw [zero_add, hg0, sub_zero] at h
  linarith

private lemma abs_peel
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R))
    {a b m : ℝ} (ha : a ≤ m) (hb : b ≤ m) (hsum : m ≤ a + b) (hmR : m < R) :
    g a + g b ≤ g m + g (a + b - m) := by
  have h := abs_inc_mono hderiv hmono' (show 0 ≤ a + b - m by linarith)
    (show a + b - m ≤ a by linarith) (show 0 ≤ m - a by linarith) (by linarith)
  have h1 : a + b - m + (m - a) = b := by ring
  have h2 : a + (m - a) = m := by ring
  rw [h1, h2] at h
  linarith

private lemma abs_le_tangent_left
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R))
    {a b m : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbm : b ≤ m) (hmR : m < R) :
    g b - g a ≤ g' m * (b - a) := by
  let c := g' m
  let h : ℝ → ℝ := (fun y => c * y) - g
  have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) m, HasDerivAt h (c - g' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => c * y) (c * 1) x := (hasDerivAt_id x).const_mul c
    rw [mul_one] at h1
    exact h1.sub (hderiv x ⟨hx.1, lt_of_le_of_lt hx.2 hmR⟩)
  have hmono : MonotoneOn h (Set.Icc (0 : ℝ) m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 m)
    · intro x hx; exact (hh_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) m := interior_subset hx
      rw [(hh_deriv x hx').deriv]
      have h1 : g' x ≤ g' m := hmono' ⟨hx'.1, lt_of_le_of_lt hx'.2 hmR⟩ ⟨by linarith, hmR⟩ hx'.2
      linarith
  have := hmono ⟨ha0, le_trans hab hbm⟩ ⟨le_trans ha0 hab, hbm⟩ hab
  change c * a - g a ≤ c * b - g b at this
  linarith

private lemma abs_ge_tangent_right
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R))
    {x m : ℝ} (hm0 : 0 ≤ m) (hmx : m ≤ x) (hxR : x < R) :
    g' m * (x - m) ≤ g x - g m := by
  let c := g' m
  let h : ℝ → ℝ := g - (fun y => c * y)
  have hh_deriv : ∀ t ∈ Set.Ico m R, HasDerivAt h (g' t - c) t := by
    intro t ht
    have h1 : HasDerivAt (fun y : ℝ => c * y) (c * 1) t := (hasDerivAt_id t).const_mul c
    rw [mul_one] at h1
    exact (hderiv t ⟨le_trans hm0 ht.1, ht.2⟩).sub h1
  have hmono : MonotoneOn h (Set.Ico m R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico m R)
    · intro t ht; exact (hh_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ico m R := interior_subset ht
      rw [(hh_deriv t ht').deriv]
      have h1 : g' m ≤ g' t := hmono' ⟨hm0, lt_of_le_of_lt hmx hxR⟩ ⟨le_trans hm0 ht'.1, ht'.2⟩ ht'.1
      linarith
  have := hmono ⟨le_rfl, lt_of_le_of_lt hmx hxR⟩ ⟨hmx, hxR⟩ hmx
  change g m - c * m ≤ g x - c * x at this
  linarith

/-- Slope monotonicity: `x ↦ g(x) / x` is nondecreasing on `(0, R)`. -/
lemma convex_div_mono (hg0 : g 0 = 0)
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R)) :
    MonotoneOn (g / id) (Set.Ioo (0 : ℝ) R) := by
  have haux : ∀ x : ℝ, 0 ≤ x → x < R → g x ≤ x * g' x := by
    intro x hx0 hxR
    have h := abs_le_tangent_left hderiv hmono' le_rfl hx0 le_rfl hxR
    rw [hg0, sub_zero, sub_zero] at h
    linarith
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
  · intro x hx
    exact ((hderiv x ⟨le_of_lt hx.1, hx.2⟩).div (hasDerivAt_id x) (ne_of_gt hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) R := interior_subset hx
    exact ((hderiv x ⟨le_of_lt hx'.1, hx'.2⟩).div (hasDerivAt_id x) (ne_of_gt hx'.1)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) R := interior_subset hx
    have hd := (hderiv x ⟨le_of_lt hx'.1, hx'.2⟩).div (hasDerivAt_id x) (ne_of_gt hx'.1)
    rw [hd.deriv]
    have hnum : 0 ≤ g' x * x - g x * 1 := by linarith [haux x (le_of_lt hx'.1) hx'.2]
    exact div_nonneg hnum (sq_nonneg x)

private lemma abs_le_secant (hg0 : g 0 = 0)
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R))
    {t m : ℝ} (ht0 : 0 ≤ t) (htm : t ≤ m) (hm0 : 0 < m) (hmR : m < R) :
    g t ≤ (g m / m) * t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [hg0]
  have hle : g t / t ≤ g m / m :=
    convex_div_mono hg0 hderiv hmono' ⟨ht_pos, lt_of_le_of_lt htm hmR⟩ ⟨hm0, hmR⟩ htm
  have : g t / t * t ≤ g m / m * t := mul_le_mul_of_nonneg_right hle (le_of_lt ht_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt ht_pos)] at this

private lemma abs_ge_secant (hg0 : g 0 = 0)
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R))
    {t m : ℝ} (hmt : m ≤ t) (hm0 : 0 < m) (htR : t < R) :
    (g m / m) * t ≤ g t := by
  have ht_pos : 0 < t := lt_of_lt_of_le hm0 hmt
  have hle : g m / m ≤ g t / t :=
    convex_div_mono hg0 hderiv hmono' ⟨hm0, lt_of_le_of_lt hmt htR⟩ ⟨ht_pos, htR⟩ hmt
  have : g m / m * t ≤ g t / t * t := mul_le_mul_of_nonneg_right hle (le_of_lt ht_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt ht_pos)] at this

private lemma abs_finset_peel {κ : Type*} [DecidableEq κ] (hg0 : g 0 = 0)
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R))
    (m : ℝ) (hm0 : 0 ≤ m) (hmR : m < R)
    (B : Finset κ) (v : κ → ℝ) (hB : ∀ j ∈ B, 0 ≤ v j ∧ v j ≤ m) :
    ∃ (N : ℕ) (r' : ℝ), 0 ≤ r' ∧ r' ≤ m ∧ ∑ j ∈ B, v j = (N : ℝ) * m + r' ∧
      ∑ j ∈ B, g (v j) ≤ (N : ℝ) * g m + g r' := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, hm0, by simp, by simp [hg0]⟩
  | @insert j s hjs ih =>
    have ⟨hj0, hjm⟩ := hB j (Finset.mem_insert_self j s)
    have ⟨N, r', hr0, hrm, hsum, hle⟩ := ih fun z hz => hB z (Finset.mem_insert_of_mem hz)
    by_cases hcase : v j + r' ≤ m
    · refine ⟨N, v j + r', by linarith, hcase, ?_, ?_⟩
      · rw [Finset.sum_insert hjs]; linarith
      · rw [Finset.sum_insert hjs]
        linarith [abs_superadd hg0 hderiv hmono' hj0 hr0 (lt_of_le_of_lt hcase hmR)]
    · refine ⟨N + 1, v j + r' - m, by linarith, by linarith, ?_, ?_⟩
      · rw [Finset.sum_insert hjs]; push_cast; linarith
      · rw [Finset.sum_insert hjs]; push_cast
        linarith [abs_peel hderiv hmono' hjm hrm (le_of_not_ge hcase) hmR]

/-- **Master Abstract Separated-Convexity Theorem:**
For any `g` with `g 0 = 0`, derivative `g'` on `[0, R)` with `0 ≤ g' 0` and
`MonotoneOn g' [0, R)`, any threshold `m ∈ (0, R)`, and finite sets `A` (`u i ∈ [m, R)`)
and `B` (`v j ∈ [0, m]`) with `∑ B, v - ∑ A, u < R`:
```
  ∑ j ∈ B, g (v j) ≤ ∑ i ∈ A, g (u i) +
    if ∑ j ∈ B, v j ≤ ∑ i ∈ A, u i then 0 else g (∑ j ∈ B, v j - ∑ i ∈ A, u i).
``` -/
theorem separated_convex_sum_le {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (m : ℝ) (hm0 : 0 < m) (hmR : m < R)
    (hg0 : g 0 = 0) (hg'0 : 0 ≤ g' 0)
    (hderiv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x)
    (hmono' : MonotoneOn g' (Set.Ico (0 : ℝ) R))
    (hA : ∀ i ∈ A, m ≤ u i ∧ u i < R) (hB : ∀ j ∈ B, 0 ≤ v j ∧ v j ≤ m)
    (hdiff_ltR : ∑ j ∈ B, v j - ∑ i ∈ A, u i < R) :
    ∑ j ∈ B, g (v j) ≤
      ∑ i ∈ A, g (u i) +
      if ∑ j ∈ B, v j ≤ ∑ i ∈ A, u i then 0 else g (∑ j ∈ B, v j - ∑ i ∈ A, u i) := by
  classical
  have hR : 0 < R := lt_trans hm0 hmR
  set SA := ∑ i ∈ A, u i
  set SB := ∑ j ∈ B, v j
  have hB_sec : ∑ j ∈ B, g (v j) ≤ (g m / m) * SB := by
    calc ∑ j ∈ B, g (v j)
        ≤ ∑ j ∈ B, (g m / m) * v j :=
          Finset.sum_le_sum fun j hj => abs_le_secant hg0 hderiv hmono' (hB j hj).1 (hB j hj).2 hm0 hmR
      _ = (g m / m) * SB := by rw [← Finset.mul_sum]
  have hA_sec : (g m / m) * SA ≤ ∑ i ∈ A, g (u i) := by
    calc (g m / m) * SA
        = ∑ i ∈ A, (g m / m) * u i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ A, g (u i) :=
          Finset.sum_le_sum fun i hi => abs_ge_secant hg0 hderiv hmono' (hA i hi).1 hm0 (hA i hi).2
  by_cases h1 : SB ≤ SA
  · simp only [h1, ↓reduceIte, add_zero]
    have hsec_nn : 0 ≤ g m / m := div_nonneg (abs_nonneg hR hg0 hg'0 hderiv hmono' (le_of_lt hm0) hmR) (le_of_lt hm0)
    have hSB_SA : (g m / m) * SB ≤ (g m / m) * SA := mul_le_mul_of_nonneg_left h1 hsec_nn
    linarith
  simp only [h1, ↓reduceIte]
  have h1lt : SA < SB := lt_of_not_ge h1
  by_cases h2 : m ≤ SB - SA
  · have hr_ge : (g m / m) * (SB - SA) ≤ g (SB - SA) := abs_ge_secant hg0 hderiv hmono' h2 hm0 hdiff_ltR
    linarith
  have h2lt : SB - SA < m := lt_of_not_ge h2
  set r := SB - SA
  have hr0 : 0 ≤ r := le_of_lt (sub_pos.mpr h1lt)
  have hrm : r ≤ m := le_of_lt h2lt
  obtain ⟨N, r', hr'0, hr'm, hsum_l, hle_l⟩ := abs_finset_peel hg0 hderiv hmono' m (le_of_lt hm0) hmR B v hB
  have hgm_nn : 0 ≤ g m := abs_nonneg hR hg0 hg'0 hderiv hmono' (le_of_lt hm0) hmR
  have hgr_nn : 0 ≤ g r := abs_nonneg hR hg0 hg'0 hderiv hmono' hr0 (lt_of_le_of_lt hrm hmR)
  by_cases hN_lt : N < A.card
  · have hN1 : (N : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast hN_lt
    have hlog_r' : g r' ≤ g m := abs_mono hR hg'0 hderiv hmono' ⟨hr'0, lt_of_le_of_lt hr'm hmR⟩ ⟨le_of_lt hm0, hmR⟩ hr'm
    have hA_card : (A.card : ℝ) * g m ≤ ∑ i ∈ A, g (u i) := by
      have : ∑ _i ∈ A, g m ≤ ∑ i ∈ A, g (u i) :=
        Finset.sum_le_sum fun i hi =>
          abs_mono hR hg'0 hderiv hmono' ⟨le_of_lt hm0, hmR⟩ ⟨le_trans (le_of_lt hm0) (hA i hi).1, (hA i hi).2⟩ (hA i hi).1
      simpa using this
    have hN_le : (N : ℝ) * g m + g r' ≤ (A.card : ℝ) * g m := by nlinarith
    linarith
  · have hN_ge : A.card ≤ N := not_lt.mp hN_lt
    let c := g' m
    have hA_tan : (A.card : ℝ) * g m + c * (SA - (A.card : ℝ) * m) ≤ ∑ i ∈ A, g (u i) := by
      have hsum_tan : ∑ i ∈ A, (g m + c * (u i - m)) ≤ ∑ i ∈ A, g (u i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        linarith [abs_ge_tangent_right hderiv hmono' (le_of_lt hm0) (hA i hi).1 (hA i hi).2]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
                 Finset.sum_sub_distrib] at hsum_tan
      linarith
    have hgm_le : g m ≤ c * m := by
      have := abs_le_tangent_left hderiv hmono' le_rfl (le_of_lt hm0) le_rfl hmR
      rw [hg0, sub_zero, sub_zero] at this
      exact this
    have hdiff_eq : SA - (A.card : ℝ) * m = ((N : ℝ) - (A.card : ℝ)) * m + r' - r := by linarith
    by_cases hrr' : r ≤ r'
    · have h1' : g r' - g r ≤ c * (r' - r) := abs_le_tangent_left hderiv hmono' hr0 hrr' hr'm hmR
      have hNA : (0 : ℝ) ≤ (N : ℝ) - (A.card : ℝ) := by
        have : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
        linarith
      have h2' : ((N : ℝ) - (A.card : ℝ)) * g m ≤ ((N : ℝ) - (A.card : ℝ)) * (c * m) :=
        mul_le_mul_of_nonneg_left hgm_le hNA
      have hmul_eq : c * (SA - (A.card : ℝ) * m) = ((N : ℝ) - (A.card : ℝ)) * (c * m) + c * (r' - r) := by
        rw [hdiff_eq]; ring
      have hN_split : (N : ℝ) * g m = (A.card : ℝ) * g m + ((N : ℝ) - (A.card : ℝ)) * g m := by ring
      linarith
    · have hrr'lt : r' < r := lt_of_not_ge hrr'
      have hSA_ge : (A.card : ℝ) * m ≤ SA := by
        have : ∑ _i ∈ A, m ≤ ∑ i ∈ A, u i := Finset.sum_le_sum fun i hi => (hA i hi).1
        simpa using this
      have hN_gt : A.card < N := by
        by_contra hleN
        have hEq : N = A.card := by omega
        rw [hEq] at hdiff_eq
        linarith
      have hNA1 : (0 : ℝ) ≤ (N : ℝ) - (A.card : ℝ) - 1 := by
        have : (A.card : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_gt
        linarith
      have h1' : ((N : ℝ) - (A.card : ℝ) - 1) * g m ≤ ((N : ℝ) - (A.card : ℝ) - 1) * (c * m) :=
        mul_le_mul_of_nonneg_left hgm_le hNA1
      have h2' : g m - g r ≤ c * (m - r) := abs_le_tangent_left hderiv hmono' hr0 hrm le_rfl hmR
      have h3' : g r' ≤ c * r' := by
        have := abs_le_tangent_left hderiv hmono' le_rfl hr'0 hr'm hmR
        rw [hg0, sub_zero, sub_zero] at this
        exact this
      have hmul_eq : c * (SA - (A.card : ℝ) * m) =
          ((N : ℝ) - (A.card : ℝ) - 1) * (c * m) + c * (m - r) + c * r' := by
        rw [hdiff_eq]; ring
      have hN_split : (N : ℝ) * g m =
          (A.card : ℝ) * g m + ((N : ℝ) - (A.card : ℝ) - 1) * g m + g m := by ring
      linarith

end AbstractConvex

/-- Concave power secant lemma: for `0 < λ < 1` and `0 < a < b`, the secant chord of
`x ↦ x ^ λ` through `(a, a^λ)` and `(b, b^λ)` lies ABOVE `x ^ λ` everywhere OUTSIDE `(a, b)`. -/
private lemma rpow_le_secant_outside {lam a b x : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (ha : 0 < a) (hab : a < b) (hx : 0 < x) (hout : x ≤ a ∨ b ≤ x) :
    x ^ lam ≤ a ^ lam + ((b ^ lam - a ^ lam) / (b - a)) * (x - a) := by
  let s := (b ^ lam - a ^ lam) / (b - a)
  let phi : ℝ → ℝ := fun t => a ^ lam + s * (t - a) - t ^ lam
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt phi (s - lam * t ^ (lam - 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun y : ℝ => a ^ lam + s * (y - a)) (s * 1) t := by
      have hsub : HasDerivAt (fun y : ℝ => y - a) 1 t := (hasDerivAt_id t).sub_const a
      have hmul : HasDerivAt (fun y : ℝ => s * (y - a)) (s * 1) t := hsub.const_mul s
      exact hmul.const_add (a ^ lam)
    rw [mul_one] at h1
    have h2 : HasDerivAt (fun y : ℝ => y ^ lam) (lam * t ^ (lam - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
    exact h1.sub h2
  have hphi_a : phi a = 0 := by simp [phi]
  have hphi_b : phi b = 0 := by
    simp only [phi, s]
    have hba : b - a ≠ 0 := by linarith
    rw [div_mul_cancel₀ _ hba]
    ring
  have hcont : ContinuousOn phi (Set.Icc a b) := fun t ht =>
    (hderiv t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hab hcont (by rw [hphi_a, hphi_b])
  have hc_pos : 0 < c := lt_trans ha hc_mem.1
  have hc_eq : s - lam * c ^ (lam - 1) = 0 := by
    rw [← (hderiv c hc_pos).deriv]; exact hc_deriv
  have hpow_anti : ∀ {u v : ℝ}, 0 < u → u ≤ v → v ^ (lam - 1) ≤ u ^ (lam - 1) := by
    intro u v hu huv
    have hneg : 0 ≤ -(lam - 1) := by linarith
    have hv : 0 < v := lt_of_lt_of_le hu huv
    have hle : u ^ (-(lam - 1)) ≤ v ^ (-(lam - 1)) := Real.rpow_le_rpow (le_of_lt hu) huv hneg
    rw [Real.rpow_neg (le_of_lt hu), Real.rpow_neg (le_of_lt hv)] at hle
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hv _)).mp hle
  rcases hout with hxa | hbx
  · -- Antitone on `(0, a]`: `phi x ≥ phi a = 0`
    have hanti : AntitoneOn phi (Set.Ioc 0 a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 a)
      · intro t ht; exact (hderiv t ht.1).continuousAt.continuousWithinAt
      · intro t ht; exact (hderiv t (interior_subset ht).1).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ioc 0 a := interior_subset ht
        rw [(hderiv t ht'.1).deriv]
        have htc : t ≤ c := le_trans ht'.2 (le_of_lt hc_mem.1)
        have hle := hpow_anti ht'.1 htc
        nlinarith
    have hge := hanti ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa
    rw [hphi_a] at hge
    dsimp only [phi] at hge
    linarith
  · -- Monotone on `[b, ∞)`: `phi x ≥ phi b = 0`
    have hmono : MonotoneOn phi (Set.Ici b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici b)
      · intro t ht; exact (hderiv t (lt_of_lt_of_le (lt_trans ha hab) ht)).continuousAt.continuousWithinAt
      · intro t ht
        have ht' : b ≤ t := Set.mem_Ici.mp (interior_subset ht)
        exact (hderiv t (lt_of_lt_of_le (lt_trans ha hab) ht')).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : b ≤ t := Set.mem_Ici.mp (interior_subset ht)
        rw [(hderiv t (lt_of_lt_of_le (lt_trans ha hab) ht')).deriv]
        have hct : c ≤ t := le_trans (le_of_lt hc_mem.2) ht'
        have hle := hpow_anti hc_pos hct
        nlinarith
    have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hbx) hbx
    rw [hphi_b] at hge
    dsimp only [phi] at hge
    linarith

/-! ### Part 2: Theorem 3 — Prime-Reciprocal Sum `L_k` vs Generalized Dedekind `ψ_k` -/

/-- **Theorem 3 (Track 4A):** For every `k ≥ 1` and every `P, n` whose differing prime factors
satisfy `p ≤ q` (automatic for every primorial `P = P_r` and every `n ≥ 1`):
```
  1 + ∑_{p|n} 1/p^k - ∑_{p|P} 1/p^k ≤ (∏_{p|n} (1 + 1/p^k)) / (∏_{p|P} (1 + 1/p^k)).
``` -/
theorem primorial_hull_Lk_psik_ratio (P n k : ℕ)
    (hsep : ∀ p ∈ P.primeFactors, ∀ q ∈ n.primeFactors, p ∉ n.primeFactors → q ∉ P.primeFactors → p ≤ q) :
    1 + (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ) ^ k) - (∑ p ∈ P.primeFactors, (1 : ℝ) / (p : ℝ) ^ k) ≤
      (∏ q ∈ n.primeFactors, (1 + (1 : ℝ) / (q : ℝ) ^ k)) /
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
  have hC_ne : (∏ p ∈ C, (1 + (1 : ℝ) / (p : ℝ) ^ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  rw [hn_split, hP_split, Finset.sum_union hdisjB, Finset.sum_union hdisjA,
      Finset.prod_union hdisjB, Finset.prod_union hdisjA, mul_div_mul_left _ _ hC_ne]
  set inv : ℕ → ℝ := fun p => (1 : ℝ) / (p : ℝ) ^ k
  set SA := ∑ p ∈ A, inv p
  set SB := ∑ q ∈ B, inv q
  set PA := ∏ p ∈ A, (1 + inv p)
  set PB := ∏ q ∈ B, (1 + inv q)
  have hPA_pos : 0 < PA := Finset.prod_pos fun p _ => by positivity
  have hPB_pos : 0 < PB := Finset.prod_pos fun q _ => by positivity
  suffices hgoal : 1 + SB - SA ≤ PB / PA by linarith
  by_cases htriv : 1 + SB - SA ≤ 0
  · exact le_trans htriv (div_nonneg (le_of_lt hPB_pos) (le_of_lt hPA_pos))
  have hpos_lhs : 0 < 1 + SB - SA := lt_of_not_ge htriv
  rw [← Real.log_le_log_iff hpos_lhs (div_pos hPB_pos hPA_pos),
      Real.log_div (ne_of_gt hPB_pos) (ne_of_gt hPA_pos)]
  have hlogA : Real.log PA = ∑ p ∈ A, Real.log (1 + inv p) :=
    Real.log_prod fun p _ => ne_of_gt (by positivity)
  have hlogB : Real.log PB = ∑ q ∈ B, Real.log (1 + inv q) :=
    Real.log_prod fun q _ => ne_of_gt (by positivity)
  rw [hlogA, hlogB]
  -- Apply `separated_convex_sum_le` to `g(t) = t - log(1 + t)` on `[0, R)`!
  let g : ℝ → ℝ := fun t => t - Real.log (1 + t)
  let g' : ℝ → ℝ := fun t => t / (1 + t)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : 0 ≤ g' 0 := by simp [g']
  have hg_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : 1 + x ≠ 0 := by linarith
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add (1 : ℝ)).log h1
    have hfull := (hasDerivAt_id x).sub hlog
    change HasDerivAt g (1 - 1 / (1 + x)) x at hfull
    have heq : 1 - 1 / (1 + x) = g' x := by simp only [g']; field_simp; ring
    rw [heq] at hfull
    exact hfull
  have hg'_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → g' a ≤ g' b := by
    intro a b ha hab
    simp only [g']
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsumA : ∑ p ∈ A, g (inv p) = SA - ∑ p ∈ A, Real.log (1 + inv p) := by
    simp only [g, Finset.sum_sub_distrib, SA]
  have hsumB : ∑ q ∈ B, g (inv q) = SB - ∑ q ∈ B, Real.log (1 + inv q) := by
    simp only [g, Finset.sum_sub_distrib, SB]
  have hinv_pos : ∀ p : ℕ, Nat.Prime p → 0 < inv p := fun p hp => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  have hsep_g : ∑ q ∈ B, g (inv q) ≤
      ∑ p ∈ A, g (inv p) + if SB ≤ SA then 0 else g (SB - SA) := by
    by_cases hBne : B.Nonempty
    · set m := B.sup' hBne inv
      have hm0 : 0 < m := by
        rcases hBne with ⟨q0, hq0⟩
        exact lt_of_lt_of_le (hinv_pos q0 (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq0).1))
          (Finset.le_sup' inv hq0)
      set R := max (m + 1) (max (SA + 1) (SB + 1))
      have hmR : m < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hA_bd : ∀ p ∈ A, m ≤ inv p ∧ inv p < R := by
        intro p hp
        refine ⟨?_, ?_⟩
        · rw [Finset.sup'_le_iff]
          intro q hq
          have hp_le_q : p ≤ q := hsep p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
            (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).2
          have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := by
            have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
            positivity
          have hpow : (p : ℝ) ^ k ≤ (q : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg p) (by exact_mod_cast hp_le_q) k
          exact one_div_le_one_div_of_le hp_pos hpow
        · have hle_SA : inv p ≤ SA :=
            Finset.single_le_sum (fun x hx => le_of_lt (hinv_pos x (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hx).1))) hp
          have : SA + 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
      have hB_bd : ∀ q ∈ B, 0 ≤ inv q ∧ inv q ≤ m := fun q hq =>
        ⟨le_of_lt (hinv_pos q (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)), Finset.le_sup' inv hq⟩
      have hSA_nn : 0 ≤ SA := Finset.sum_nonneg fun p hp =>
        le_of_lt (hinv_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
      have hdiff_ltR : SB - SA < R := by
        have : SB + 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      exact separated_convex_sum_le A B inv inv m hm0 hmR hg0 hg'0
        (fun x hx => hg_deriv x hx.1) (fun a ha b hb hab => hg'_mono ha.1 hab)
        hA_bd hB_bd hdiff_ltR
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      have hSB0 : SB = 0 := by simp [SB, hBne]
      have hSA0 : 0 ≤ SA := Finset.sum_nonneg fun p hp =>
        le_of_lt (hinv_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
      rw [hBne]
      simp only [Finset.sum_empty, hSB0, hSA0, ↓reduceIte, add_zero]
      refine Finset.sum_nonneg fun p hp => ?_
      have hx0 : 0 ≤ inv p := le_of_lt (hinv_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
      have hlog : Real.log (1 + inv p) ≤ (1 + inv p) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      simp only [g]; linarith
  by_cases hSA_ge : SB ≤ SA
  · simp only [hSA_ge, ↓reduceIte, add_zero] at hsep_g
    have hlog_le : Real.log (1 + SB - SA) ≤ SB - SA := by
      have := Real.log_le_sub_one_of_pos hpos_lhs
      linarith
    linarith
  · simp only [hSA_ge, ↓reduceIte] at hsep_g
    have hEq : g (SB - SA) = (SB - SA) - Real.log (1 + SB - SA) := by
      simp only [g]
      have : 1 + (SB - SA) = 1 + SB - SA := by ring
      rw [this]
    linarith

/-! ### Part 3: Theorem 4 — Reciprocal / Harmonic Primorial UPPER Convex Hull (Two-Curve Pinch) -/

/-- **Theorem 4 (Track 4A — Two-Curve Pinch):**
For any `k ≥ 1`, any `P, n : ℕ`, and any real threshold `q > 1` such that every prime in
`P \ n` is `≤ q` and every prime in `n \ P` is `≥ q` (in particular, every primorial
`P = P_r` with `q = p_{r+1}` and every `n ≥ 1`):
```
  (q^k + 1) * (∏_{p|P} (1 + 1/p^k)) / (∏_{p|n} (1 + 1/p^k))
    ≤ 1 + q^k * (∏_{p|n} (1 - 1/p^k)) / (∏_{p|P} (1 - 1/p^k)).
``` -/
theorem primorial_upper_hull_inv_psi_euler (P n k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq : 1 < q)
    (hA_le : ∀ p ∈ P.primeFactors, p ∉ n.primeFactors → (p : ℝ) ≤ q)
    (hB_ge : ∀ p ∈ n.primeFactors, p ∉ P.primeFactors → q ≤ (p : ℝ)) :
    (q ^ k + 1) * ((∏ p ∈ P.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ k)) /
                   (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ k))) ≤
      1 + q ^ k * ((∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ k)) /
                   (∏ p ∈ P.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ k))) := by
  classical
  set Q : ℝ := q ^ k
  have hQ : 1 < Q := one_lt_pow₀ hq (by omega : k ≠ 0)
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
  have hpow_gt1 : ∀ p : ℕ, Nat.Prime p → (1 : ℝ) < (p : ℝ) ^ k := fun p hp =>
    one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by omega : k ≠ 0)
  have hC_sub_ne : (∏ p ∈ C, (1 - (1 : ℝ) / (p : ℝ) ^ k)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hgt := hpow_gt1 p (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)
    have : (1 : ℝ) / (p : ℝ) ^ k < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hC_add_ne : (∏ p ∈ C, (1 + (1 : ℝ) / (p : ℝ) ^ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  rw [hn_split, hP_split]
  simp only [Finset.prod_union hdisjB, Finset.prod_union hdisjA]
  rw [mul_div_mul_left _ _ hC_add_ne, mul_div_mul_left _ _ hC_sub_ne]
  -- Define `X = (∏_B (1-1/p^k)) / (∏_A (1-1/p^k))` and `Y = (∏_A (1+1/p^k)) / (∏_B (1+1/p^k))`
  set X := (∏ p ∈ B, (1 - (1 : ℝ) / (p : ℝ) ^ k)) / (∏ p ∈ A, (1 - (1 : ℝ) / (p : ℝ) ^ k))
  set Y := (∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ) ^ k)) / (∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ) ^ k))
  have hsub_pos : ∀ p : ℕ, Nat.Prime p → 0 < 1 - (1 : ℝ) / (p : ℝ) ^ k := by
    intro p hp
    have hgt := hpow_gt1 p hp
    have : (1 : ℝ) / (p : ℝ) ^ k < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hX_pos : 0 < X := div_pos
    (Finset.prod_pos fun p hp => hsub_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
    (Finset.prod_pos fun p hp => hsub_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
  have hY_pos : 0 < Y := div_pos
    (Finset.prod_pos fun p _ => by positivity)
    (Finset.prod_pos fun p _ => by positivity)
  -- Parameterize via `α(p) = -log(1 - 1/p^k) > 0`, `m = -log(1 - 1/Q) > 0`,
  -- and `g(t) = t - log(2 - exp(-t))` (convex with `g(0) = 0`, `g'(t) = 2(exp t - 1)/(2 exp t - 1)`).
  let α : ℕ → ℝ := fun p => -Real.log (1 - (1 : ℝ) / (p : ℝ) ^ k)
  let m : ℝ := -Real.log (1 - (1 : ℝ) / Q)
  let g : ℝ → ℝ := fun t => t - Real.log (2 - Real.exp (-t))
  let g' : ℝ → ℝ := fun t => (2 * (Real.exp t - 1)) / (2 * Real.exp t - 1)
  have hm0 : 0 < m := by
    have h1 : 1 - (1 : ℝ) / Q < 1 := by
      have : 0 < (1 : ℝ) / Q := by positivity
      linarith
    have h0 : 0 < 1 - (1 : ℝ) / Q := by
      have : (1 : ℝ) / Q < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have := Real.log_neg h0 h1
    simp only [m]; linarith
  have hα_pos : ∀ p : ℕ, Nat.Prime p → 0 < α p := by
    intro p hp
    have h0 := hsub_pos p hp
    have h1 : 1 - (1 : ℝ) / (p : ℝ) ^ k < 1 := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have : 0 < (1 : ℝ) / (p : ℝ) ^ k := by positivity
      linarith
    have := Real.log_neg h0 h1
    simp only [α]; linarith
  have hA_ge_m : ∀ p ∈ A, m ≤ α p := by
    intro p hp
    have hp_le : (p : ℝ) ≤ q := hA_le p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
    have hpow : (p : ℝ) ^ k ≤ Q := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le k
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
      positivity
    have hinv : (1 : ℝ) / Q ≤ (1 : ℝ) / (p : ℝ) ^ k := one_div_le_one_div_of_le hp_pos hpow
    have hlog := Real.log_le_log (hsub_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
      (show 1 - (1 : ℝ) / (p : ℝ) ^ k ≤ 1 - (1 : ℝ) / Q by linarith)
    simp only [α, m]; linarith
  have hB_le_m : ∀ p ∈ B, 0 ≤ α p ∧ α p ≤ m := by
    intro p hp
    have hq_le : q ≤ (p : ℝ) := hB_ge p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
    have hpow : Q ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by linarith) hq_le k
    have hinv : (1 : ℝ) / (p : ℝ) ^ k ≤ (1 : ℝ) / Q := one_div_le_one_div_of_le (by linarith) hpow
    have hQ0 : 0 < 1 - (1 : ℝ) / Q := by
      have : (1 : ℝ) / Q < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hlog := Real.log_le_log hQ0 (show 1 - (1 : ℝ) / Q ≤ 1 - (1 : ℝ) / (p : ℝ) ^ k by linarith)
    exact ⟨le_of_lt (hα_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)),
           by simp only [α, m]; linarith⟩
  have hg0 : g 0 = 0 := by simp only [g]; norm_num
  have hg'0 : 0 ≤ g' 0 := by simp only [g']; norm_num
  have h2sub_pos : ∀ t : ℝ, 0 ≤ t → 0 < 2 - Real.exp (-t) := by
    intro t ht
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t := by
    intro t ht
    have hpos := h2sub_pos t ht
    have hexp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have hsub := (hasDerivAt_const t (2 : ℝ)).sub hexp
    have hlog := hsub.log (ne_of_gt hpos)
    have hfull := (hasDerivAt_id t).sub hlog
    change HasDerivAt g (1 - (0 - Real.exp (-t) * -1) / (2 - Real.exp (-t))) t at hfull
    have heq : 1 - (0 - Real.exp (-t) * -1) / (2 - Real.exp (-t)) = g' t := by
      simp only [g', Real.exp_neg]
      have het : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
      have hden1 : 2 - (Real.exp t)⁻¹ ≠ 0 := by rw [← Real.exp_neg]; exact ne_of_gt hpos
      have hden2 : 2 * Real.exp t - 1 ≠ 0 := by
        have : 1 ≤ Real.exp t := Real.one_le_exp ht
        linarith
      rw [eq_div_iff hden2]
      have hmul_den1 : (2 - (Real.exp t)⁻¹) * Real.exp t = 2 * Real.exp t - 1 := by
        rw [sub_mul, inv_mul_cancel₀ het]
      have hfrac : (Real.exp t)⁻¹ / (2 - (Real.exp t)⁻¹) = 1 / (2 * Real.exp t - 1) := by
        rw [div_eq_div_iff hden1 hden2, one_mul, mul_comm (Real.exp t)⁻¹, ← hmul_den1]
        have : (2 - (Real.exp t)⁻¹) * Real.exp t * (Real.exp t)⁻¹ = 2 - (Real.exp t)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ het, mul_one]
        linarith
      rw [show 0 - (Real.exp t)⁻¹ * -1 = (Real.exp t)⁻¹ by ring, hfrac, sub_mul, one_mul,
          div_mul_cancel₀ _ hden2]
      ring
    rw [heq] at hfull
    exact hfull
  have hg'_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → g' a ≤ g' b := by
    intro a b ha hab
    simp only [g']
    have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
    have heb : 1 ≤ Real.exp b := Real.one_le_exp (le_trans ha hab)
    have hle : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  -- Key identities: `log(1 + 1/p^k) = α p - g (α p)` and `log X = ∑_A α - ∑_B α`, `log Y = ∑_A (α - g α) - ∑_B (α - g α)`!
  have hβ_eq : ∀ p : ℕ, Nat.Prime p → Real.log (1 + (1 : ℝ) / (p : ℝ) ^ k) = α p - g (α p) := by
    intro p hp
    have h0 := hsub_pos p hp
    have hexp : Real.exp (-α p) = 1 - (1 : ℝ) / (p : ℝ) ^ k := by
      simp only [α, neg_neg, Real.exp_log h0]
    simp only [g, hexp]
    have : 2 - (1 - (1 : ℝ) / (p : ℝ) ^ k) = 1 + (1 : ℝ) / (p : ℝ) ^ k := by ring
    rw [this]; ring
  set SA := ∑ p ∈ A, α p
  set SB := ∑ p ∈ B, α p
  have hlogX : Real.log X = SA - SB := by
    simp only [X]
    rw [Real.log_div
          (ne_of_gt (Finset.prod_pos fun p hp => hsub_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)))
          (ne_of_gt (Finset.prod_pos fun p hp => hsub_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))),
        Real.log_prod fun p hp => ne_of_gt (hsub_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)),
        Real.log_prod fun p hp => ne_of_gt (hsub_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))]
    simp only [SA, SB, α, Finset.sum_neg_distrib]; ring
  have hlogY : Real.log Y = (SA - SB) - (∑ p ∈ A, g (α p) - ∑ p ∈ B, g (α p)) := by
    simp only [Y]
    rw [Real.log_div (ne_of_gt (Finset.prod_pos fun p _ => by positivity))
                     (ne_of_gt (Finset.prod_pos fun p _ => by positivity)),
        Real.log_prod fun p _ => ne_of_gt (by positivity),
        Real.log_prod fun p _ => ne_of_gt (by positivity)]
    have hA_sum : ∑ p ∈ A, Real.log (1 + (1 : ℝ) / (p : ℝ) ^ k) = SA - ∑ p ∈ A, g (α p) := by
      rw [Finset.sum_congr rfl fun p hp => hβ_eq p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1),
          Finset.sum_sub_distrib]
    have hB_sum : ∑ p ∈ B, Real.log (1 + (1 : ℝ) / (p : ℝ) ^ k) = SB - ∑ p ∈ B, g (α p) := by
      rw [Finset.sum_congr rfl fun p hp => hβ_eq p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1),
          Finset.sum_sub_distrib]
    rw [hA_sum, hB_sum]; ring
  -- Split on whether `X` lies OUTSIDE `[(Q - 1)/Q, 1]` (Curve 1: `Y ≤ X^λ`) or INSIDE (Curve 2: `Y ≤ 1/(2 - X)`)!
  by_cases hout : X ≤ (Q - 1) / Q ∨ 1 ≤ X
  · -- Curve 1: `Y ≤ X ^ lam`, where `lam = (m - g m) / m = log(1 + 1/Q) / m ∈ (0, 1)`!
    set lam := (m - g m) / m
    have hgm_eq : m - g m = Real.log (1 + (1 : ℝ) / Q) := by
      have hQ0 : 0 < 1 - (1 : ℝ) / Q := by
        have : (1 : ℝ) / Q < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      have hexp : Real.exp (-m) = 1 - (1 : ℝ) / Q := by simp only [m, neg_neg, Real.exp_log hQ0]
      simp only [g, hexp]
      have : 2 - (1 - (1 : ℝ) / Q) = 1 + (1 : ℝ) / Q := by ring
      rw [this]; ring
    have hlam0 : 0 < lam := div_pos (by
      rw [hgm_eq]
      exact Real.log_pos (by linarith [show (0 : ℝ) < 1 / Q by positivity])) hm0
    have hlam1 : lam < 1 := by
      rw [div_lt_one hm0]
      -- `0 < g m` because `m > 0` and `g'` is strictly positive on `(0, m]`
      have hgm_pos : 0 < g m := by
        have h1 : Real.log (1 + (1 : ℝ) / Q) < -Real.log (1 - (1 : ℝ) / Q) := by
          have hQ0 : 0 < 1 - (1 : ℝ) / Q := by
            have : (1 : ℝ) / Q < 1 := by rw [div_lt_one (by linarith)]; linarith
            linarith
          have hprod : (1 + (1 : ℝ) / Q) * (1 - (1 : ℝ) / Q) < 1 := by
            have : 0 < ((1 : ℝ) / Q) ^ 2 := by positivity
            nlinarith [sq ((1 : ℝ) / Q)]
          have hlogp : Real.log ((1 + (1 : ℝ) / Q) * (1 - (1 : ℝ) / Q)) < 0 :=
            Real.log_neg (mul_pos (by positivity) hQ0) hprod
          rw [Real.log_mul (by positivity) (ne_of_gt hQ0)] at hlogp
          linarith
        linarith [hgm_eq]
      linarith
    -- From `g_div_mono`, `∑ B, g α ≤ (g m / m) * SB` and `(g m / m) * SA ≤ ∑ A, g α`, hence `log Y ≤ lam * log X`!
    set R := max (m + 1) (SA + 1)
    have hmR : m < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hdiv_mono := convex_div_mono (R := R) hg0 (fun x hx => hg_deriv x hx.1) (fun a ha b hb hab => hg'_mono ha.1 hab)
    have hB_g : ∑ p ∈ B, g (α p) ≤ (g m / m) * SB := by
      calc ∑ p ∈ B, g (α p)
          ≤ ∑ p ∈ B, (g m / m) * α p := Finset.sum_le_sum fun p hp =>
            abs_le_secant (R := R) hg0 (fun x hx => hg_deriv x hx.1) (fun a ha b hb hab => hg'_mono ha.1 hab)
              (hB_le_m p hp).1 (hB_le_m p hp).2 hm0 hmR
        _ = (g m / m) * SB := by rw [← Finset.mul_sum]
    have hA_g : (g m / m) * SA ≤ ∑ p ∈ A, g (α p) := by
      calc (g m / m) * SA
          = ∑ p ∈ A, (g m / m) * α p := by rw [Finset.mul_sum]
        _ ≤ ∑ p ∈ A, g (α p) := Finset.sum_le_sum fun p hp => by
            have hle_SA : α p ≤ SA :=
              Finset.single_le_sum (fun x hx => le_of_lt (hα_pos x (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hx).1))) hp
            have hltR : α p < R := lt_of_le_of_lt hle_SA (lt_of_lt_of_le (by linarith) (le_max_right _ _))
            exact abs_ge_secant (R := R) hg0 (fun x hx => hg_deriv x hx.1) (fun a ha b hb hab => hg'_mono ha.1 hab)
              (hA_ge_m p hp) hm0 hltR
    have hlogY_le : Real.log Y ≤ lam * Real.log X := by
      rw [hlogY, hlogX]
      have hlam_eq : lam = 1 - g m / m := by simp only [lam]; field_simp
      rw [hlam_eq]
      nlinarith
    have hY_le_pow : Y ≤ X ^ lam := by
      rw [← Real.log_le_log_iff hY_pos (Real.rpow_pos_of_pos hX_pos lam), Real.log_rpow hX_pos]
      exact hlogY_le
    -- Apply `rpow_le_secant_outside` on `a = (Q - 1) / Q`, `b = 1`!
    have ha_pos : 0 < (Q - 1) / Q := div_pos (by linarith) (by linarith)
    have hab : (Q - 1) / Q < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hpow_a : ((Q - 1) / Q) ^ lam = Q / (Q + 1) := by
      have ha_eq : (Q - 1) / Q = 1 - (1 : ℝ) / Q := by field_simp
      rw [ha_eq, ← Real.exp_log (show 0 < 1 - (1 : ℝ) / Q by linarith), ← Real.exp_mul]
      have hmul : Real.log (1 - (1 : ℝ) / Q) * lam = -Real.log (1 + (1 : ℝ) / Q) := by
        simp only [lam, hgm_eq, m]
        have hmne : Real.log (1 - (1 : ℝ) / Q) ≠ 0 := by
          have : -Real.log (1 - (1 : ℝ) / Q) > 0 := hm0
          linarith
        rw [div_neg, mul_neg, mul_div_cancel₀ _ hmne]
      rw [hmul, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    have hsec := rpow_le_secant_outside hlam0 hlam1 ha_pos hab hX_pos hout
    rw [hpow_a, Real.one_rpow] at hsec
    have hchord_eq : Q / (Q + 1) + ((1 - Q / (Q + 1)) / (1 - (Q - 1) / Q)) * (X - (Q - 1) / Q) =
        (1 + Q * X) / (Q + 1) := by
      have hQne : Q ≠ 0 := by linarith
      have hQ1ne : Q + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hchord_eq] at hsec
    have hY_le_chord : Y ≤ (1 + Q * X) / (Q + 1) := le_trans hY_le_pow hsec
    have hQ1_pos : 0 < Q + 1 := by linarith
    have := mul_le_mul_of_nonneg_left hY_le_chord (le_of_lt hQ1_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hQ1_pos)] at this
  · -- Curve 2: `(Q - 1) / Q < X < 1` ⇒ `Y ≤ 1 / (2 - X) ≤ (1 + Q * X) / (Q + 1)`!
    have hX_lo : (Q - 1) / Q < X := by
      by_contra hle; exact hout (Or.inl (le_of_not_gt hle))
    have hX_hi : X < 1 := by
      by_contra hge; exact hout (Or.inr (le_of_not_gt hge))
    have hSB_gt_SA : SA < SB := by
      have : Real.log X < 0 := Real.log_neg hX_pos hX_hi
      linarith [hlogX]
    set R := max (m + 1) (max (SA + 1) (SB + 1))
    have hmR : m < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hA_bd : ∀ p ∈ A, m ≤ α p ∧ α p < R := fun p hp => by
      have hle_SA : α p ≤ SA :=
        Finset.single_le_sum (fun x hx => le_of_lt (hα_pos x (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hx).1))) hp
      have : SA + 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
      exact ⟨hA_ge_m p hp, by linarith⟩
    have hSA_nn : 0 ≤ SA := Finset.sum_nonneg fun p hp =>
      le_of_lt (hα_pos p (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1))
    have hdiff_ltR : SB - SA < R := by
      have : SB + 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hsep_g := separated_convex_sum_le (R := R) A B α α m hm0 hmR hg0 hg'0
      (fun x hx => hg_deriv x hx.1) (fun a ha b hb hab => hg'_mono ha.1 hab)
      hA_bd hB_le_m hdiff_ltR
    have hnot : ¬ SB ≤ SA := not_le.mpr hSB_gt_SA
    change ∑ p ∈ B, g (α p) ≤ ∑ p ∈ A, g (α p) + if SB ≤ SA then 0 else g (SB - SA) at hsep_g
    simp only [hnot, ↓reduceIte] at hsep_g
    have hlogY_le : Real.log Y ≤ -Real.log (2 - X) := by
      have hexp : Real.exp (-(SB - SA)) = X := by
        rw [show -(SB - SA) = SA - SB by ring, ← hlogX, Real.exp_log hX_pos]
      have hg_r : g (SB - SA) = (SB - SA) - Real.log (2 - X) := by
        simp only [g, hexp]
      linarith
    have h2X_pos : 0 < 2 - X := by linarith
    have hY_le_inv : Y ≤ 1 / (2 - X) := by
      rw [← Real.log_le_log_iff hY_pos (by positivity), one_div, Real.log_inv]
      exact hlogY_le
    -- Pure algebra: `1 / (2 - X) ≤ (1 + Q * X) / (Q + 1)` on `[(Q - 1) / Q, 1]`!
    have hpinch : 1 / (2 - X) ≤ (1 + Q * X) / (Q + 1) := by
      rw [div_le_div_iff₀ h2X_pos (by linarith)]
      have hQX : Q - 1 ≤ Q * X := by
        have := mul_le_mul_of_nonneg_left (le_of_lt hX_lo) (show 0 ≤ Q by linarith)
        rwa [mul_div_cancel₀ _ (show Q ≠ 0 by linarith)] at this
      have hfact : (1 + Q * X) * (2 - X) - 1 * (Q + 1) = (1 - X) * (Q * X - (Q - 1)) := by ring
      nlinarith
    have hY_le_chord : Y ≤ (1 + Q * X) / (Q + 1) := le_trans hY_le_inv hpinch
    have hQ1_pos : 0 < Q + 1 := by linarith
    have := mul_le_mul_of_nonneg_left hY_le_chord (le_of_lt hQ1_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hQ1_pos)] at this

/-! #### Concrete Integer Corollaries of Theorem 4 for `φ` and `σ₁` -/

private lemma totient_div_prod (n : ℕ) (hn : n ≠ 0) :
    (Nat.totient n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := Nat.totient_eq_mul_prod_factors n
  have hR : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hQ := congr_arg (fun q : ℚ => (q : ℝ)) h
    simpa [Rat.cast_prod] using hQ
  rw [hR, mul_div_cancel_left₀ _ hnR]
  refine Finset.prod_congr rfl fun p _ => by simp [one_div]

private lemma prod_one_add_le_sigma_div (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) ≤ (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact absurd rfl hn
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ j =>
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp, Finset.prod_singleton,
          ArithmeticFunction.sigma_one_apply_prime_pow hp]
      have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (j + 2) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hle := Finset.sum_le_sum_of_subset (f := fun i => p ^ i) hsub
      rw [Finset.sum_pair (by omega : j ≠ j + 1)] at hle
      have hleR : ((p ^ j + p ^ (j + 1) : ℕ) : ℝ) ≤ ((∑ i ∈ Finset.range (j + 2), p ^ i : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hden : (0 : ℝ) < ((p ^ (j + 1) : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hden]
      have hEq : (1 + (1 : ℝ) / (p : ℝ)) * ((p ^ (j + 1) : ℕ) : ℝ) = ((p ^ j + p ^ (j + 1) : ℕ) : ℝ) := by
        push_cast
        have hpne : (p : ℝ) ≠ 0 := ne_of_gt hppos
        rw [pow_succ]; field_simp; ring
      linarith
  | coprime a b ha hb hc iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [Nat.primeFactors_mul ha0 hb0, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hc),
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc]
    have hmul := mul_le_mul (iha ha0) (ihb hb0) (Finset.prod_nonneg fun p _ => by positivity) (by positivity)
    have hcast : ((ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b : ℕ) : ℝ) / ((a * b : ℕ) : ℝ) =
        ((ArithmeticFunction.sigma 1 a : ℝ) / a) * ((ArithmeticFunction.sigma 1 b : ℝ) / b) := by
      push_cast; ring
    linarith

/-- Theorem 4 Facet 1 (`P₀ = 1, q = 2`): `3 * n^2 ≤ σ₁(n) * (n + 2 * φ(n))` (equality at `n = 0, 1, 2`). -/
theorem three_mul_sq_le_sigma_mul_self_add_two_totient (n : ℕ) :
    3 * n ^ 2 ≤ ArithmeticFunction.sigma 1 n * (n + 2 * Nat.totient n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hB : ∀ p ∈ n.primeFactors, p ∉ (1 : ℕ).primeFactors → (2 : ℝ) ≤ (p : ℝ) := fun p hp _ => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h := primorial_upper_hull_inv_psi_euler 1 n 1 le_rfl 2 (by norm_num) (by simp) hB
  simp only [pow_one, Nat.primeFactors_one, Finset.prod_empty, div_one] at h
  rw [← totient_div_prod n hn] at h
  have hsig_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) / n := by
    have h1 : 0 < ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) := Finset.prod_pos fun p _ => by positivity
    exact lt_of_lt_of_le h1 (prod_one_add_le_sigma_div n hn)
  have hpsi_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_pos fun p _ => by positivity
  have hinv_le : 1 / ((ArithmeticFunction.sigma 1 n : ℝ) / n) ≤ 1 / (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ))) :=
    one_div_le_one_div_of_le hpsi_pos (prod_one_add_le_sigma_div n hn)
  have hcomb : (2 + 1) * (1 / ((ArithmeticFunction.sigma 1 n : ℝ) / n)) ≤ 1 + 2 * ((Nat.totient n : ℝ) / n) := by
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsigN : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) := by
    have := mul_pos hsig_pos hnpos; rwa [div_mul_cancel₀ _ (ne_of_gt hnpos)] at this
  have hR : 3 * (n : ℝ) ^ 2 ≤ (ArithmeticFunction.sigma 1 n : ℝ) * ((n : ℝ) + 2 * (Nat.totient n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (mul_pos hsigN hnpos))
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hsne : (ArithmeticFunction.sigma 1 n : ℝ) ≠ 0 := ne_of_gt hsigN
    field_simp at hmul
    linarith
  exact_mod_cast hR

/-- Theorem 4 Facet 2 (`P₁ = 2, q = 3`): `6 * n^2 ≤ σ₁(n) * (n + 6 * φ(n))` (equality at `n = 0, 2, 6`). -/
theorem six_mul_sq_le_sigma_mul_self_add_six_totient (n : ℕ) :
    6 * n ^ 2 ≤ ArithmeticFunction.sigma 1 n * (n + 6 * Nat.totient n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpf2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  have hA : ∀ p ∈ (2 : ℕ).primeFactors, p ∉ n.primeFactors → (p : ℝ) ≤ 3 := by
    intro p hp _; rw [hpf2, Finset.mem_singleton] at hp; rw [hp]; norm_num
  have hB : ∀ p ∈ n.primeFactors, p ∉ (2 : ℕ).primeFactors → (3 : ℝ) ≤ (p : ℝ) := by
    intro p hp hp2
    rw [hpf2, Finset.mem_singleton] at hp2
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (show 3 ≤ p by omega)
  have h := primorial_upper_hull_inv_psi_euler 2 n 1 le_rfl 3 (by norm_num) hA hB
  simp only [pow_one, hpf2, Finset.prod_singleton] at h
  rw [← totient_div_prod n hn] at h
  have hpsi_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_pos fun p _ => by positivity
  have hsig_le := prod_one_add_le_sigma_div n hn
  have hsig_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) / n := lt_of_lt_of_le hpsi_pos hsig_le
  have hinv_le : (1 + (1 : ℝ) / (2 : ℕ)) / ((ArithmeticFunction.sigma 1 n : ℝ) / n) ≤
      (1 + (1 : ℝ) / (2 : ℕ)) / (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ))) :=
    div_le_div_of_nonneg_left (by norm_num) hpsi_pos hsig_le
  have hcomb : (3 + 1) * ((1 + (1 : ℝ) / (2 : ℕ)) / ((ArithmeticFunction.sigma 1 n : ℝ) / n)) ≤
      1 + 3 * (((Nat.totient n : ℝ) / n) / (1 - (1 : ℝ) / (2 : ℕ))) := by
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsigN : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) := by
    have := mul_pos hsig_pos hnpos; rwa [div_mul_cancel₀ _ (ne_of_gt hnpos)] at this
  have hR : 6 * (n : ℝ) ^ 2 ≤ (ArithmeticFunction.sigma 1 n : ℝ) * ((n : ℝ) + 6 * (Nat.totient n : ℝ)) := by
    norm_num at hcomb
    have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (mul_pos hsigN hnpos))
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hsne : (ArithmeticFunction.sigma 1 n : ℝ) ≠ 0 := ne_of_gt hsigN
    field_simp at hmul
    linarith
  exact_mod_cast hR

/-- Theorem 4 Facet 3 (`P₂ = 6, q = 5`): `12 * n^2 ≤ σ₁(n) * (n + 15 * φ(n))` (equality at `n = 0, 6, 30`). -/
theorem twelve_mul_sq_le_sigma_mul_self_add_fifteen_totient (n : ℕ) :
    12 * n ^ 2 ≤ ArithmeticFunction.sigma 1 n * (n + 15 * Nat.totient n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  have hA : ∀ p ∈ (6 : ℕ).primeFactors, p ∉ n.primeFactors → (p : ℝ) ≤ 5 := by
    intro p hp _; rw [hpf6] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hB : ∀ p ∈ n.primeFactors, p ∉ (6 : ℕ).primeFactors → (5 : ℝ) ≤ (p : ℝ) := by
    intro p hp hp6
    rw [hpf6] at hp6
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have h5 : 5 ≤ p := by
      by_contra hlt
      have h2 := hp_pr.two_le
      have hlt5 : p < 5 := by omega
      interval_cases p
      · exact hp6 (by decide)
      · exact hp6 (by decide)
      · norm_num at hp_pr
    exact_mod_cast h5
  have h := primorial_upper_hull_inv_psi_euler 6 n 1 le_rfl 5 (by norm_num) hA hB
  simp only [pow_one, hpf6] at h
  rw [← totient_div_prod n hn] at h
  have hprod_add : ∏ p ∈ ({2, 3} : Finset ℕ), (1 + (1 : ℝ) / (p : ℝ)) = 2 := by norm_num
  have hprod_sub : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - (1 : ℝ) / (p : ℝ)) = 1 / 3 := by norm_num
  rw [hprod_add, hprod_sub] at h
  have hpsi_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_pos fun p _ => by positivity
  have hsig_le := prod_one_add_le_sigma_div n hn
  have hsig_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) / n := lt_of_lt_of_le hpsi_pos hsig_le
  have hinv_le : (2 : ℝ) / ((ArithmeticFunction.sigma 1 n : ℝ) / n) ≤
      (2 : ℝ) / (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ))) :=
    div_le_div_of_nonneg_left (by norm_num) hpsi_pos hsig_le
  have hcomb : (5 + 1) * ((2 : ℝ) / ((ArithmeticFunction.sigma 1 n : ℝ) / n)) ≤
      1 + 5 * (((Nat.totient n : ℝ) / n) / (1 / 3)) := by
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsigN : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) := by
    have := mul_pos hsig_pos hnpos; rwa [div_mul_cancel₀ _ (ne_of_gt hnpos)] at this
  have hR : 12 * (n : ℝ) ^ 2 ≤ (ArithmeticFunction.sigma 1 n : ℝ) * ((n : ℝ) + 15 * (Nat.totient n : ℝ)) := by
    norm_num at hcomb
    have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (mul_pos hsigN hnpos))
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hsne : (ArithmeticFunction.sigma 1 n : ℝ) ≠ 0 := ne_of_gt hsigN
    field_simp at hmul
    linarith
  exact_mod_cast hR

/-! ### Part 4: Theorem 5 — Cross-Power `(ψ_k/n^k, ψ_{2k}/n^{2k})` Primorial UPPER Convex Hull -/

/-- **Theorem 5 (Track 4A — Two-Curve Pinch):**
For any `k ≥ 1`, any `P, n : ℕ`, and any real threshold `q > 1` separating `P`'s absent
primes (`≤ q`) from `n`'s new primes (`≥ q`) — in particular every primorial `P = P_r`
with `q = p_{r+1}` and every `n ≥ 1`:
```
  q^k * (∏_{p|n} (1 + 1/p^(2k))) / (∏_{p|P} (1 + 1/p^(2k)))
    ≤ (q^k - 1) + (∏_{p|n} (1 + 1/p^k)) / (∏_{p|P} (1 + 1/p^k)).
``` -/
theorem primorial_upper_hull_psi2k_euler (P n k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq : 1 < q)
    (hA_le : ∀ p ∈ P.primeFactors, p ∉ n.primeFactors → (p : ℝ) ≤ q)
    (hB_ge : ∀ p ∈ n.primeFactors, p ∉ P.primeFactors → q ≤ (p : ℝ)) :
    q ^ k * ((∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ (2 * k))) /
             (∏ p ∈ P.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ (2 * k)))) ≤
      (q ^ k - 1) + (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ k)) /
                    (∏ p ∈ P.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ k)) := by
  classical
  set Q : ℝ := q ^ k
  have hQ : 1 < Q := one_lt_pow₀ hq (by omega : k ≠ 0)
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
  have hC1_ne : (∏ p ∈ C, (1 + (1 : ℝ) / (p : ℝ) ^ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hC2_ne : (∏ p ∈ C, (1 + (1 : ℝ) / (p : ℝ) ^ (2 * k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  rw [hn_split, hP_split]
  simp only [Finset.prod_union hdisjB, Finset.prod_union hdisjA]
  rw [mul_div_mul_left _ _ hC2_ne, mul_div_mul_left _ _ hC1_ne]
  set X := (∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ) ^ k)) / (∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ) ^ k))
  set Y := (∏ p ∈ B, (1 + (1 : ℝ) / (p : ℝ) ^ (2 * k))) / (∏ p ∈ A, (1 + (1 : ℝ) / (p : ℝ) ^ (2 * k)))
  have hX_pos : 0 < X := div_pos (Finset.prod_pos fun p _ => by positivity) (Finset.prod_pos fun p _ => by positivity)
  have hY_pos : 0 < Y := div_pos (Finset.prod_pos fun p _ => by positivity) (Finset.prod_pos fun p _ => by positivity)
  -- Parameterize via `α(p) = log(1 + 1/p^k) ∈ (0, log 2)` and `g(t) = log(1 + (exp t - 1)^2)` on `[0, log 2)`!
  let α : ℕ → ℝ := fun p => Real.log (1 + (1 : ℝ) / (p : ℝ) ^ k)
  let m : ℝ := Real.log (1 + (1 : ℝ) / Q)
  let R : ℝ := Real.log 2
  let g : ℝ → ℝ := fun t => Real.log (1 + (Real.exp t - 1) ^ 2)
  let g' : ℝ → ℝ := fun t => 2 * Real.exp t * (Real.exp t - 1) / (1 + (Real.exp t - 1) ^ 2)
  have hQ_pos : 0 < Q := by linarith
  have hm0 : 0 < m := Real.log_pos (by linarith [show (0 : ℝ) < 1 / Q by positivity])
  have hmR : m < R := Real.log_lt_log (by positivity)
    (by linarith [show (1 : ℝ) / Q < 1 by rw [div_lt_one hQ_pos]; linarith])
  have hα_in : ∀ p : ℕ, Nat.Prime p → 0 < α p ∧ α p < R := by
    intro p hp
    have hgt1 : (1 : ℝ) < (p : ℝ) ^ k := one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by omega : k ≠ 0)
    have hinv0 : 0 < (1 : ℝ) / (p : ℝ) ^ k := by positivity
    have hinv1 : (1 : ℝ) / (p : ℝ) ^ k < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact ⟨Real.log_pos (by linarith), Real.log_lt_log (by linarith) (by linarith)⟩
  have hA_bd : ∀ p ∈ A, m ≤ α p ∧ α p < R := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have hp_le : (p : ℝ) ≤ q := hA_le p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
    have hpow : (p : ℝ) ^ k ≤ Q := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le k
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      positivity
    have hinv : (1 : ℝ) / Q ≤ (1 : ℝ) / (p : ℝ) ^ k := one_div_le_one_div_of_le hp_pos hpow
    exact ⟨Real.log_le_log (by positivity) (by linarith), (hα_in p hp_pr).2⟩
  have hB_bd : ∀ p ∈ B, 0 ≤ α p ∧ α p ≤ m := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have hq_le : q ≤ (p : ℝ) := hB_ge p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
    have hpow : Q ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by linarith) hq_le k
    have hinv : (1 : ℝ) / (p : ℝ) ^ k ≤ (1 : ℝ) / Q := one_div_le_one_div_of_le hQ_pos hpow
    exact ⟨le_of_lt (hα_in p hp_pr).1, Real.log_le_log (by positivity) (by linarith)⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : 0 ≤ g' 0 := by simp [g']
  have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) R, HasDerivAt g (g' x) x := by
    intro x _
    have hpos : 0 < 1 + (Real.exp x - 1) ^ 2 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const 1
    have h2 : HasDerivAt (fun y : ℝ => (Real.exp y - 1) ^ 2) (2 * (Real.exp x - 1) ^ (2 - 1) * Real.exp x) x :=
      h1.pow 2
    have h3 : HasDerivAt (fun y : ℝ => 1 + (Real.exp y - 1) ^ 2) (2 * (Real.exp x - 1) ^ (2 - 1) * Real.exp x) x :=
      h2.const_add 1
    have h4 := h3.log (ne_of_gt hpos)
    have heq : 2 * (Real.exp x - 1) ^ (2 - 1) * Real.exp x / (1 + (Real.exp x - 1) ^ 2) = g' x := by
      simp only [g']; ring
    rw [heq] at h4
    exact h4
  -- On `[0, log 2)`, `s = exp t - 1 ∈ [0, 1)`, and `g'(t) = 2s(1+s)/(1+s^2)` is increasing in `s`!
  have hg'_mono : MonotoneOn g' (Set.Ico (0 : ℝ) R) := by
    intro a ha b hb hab
    simp only [g']
    set sa := Real.exp a - 1
    set sb := Real.exp b - 1
    have hsa0 : 0 ≤ sa := by have := Real.one_le_exp ha.1; linarith
    have hsa1 : sa < 1 := by
      have : Real.exp a < Real.exp R := Real.exp_lt_exp.mpr ha.2
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this; linarith
    have hsb0 : 0 ≤ sb := by have := Real.one_le_exp hb.1; linarith
    have hsb1 : sb < 1 := by
      have : Real.exp b < Real.exp R := Real.exp_lt_exp.mpr hb.2
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this; linarith
    have hsab : sa ≤ sb := by have := Real.exp_le_exp.mpr hab; linarith
    have hea : Real.exp a = sa + 1 := by ring
    have heb : Real.exp b = sb + 1 := by ring
    rw [hea, heb, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfact : 2 * (sb + 1) * sb * (1 + sa ^ 2) - 2 * (sa + 1) * sa * (1 + sb ^ 2) =
        2 * (sb - sa) * ((1 - sa * sb) + (sa + sb)) := by ring
    have hprod_lt1 : 0 ≤ 1 - sa * sb := by nlinarith
    nlinarith
  have hβ_eq : ∀ p : ℕ, Real.log (1 + (1 : ℝ) / (p : ℝ) ^ (2 * k)) = g (α p) := by
    intro p
    simp only [g, α]
    rw [Real.exp_log (by positivity)]
    have : ((1 + (1 : ℝ) / (p : ℝ) ^ k) - 1) ^ 2 = (1 : ℝ) / (p : ℝ) ^ (2 * k) := by
      rw [add_sub_cancel_left, div_pow, one_pow, ← pow_mul, mul_comm k 2]
    rw [this]
  set SA := ∑ p ∈ A, α p
  set SB := ∑ p ∈ B, α p
  have hlogX : Real.log X = SB - SA := by
    simp only [X]
    rw [Real.log_div (ne_of_gt (Finset.prod_pos fun p _ => by positivity))
                     (ne_of_gt (Finset.prod_pos fun p _ => by positivity)),
        Real.log_prod fun p _ => ne_of_gt (by positivity),
        Real.log_prod fun p _ => ne_of_gt (by positivity)]
  have hlogY : Real.log Y = ∑ p ∈ B, g (α p) - ∑ p ∈ A, g (α p) := by
    simp only [Y]
    rw [Real.log_div (ne_of_gt (Finset.prod_pos fun p _ => by positivity))
                     (ne_of_gt (Finset.prod_pos fun p _ => by positivity)),
        Real.log_prod fun p _ => ne_of_gt (by positivity),
        Real.log_prod fun p _ => ne_of_gt (by positivity),
        Finset.sum_congr rfl fun p _ => hβ_eq p,
        Finset.sum_congr rfl fun p _ => hβ_eq p]
  -- Two-Curve Pinch: split on `X ≤ 1 ∨ 1 + 1/Q ≤ X` (Curve 1: `Y ≤ X^lam`) vs `1 < X < 1 + 1/Q` (Curve 2: `Y ≤ 1 + (X - 1)^2`)!
  by_cases hout : X ≤ 1 ∨ 1 + 1 / Q ≤ X
  · set lam := g m / m
    have hgm_eq : g m = Real.log (1 + (1 : ℝ) / Q ^ 2) := by
      simp only [g, m]
      rw [Real.exp_log (by positivity)]
      have : ((1 + (1 : ℝ) / Q) - 1) ^ 2 = (1 : ℝ) / Q ^ 2 := by
        rw [add_sub_cancel_left, div_pow, one_pow]
      rw [this]
    have hlam0 : 0 < lam := div_pos (by
      rw [hgm_eq]
      exact Real.log_pos (by linarith [show (0 : ℝ) < 1 / Q ^ 2 by positivity])) hm0
    have hlam1 : lam < 1 := by
      rw [div_lt_one hm0, hgm_eq]
      have hlt : 1 + (1 : ℝ) / Q ^ 2 < 1 + (1 : ℝ) / Q := by
        have : (1 : ℝ) / Q ^ 2 < (1 : ℝ) / Q := by
          rw [div_lt_div_iff₀ (by positivity) hQ_pos]; nlinarith
        linarith
      exact Real.log_lt_log (by positivity) hlt
    have hB_g : ∑ p ∈ B, g (α p) ≤ lam * SB := by
      calc ∑ p ∈ B, g (α p)
          ≤ ∑ p ∈ B, (g m / m) * α p := Finset.sum_le_sum fun p hp =>
            abs_le_secant (R := R) hg0 hg_deriv hg'_mono (hB_bd p hp).1 (hB_bd p hp).2 hm0 hmR
        _ = lam * SB := by rw [← Finset.mul_sum]
    have hA_g : lam * SA ≤ ∑ p ∈ A, g (α p) := by
      calc lam * SA
          = ∑ p ∈ A, (g m / m) * α p := by rw [Finset.mul_sum]
        _ ≤ ∑ p ∈ A, g (α p) := Finset.sum_le_sum fun p hp =>
            abs_ge_secant (R := R) hg0 hg_deriv hg'_mono (hA_bd p hp).1 hm0 (hA_bd p hp).2
    have hlogY_le : Real.log Y ≤ lam * Real.log X := by rw [hlogY, hlogX]; linarith
    have hY_le_pow : Y ≤ X ^ lam := by
      rw [← Real.log_le_log_iff hY_pos (Real.rpow_pos_of_pos hX_pos lam), Real.log_rpow hX_pos]
      exact hlogY_le
    have hab : (1 : ℝ) < 1 + 1 / Q := by linarith [show (0 : ℝ) < 1 / Q by positivity]
    have hpow_b : (1 + 1 / Q) ^ lam = 1 + 1 / Q ^ 2 := by
      rw [← Real.exp_log (show 0 < 1 + 1 / Q by positivity), ← Real.exp_mul]
      have hmul : Real.log (1 + 1 / Q) * lam = Real.log (1 + 1 / Q ^ 2) := by
        simp only [lam, hgm_eq, m]
        have hmne : Real.log (1 + 1 / Q) ≠ 0 := ne_of_gt hm0
        exact mul_div_cancel₀ _ hmne
      rw [hmul, Real.exp_log (by positivity)]
    have hsec := rpow_le_secant_outside hlam0 hlam1 zero_lt_one hab hX_pos hout
    rw [Real.one_rpow, hpow_b] at hsec
    have hchord_eq : 1 + ((1 + 1 / Q ^ 2 - 1) / (1 + 1 / Q - 1)) * (X - 1) = ((Q - 1) + X) / Q := by
      have hQne : Q ≠ 0 := by linarith
      field_simp
      ring
    rw [hchord_eq] at hsec
    have hY_le_chord : Y ≤ ((Q - 1) + X) / Q := le_trans hY_le_pow hsec
    have := mul_le_mul_of_nonneg_left hY_le_chord (le_of_lt hQ_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hQ_pos)] at this
  · -- Curve 2: `1 < X < 1 + 1/Q` ⇒ `Y ≤ 1 + (X - 1)^2 ≤ ((Q - 1) + X) / Q`!
    have hX_lo : 1 < X := by by_contra hle; exact hout (Or.inl (le_of_not_gt hle))
    have hX_hi : X < 1 + 1 / Q := by by_contra hge; exact hout (Or.inr (le_of_not_gt hge))
    have hSB_gt_SA : SA < SB := by
      have : 0 < Real.log X := Real.log_pos hX_lo
      linarith [hlogX]
    have hdiff_ltR : SB - SA < R := by
      have hlt : Real.log X < m := Real.log_lt_log hX_pos hX_hi
      linarith [hlogX, hmR]
    have hsep_g := separated_convex_sum_le (R := R) A B α α m hm0 hmR hg0 hg'0 hg_deriv hg'_mono
      hA_bd hB_bd hdiff_ltR
    have hnot : ¬ SB ≤ SA := not_le.mpr hSB_gt_SA
    change ∑ p ∈ B, g (α p) ≤ ∑ p ∈ A, g (α p) + if SB ≤ SA then 0 else g (SB - SA) at hsep_g
    simp only [hnot, ↓reduceIte] at hsep_g
    have hlogY_le : Real.log Y ≤ Real.log (1 + (X - 1) ^ 2) := by
      have hexp : Real.exp (SB - SA) = X := by rw [← hlogX, Real.exp_log hX_pos]
      have hg_r : g (SB - SA) = Real.log (1 + (X - 1) ^ 2) := by simp only [g, hexp]
      linarith
    have hY_le_quad : Y ≤ 1 + (X - 1) ^ 2 :=
      (Real.log_le_log_iff hY_pos (by positivity)).mp hlogY_le
    -- Pure algebra: `Q * (1 + (X - 1)^2) ≤ (Q - 1) + X` on `[1, 1 + 1/Q]`!
    have hQX : Q * (X - 1) ≤ 1 := by
      have : X - 1 ≤ 1 / Q := by linarith
      have := mul_le_mul_of_nonneg_left this (le_of_lt hQ_pos)
      rwa [mul_one_div_cancel (ne_of_gt hQ_pos)] at this
    have hfact : (Q - 1) + X - Q * (1 + (X - 1) ^ 2) = (X - 1) * (1 - Q * (X - 1)) := by ring
    nlinarith

end PrimorialConvexHulls
