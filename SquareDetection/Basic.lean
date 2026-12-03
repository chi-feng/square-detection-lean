import Mathlib

/-!
# Counting squares in a 0-1 matrix through a 4-partite hyperclique sum

A 0-1 matrix of side `n` is given by the finite set `S` of its ones, a subset of
`[0, n) × [0, n)` in (row, column) coordinates.

The two main theorems say that the number of squares equals a sum over four
indices of a product of four 0-1 arrays, each of which ignores one index.
Such a sum is the number of 4-hypercliques of a 4-partite 3-uniform hypergraph.
The theorems say nothing about running time.
-/

namespace SquareDetection

open Finset

/-- The cells of an `n × n` matrix. -/
def box (n : ℕ) : Finset (ℤ × ℤ) := Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n

/-- Membership in `S` transported along equal coordinates. -/
theorem mem_of_eq {S : Finset (ℤ × ℤ)} {a b a' b' : ℤ} (h : (a, b) ∈ S) (ha : a' = a)
    (hb : b' = b) : (a', b') ∈ S := by
  subst ha hb; exact h

/-- Both coordinates of a one of a matrix inside `box n` lie in `[0, n)`. -/
theorem bounds_of_mem {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ⊆ box n) {x y : ℤ}
    (h : (x, y) ∈ S) : 0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < n := by
  have := hS h
  simp only [box, Finset.mem_product, Finset.mem_Ico] at this
  omega

/-! ## Axis-parallel squares (Theorem 1 of the note) -/

/-- Axis-parallel squares `(i, j, k)` with `k ≥ 1` whose four corners are ones. -/
def axisSquares (n : ℕ) (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ × ℤ) :=
  (Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n ×ˢ Ico (1 : ℤ) n).filter fun u =>
    (u.1, u.2.1) ∈ S ∧ (u.1, u.2.1 + u.2.2) ∈ S ∧
    (u.1 + u.2.2, u.2.1 + u.2.2) ∈ S ∧ (u.1 + u.2.2, u.2.1) ∈ S

/-- The matrix read on residues modulo `N`: cell `(r, c)` is a one when its
representative in `[0, N)²` is a one. -/
def cell (N : ℕ) (S : Finset (ℤ × ℤ)) (r c : ℤ) : ℕ :=
  if (r % (N : ℤ), c % (N : ℤ)) ∈ S then 1 else 0

/-- The integers in `[0, B⁴)` whose base-`B` digit at position `t` is zero. -/
def digitFree (B t : ℕ) : Finset ℤ :=
  (Ico (0 : ℤ) ((B : ℤ) ^ 4)).filter fun x => (x / (B : ℤ) ^ t) % (B : ℤ) = 0

/-- The hyperclique sum of Theorem 1. With `u = x₁e₁ + x₂e₂ + x₃e₃ + x₄e₄`, that is
`u = (-x₃ - x₄, -x₂ - x₃, x₁ + x₂ + x₃ + x₄)`, the four factors are the four corners
`(i, j)`, `(i, j + k)`, `(i + k, j + k)`, `(i + k, j)` of `u = (i, j, k)`.
The first factor ignores `x₁`, the second `x₂`, the third `x₃`, the fourth `x₄`. -/
def axisSum (B : ℕ) (S : Finset (ℤ × ℤ)) : ℕ :=
  ∑ x₁ ∈ digitFree B 0, ∑ x₂ ∈ digitFree B 1, ∑ x₃ ∈ digitFree B 2, ∑ x₄ ∈ digitFree B 3,
    cell (B ^ 4) S (-x₃ - x₄) (-x₂ - x₃) * cell (B ^ 4) S (-x₃ - x₄) (x₁ + x₄) *
    cell (B ^ 4) S (x₁ + x₂) (x₁ + x₄) * cell (B ^ 4) S (x₁ + x₂) (-x₂ - x₃)

/-! ### Helpers for Theorem 1 -/

/-- `cell` reads its arguments only modulo `N`. -/
theorem cell_congr (N : ℕ) (S : Finset (ℤ × ℤ)) {r c r' c' : ℤ} (hr : r % N = r' % N)
    (hc : c % N = c' % N) : cell N S r c = cell N S r' c' := by
  unfold cell; rw [hr, hc]

/-- Reduction modulo `N` of a sum of two reduced terms. -/
theorem emod_eq_add_emod {a b c N : ℤ} (h : c = a + b) : c % N = (a % N + b % N) % N := by
  rw [← Int.add_emod, h]

/-- The value of `x % N` when `x` is `a + N * q` with `a ∈ [0, N)`. -/
theorem emod_eq_of_eq_add_mul {x a N : ℤ} (q : ℤ) (h : x = a + N * q) (h0 : 0 ≤ a)
    (h1 : a < N) : x % N = a := by
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

/-- For `a ∈ [0, 2N)`, the residue `a % N` is `a` or `a - N`. -/
theorem emod_cases {a N : ℤ} (h0 : 0 ≤ a) (h1 : a < 2 * N) :
    (a < N ∧ a % N = a) ∨ (N ≤ a ∧ a % N = a - N) := by
  rcases lt_or_ge a N with h | h
  · exact Or.inl ⟨h, Int.emod_eq_of_lt h0 h⟩
  · exact Or.inr ⟨h, emod_eq_of_eq_add_mul 1 (by ring) (by omega) (by omega)⟩

/-- Digit lifting: if `x` and `y` agree modulo `P` and both have base-`B` digit zero at the
place `P`, then they agree modulo `P * B`. -/
theorem dvd_mul_of_digit {B P x y : ℤ} (hx : x / P % B = 0) (hy : y / P % B = 0)
    (hxy : P ∣ x - y) : P * B ∣ x - y := by
  have ex : x = x % P + P * B * (x / P / B) := by
    have h1 := Int.emod_add_mul_ediv x P
    have h2 := Int.emod_add_mul_ediv (x / P) B
    rw [hx, zero_add] at h2
    calc x = x % P + P * (x / P) := h1.symm
      _ = x % P + P * (B * (x / P / B)) := by rw [h2]
      _ = _ := by ring
  have ey : y = y % P + P * B * (y / P / B) := by
    have h1 := Int.emod_add_mul_ediv y P
    have h2 := Int.emod_add_mul_ediv (y / P) B
    rw [hy, zero_add] at h2
    calc y = y % P + P * (y / P) := h1.symm
      _ = y % P + P * (B * (y / P / B)) := by rw [h2]
      _ = _ := by ring
  have hmod : x % P = y % P :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hxy)
  exact ⟨x / P / B - y / P / B, by linear_combination ex - ey + hmod⟩

/-- The integers of `[0, P * B * M)` whose digit at the place `P` is zero are as many as the
integers of `[0, P * M)`: delete that digit, or insert a zero digit. -/
theorem card_filter_digit {B P M : ℤ} (hB : 0 < B) (hP : 0 < P) :
    ((Ico 0 (P * B * M)).filter fun x => x / P % B = 0).card = (Ico 0 (P * M)).card := by
  have hPB : 0 < P * B := mul_pos hP hB
  apply Finset.card_nbij' (fun x => x % P + P * (x / (P * B)))
    (fun y => y % P + P * B * (y / P))
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hx
    simp only [Finset.coe_Ico, Set.mem_Ico]
    obtain ⟨⟨h0, h1⟩, -⟩ := hx
    have r0 := Int.emod_nonneg x hP.ne'
    have r1 := Int.emod_lt_of_pos x hP
    have q0 : 0 ≤ x / (P * B) := Int.ediv_nonneg h0 hPB.le
    have q1 : x / (P * B) < M := (Int.ediv_lt_iff_lt_mul hPB).mpr (by linarith)
    constructor
    · positivity
    · nlinarith
  · intro y hy
    simp only [Finset.coe_Ico, Set.mem_Ico] at hy
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
    obtain ⟨h0, h1⟩ := hy
    have r0 := Int.emod_nonneg y hP.ne'
    have r1 := Int.emod_lt_of_pos y hP
    have q0 : 0 ≤ y / P := Int.ediv_nonneg h0 hP.le
    have q1 : y / P < M := (Int.ediv_lt_iff_lt_mul hP).mpr (by linarith)
    have hdiv : (y % P + P * B * (y / P)) / P = B * (y / P) := by
      rw [mul_assoc, Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt r0 r1, zero_add]
    refine ⟨⟨by positivity, by nlinarith⟩, ?_⟩
    rw [hdiv, Int.mul_emod_right]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hx
    obtain ⟨⟨h0, h1⟩, hd⟩ := hx
    have r0 := Int.emod_nonneg x hP.ne'
    have r1 := Int.emod_lt_of_pos x hP
    dsimp only
    have hm : (x % P + P * (x / (P * B))) % P = x % P := by
      rw [Int.add_mul_emod_self_left, Int.emod_emod]
    have hq : (x % P + P * (x / (P * B))) / P = x / (P * B) := by
      rw [Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt r0 r1, zero_add]
    rw [hm, hq]
    have h1 := Int.emod_add_mul_ediv x P
    have h2 := Int.emod_add_mul_ediv (x / P) B
    rw [hd, zero_add, Int.ediv_ediv_of_nonneg hP.le] at h2
    calc x % P + P * B * (x / (P * B)) = x % P + P * (B * (x / (P * B))) := by ring
      _ = x := by rw [h2, h1]
  · intro y hy
    simp only [Finset.coe_Ico, Set.mem_Ico] at hy
    obtain ⟨h0, h1⟩ := hy
    have r0 := Int.emod_nonneg y hP.ne'
    have r1 := Int.emod_lt_of_pos y hP
    dsimp only
    have hm : (y % P + P * B * (y / P)) % P = y % P := by
      rw [mul_assoc, Int.add_mul_emod_self_left, Int.emod_emod]
    have hq : (y % P + P * B * (y / P)) / (P * B) = y / P := by
      rw [Int.add_mul_ediv_left _ _ hPB.ne', Int.ediv_eq_zero_of_lt r0 (by nlinarith), zero_add]
    rw [hm, hq, Int.emod_add_mul_ediv]

/-- Each `digitFree B t` with `t ≤ 3` has `B ^ 3` elements. -/
theorem card_digitFree {B t : ℕ} (hB : 0 < B) (ht : t ≤ 3) : (digitFree B t).card = B ^ 3 := by
  have hB' : (0 : ℤ) < B := by exact_mod_cast hB
  have h4 : (B : ℤ) ^ 4 = (B : ℤ) ^ t * B * (B : ℤ) ^ (3 - t) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  unfold digitFree
  rw [h4, card_filter_digit hB' (by positivity), Int.card_Ico, ← pow_add,
    show t + (3 - t) = 3 by omega, sub_zero, ← Nat.cast_pow, Int.toNat_natCast]

/-- The change of variables `x ↦ x₁e₁ + x₂e₂ + x₃e₃ + x₄e₄` modulo `B ^ 4` of the note. -/
def phi (B : ℕ) (x : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  ((-x.2.2.1 - x.2.2.2) % ((B ^ 4 : ℕ) : ℤ), (-x.2.1 - x.2.2.1) % ((B ^ 4 : ℕ) : ℤ),
    (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % ((B ^ 4 : ℕ) : ℤ))

/-- The product of the four corner cells of `u = (i, j, k)`, read modulo `N`. -/
def cornerProd (N : ℕ) (S : Finset (ℤ × ℤ)) (u : ℤ × ℤ × ℤ) : ℕ :=
  cell N S u.1 u.2.1 * cell N S u.1 (u.2.1 + u.2.2) * cell N S (u.1 + u.2.2) (u.2.1 + u.2.2) *
    cell N S (u.1 + u.2.2) u.2.1

/-- Part (ii) of the note: each factor of `axisSum` is a corner cell of `phi B x`, so
`axisSum` is the sum of the corner products over the images `phi B x`. -/
theorem axisSum_eq_sum_phi (B : ℕ) (S : Finset (ℤ × ℤ)) :
    axisSum B S = ∑ x ∈ digitFree B 0 ×ˢ digitFree B 1 ×ˢ digitFree B 2 ×ˢ digitFree B 3,
      cornerProd (B ^ 4) S (phi B x) := by
  unfold axisSum
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
    Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
  simp only [cornerProd, phi]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
  · exact cell_congr _ _ (Int.emod_emod _ _).symm (Int.emod_emod _ _).symm
  · exact cell_congr _ _ (Int.emod_emod _ _).symm (emod_eq_add_emod (by ring))
  · exact cell_congr _ _ (emod_eq_add_emod (by ring)) (emod_eq_add_emod (by ring))
  · exact cell_congr _ _ (emod_eq_add_emod (by ring)) (Int.emod_emod _ _).symm

/-- Part (i) of the note, injectivity: digit lifting through the places `1, B, B², B³` shows
that two tuples with the same image differ by multiples of `B ^ 4` in every coordinate. -/
theorem phi_injOn (B : ℕ) :
    Set.InjOn (phi B) ↑(digitFree B 0 ×ˢ digitFree B 1 ×ˢ digitFree B 2 ×ˢ digitFree B 3) := by
  rintro ⟨x₁, x₂, x₃, x₄⟩ hx ⟨y₁, y₂, y₃, y₄⟩ hy hxy
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, digitFree, Finset.mem_filter,
    Finset.mem_Ico] at hx hy
  simp only [phi, Prod.mk.injEq] at hxy
  obtain ⟨e₁, e₂, e₃⟩ := hxy
  have E₁ := Int.ModEq.dvd e₁
  have E₂ := Int.ModEq.dvd e₂
  have E₃ := Int.ModEq.dvd e₃
  push_cast at E₁ E₂ E₃ hx hy
  set b : ℤ := (B : ℤ)
  have hp : ∀ k ≤ 4, b ^ k ∣ b ^ 4 := fun k hk => pow_dvd_pow b hk
  -- `B ∣ x₁ - y₁`, then lift each coordinate one place at a time.
  have s₁ : b ^ 1 ∣ x₁ - y₁ := by
    rw [pow_succ]; exact dvd_mul_of_digit hx.1.2 hy.1.2 (by simp)
  have s₂ : b ^ 1 ∣ x₂ - y₂ := by
    have := (dvd_neg.mpr ((hp 1 (by norm_num)).trans E₃)).sub
      (((hp 1 (by norm_num)).trans E₁).add s₁)
    convert this using 1; ring
  have s₂' : b ^ 2 ∣ x₂ - y₂ := by
    rw [pow_succ]; exact dvd_mul_of_digit hx.2.1.2 hy.2.1.2 s₂
  have s₃ : b ^ 2 ∣ x₃ - y₃ := by
    have := ((hp 2 (by norm_num)).trans E₂).sub s₂'
    convert this using 1; ring
  have s₃' : b ^ 3 ∣ x₃ - y₃ := by
    rw [pow_succ]; exact dvd_mul_of_digit hx.2.2.1.2 hy.2.2.1.2 s₃
  have s₄ : b ^ 3 ∣ x₄ - y₄ := by
    have := ((hp 3 (by norm_num)).trans E₁).sub s₃'
    convert this using 1; ring
  have s₄' : b ^ 4 ∣ x₄ - y₄ := by
    rw [pow_succ]; exact dvd_mul_of_digit hx.2.2.2.2 hy.2.2.2.2 s₄
  have t₃ : b ^ 4 ∣ x₃ - y₃ := by
    have := E₁.sub s₄'
    convert this using 1; ring
  have t₂ : b ^ 4 ∣ x₂ - y₂ := by
    have := E₂.sub t₃
    convert this using 1; ring
  have t₁ : b ^ 4 ∣ x₁ - y₁ := by
    have := (dvd_neg.mpr E₃).sub (E₁.add t₂)
    convert this using 1; ring
  have z : ∀ u v : ℤ, 0 ≤ u → u < b ^ 4 → 0 ≤ v → v < b ^ 4 → b ^ 4 ∣ u - v → u = v := by
    intro u v hu hu' hv hv' huv
    have := Int.eq_zero_of_abs_lt_dvd huv (by rw [abs_lt]; constructor <;> linarith)
    linarith
  simp only [Prod.mk.injEq]
  exact ⟨z _ _ hx.1.1.1 hx.1.1.2 hy.1.1.1 hy.1.1.2 t₁,
    z _ _ hx.2.1.1.1 hx.2.1.1.2 hy.2.1.1.1 hy.2.1.1.2 t₂,
    z _ _ hx.2.2.1.1.1 hx.2.2.1.1.2 hy.2.2.1.1.1 hy.2.2.1.1.2 t₃,
    z _ _ hx.2.2.2.1.1 hx.2.2.2.1.2 hy.2.2.2.1.1 hy.2.2.2.1.2 s₄'⟩

/-- Part (i) of the note, surjectivity by counting: the image of `phi` is all of
`[0, B ^ 4) ^ 3`, since both sets have `B ^ 12` elements. -/
theorem image_phi {B : ℕ} (hB : 0 < B) :
    (digitFree B 0 ×ˢ digitFree B 1 ×ˢ digitFree B 2 ×ˢ digitFree B 3).image (phi B) =
      Ico (0 : ℤ) (B ^ 4 : ℕ) ×ˢ Ico (0 : ℤ) (B ^ 4 : ℕ) ×ˢ Ico (0 : ℤ) (B ^ 4 : ℕ) := by
  have hN : (0 : ℤ) < (B ^ 4 : ℕ) := by exact_mod_cast pow_pos hB 4
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
    simp only [phi, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩,
      ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩,
      ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩⟩
  · rw [Finset.card_image_of_injOn (phi_injOn B)]
    simp only [Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast,
      card_digitFree hB (by norm_num : 0 ≤ 3), card_digitFree hB (by norm_num : 1 ≤ 3),
      card_digitFree hB (by norm_num : 2 ≤ 3), card_digitFree hB (by norm_num : 3 ≤ 3)]
    apply le_of_eq
    ring

/-- Part (iii) of the note: over `[0, N) ^ 3` with `2 * n ≤ N`, the corner product counts each
one of `S` once (`k = 0`) and each axis-parallel square twice (`k = κ` and `k = N - κ`). -/
theorem sum_cornerProd {n N : ℕ} (hN : 2 * n ≤ N) (hN0 : 0 < N) (S : Finset (ℤ × ℤ))
    (hS : S ⊆ box n) :
    ∑ u ∈ Ico (0 : ℤ) N ×ˢ Ico (0 : ℤ) N ×ˢ Ico (0 : ℤ) N, cornerProd N S u =
      S.card + 2 * (axisSquares n S).card := by
  simp only [cornerProd, cell, ite_zero_mul_ite_zero, mul_one, Finset.sum_boole, Nat.cast_id]
  rw [two_mul, ← Finset.card_disjSum, ← Finset.card_disjSum]
  symm
  apply Finset.card_nbij'
    (Sum.elim (fun p : ℤ × ℤ => (p.1, p.2, (0 : ℤ)))
      (Sum.elim id fun u : ℤ × ℤ × ℤ => (u.1 + u.2.2, u.2.1 + u.2.2, (N : ℤ) - u.2.2)))
    (fun u : ℤ × ℤ × ℤ =>
      if u.2.2 = 0 then Sum.inl (u.1, u.2.1)
      else if u.2.2 < n then Sum.inr (Sum.inl u)
      else Sum.inr (Sum.inr (u.1 + u.2.2 - N, u.2.1 + u.2.2 - N, (N : ℤ) - u.2.2)))
  · rintro (⟨a, b⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩) h
    · -- A one `(a, b)` of `S` gives `(a, b, 0)`.
      simp only [Finset.mem_coe, Finset.inl_mem_disjSum] at h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Sum.elim_inl, Finset.mem_product,
        Finset.mem_Ico]
      obtain ⟨ha0, ha1, hb0, hb1⟩ := bounds_of_mem hS h
      have ea : a % (N : ℤ) = a := Int.emod_eq_of_lt ha0 (by omega)
      have eb : b % (N : ℤ) = b := Int.emod_eq_of_lt hb0 (by omega)
      simp only [add_zero, ea, eb]
      exact ⟨⟨⟨ha0, by omega⟩, ⟨hb0, by omega⟩, le_refl _, by omega⟩, ⟨⟨h, h⟩, h⟩, h⟩
    · -- A square `(i, j, κ)` gives `(i, j, κ)`.
      simp only [Finset.mem_coe, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, axisSquares,
        Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h
      obtain ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩, ⟨hk0, hk1⟩⟩, c₁, c₂, c₃, c₄⟩ := h
      have := bounds_of_mem hS c₃
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Sum.elim_inr, Sum.elim_inl, id,
        Finset.mem_product, Finset.mem_Ico]
      have e₁ : i % (N : ℤ) = i := Int.emod_eq_of_lt hi0 (by omega)
      have e₂ : j % (N : ℤ) = j := Int.emod_eq_of_lt hj0 (by omega)
      have e₃ : (i + k) % (N : ℤ) = i + k := Int.emod_eq_of_lt (by omega) (by omega)
      have e₄ : (j + k) % (N : ℤ) = j + k := Int.emod_eq_of_lt (by omega) (by omega)
      rw [e₁, e₂, e₃, e₄]
      exact ⟨⟨⟨hi0, by omega⟩, ⟨hj0, by omega⟩, by omega, by omega⟩, ⟨⟨c₁, c₂⟩, c₃⟩, c₄⟩
    · -- A square `(i, j, κ)` gives `(i + κ, j + κ, N - κ)`.
      simp only [Finset.mem_coe, Finset.inr_mem_disjSum, axisSquares,
        Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h
      obtain ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩, ⟨hk0, hk1⟩⟩, c₁, c₂, c₃, c₄⟩ := h
      have := bounds_of_mem hS c₃
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Sum.elim_inr, Finset.mem_product,
        Finset.mem_Ico]
      have e₃ : (i + k) % (N : ℤ) = i + k := Int.emod_eq_of_lt (by omega) (by omega)
      have e₄ : (j + k) % (N : ℤ) = j + k := Int.emod_eq_of_lt (by omega) (by omega)
      have e₅ : (i + k + ((N : ℤ) - k)) % (N : ℤ) = i :=
        emod_eq_of_eq_add_mul 1 (by ring) hi0 (by omega)
      have e₆ : (j + k + ((N : ℤ) - k)) % (N : ℤ) = j :=
        emod_eq_of_eq_add_mul 1 (by ring) hj0 (by omega)
      rw [e₃, e₄, e₅, e₆]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩, ⟨⟨c₃, c₄⟩, c₁⟩, c₂⟩
  · rintro ⟨i, j, k⟩ hu
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_Ico] at hu
    obtain ⟨⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩, hk0, hk1⟩, ⟨⟨c₁, c₂⟩, c₃⟩, c₄⟩ := hu
    have e₁ : i % (N : ℤ) = i := Int.emod_eq_of_lt hi0 hi1
    have e₂ : j % (N : ℤ) = j := Int.emod_eq_of_lt hj0 hj1
    rw [e₁, e₂] at c₁
    rw [e₁] at c₂
    rw [e₂] at c₄
    have f₁ := emod_cases (a := i + k) (N := N) (by omega) (by omega)
    have f₂ := emod_cases (a := j + k) (N := N) (by omega) (by omega)
    have b₁ := bounds_of_mem hS c₁
    have b₂ := bounds_of_mem hS c₂
    have b₃ := bounds_of_mem hS c₃
    have b₄ := bounds_of_mem hS c₄
    generalize (i + k) % (N : ℤ) = i' at *
    generalize (j + k) % (N : ℤ) = j' at *
    dsimp only
    split_ifs with hk hkn
    · simp only [Finset.mem_coe, Finset.inl_mem_disjSum]
      exact c₁
    · simp only [Finset.mem_coe, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, axisSquares,
        Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩, c₁,
        mem_of_eq c₂ rfl (by omega), mem_of_eq c₃ (by omega) (by omega),
        mem_of_eq c₄ (by omega) rfl⟩
    · simp only [Finset.mem_coe, Finset.inr_mem_disjSum, axisSquares,
        Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩,
        mem_of_eq c₃ (by omega) (by omega), mem_of_eq c₄ (by omega) (by omega),
        mem_of_eq c₁ (by omega) (by omega), mem_of_eq c₂ (by omega) (by omega)⟩
  · rintro (⟨a, b⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩) h
    · simp
    · simp only [Finset.mem_coe, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, axisSquares,
        Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h
      have h₁ : k ≠ 0 := by omega
      have h₂ : k < n := by omega
      simp [h₁, h₂]
    · simp only [Finset.mem_coe, Finset.inr_mem_disjSum, axisSquares,
        Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h
      have h₁ : (N : ℤ) - k ≠ 0 := by omega
      have h₂ : ¬ (N : ℤ) - k < n := by omega
      simp [h₁, h₂]
  · rintro ⟨i, j, k⟩ -
    dsimp only
    split_ifs with hk hkn
    · simp [hk]
    · simp only [Sum.elim_inr, Sum.elim_inl, id]
    · simp only [Sum.elim_inr, Prod.mk.injEq]
      omega

/-- **Theorem 1.** The hyperclique sum equals the number of ones plus twice the
number of axis-parallel squares. -/
theorem axisSum_eq (n B : ℕ) (hB : 2 * n ≤ B ^ 4) (S : Finset (ℤ × ℤ)) (hS : S ⊆ box n) :
    axisSum B S = S.card + 2 * (axisSquares n S).card := by
  rcases Nat.eq_zero_or_pos B with rfl | hB0
  · -- `B = 0` forces `n = 0`; then `S` is empty and every sum is empty.
    have hn : n = 0 := by simpa using hB
    subst hn
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa [box] using hS)
    subst hS0
    simp [axisSum, axisSquares, digitFree]
  · rw [axisSum_eq_sum_phi,
      ← Finset.sum_image (f := cornerProd (B ^ 4) S) (phi_injOn B), image_phi hB0]
    exact sum_cornerProd hB (pow_pos hB0 4) S hS

/-! ## Squares of every orientation (Theorem 2 of the note) -/

/-- Squares of every orientation, each named once by a corner `p = (p₁, p₂)` and an
edge vector `v = (v₁, v₂)` with `v₁ ≥ 0` and `v₂ > 0`. The corners are
`p`, `p + v`, `p + v + v⊥`, `p + v⊥` with `v⊥ = (v₂, -v₁)`. -/
def allSquares (n : ℕ) (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n ×ˢ Ico (1 : ℤ) n).filter fun w =>
    (w.1, w.2.1) ∈ S ∧ (w.1 + w.2.2.1, w.2.1 + w.2.2.2) ∈ S ∧
    (w.1 + w.2.2.1 + w.2.2.2, w.2.1 + w.2.2.2 - w.2.2.1) ∈ S ∧
    (w.1 + w.2.2.2, w.2.1 - w.2.2.1) ∈ S

/-- The hyperclique sum of Theorem 2. The factors are the corners
`p = (a + d - b, a)`, `q = (a + c - b, b)`, `r = (c, b + d - c)`, `s = (d, a + d - c)`,
and they ignore `c`, `d`, `a`, `b` respectively. -/
def allSum (n : ℕ) (S : Finset (ℤ × ℤ)) : ℕ :=
  ∑ a ∈ Ico (0 : ℤ) n, ∑ b ∈ Ico (0 : ℤ) n, ∑ c ∈ Ico (0 : ℤ) n, ∑ d ∈ Ico (0 : ℤ) n,
    (if (a + d - b, a) ∈ S ∧ a < b then 1 else 0) * (if (a + c - b, b) ∈ S then 1 else 0) *
    (if (c, b + d - c) ∈ S ∧ d ≤ c then 1 else 0) * (if (d, a + d - c) ∈ S then 1 else 0)

/-- The four nested sums of `allSum` count the quadruples `(a, b, c, d)` that satisfy all six
conditions of the four factors. -/
theorem allSum_eq_card (n : ℕ) (S : Finset (ℤ × ℤ)) :
    allSum n S = ((Ico (0:ℤ) n ×ˢ Ico (0:ℤ) n ×ˢ Ico (0:ℤ) n ×ˢ Ico (0:ℤ) n).filter
      fun x : ℤ × ℤ × ℤ × ℤ => ((x.1 + x.2.2.2 - x.2.1, x.1) ∈ S ∧ x.1 < x.2.1) ∧
        (x.1 + x.2.2.1 - x.2.1, x.2.1) ∈ S ∧
        ((x.2.2.1, x.2.1 + x.2.2.2 - x.2.2.1) ∈ S ∧ x.2.2.2 ≤ x.2.2.1) ∧
        (x.2.2.2, x.1 + x.2.2.2 - x.2.2.1) ∈ S).card := by
  rw [Finset.card_filter]
  simp only [Finset.sum_product]
  unfold allSum
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [ite_zero_mul_ite_zero, mul_one, and_assoc]

/-- **Theorem 2.** The hyperclique sum equals the number of squares of every orientation. -/
theorem allSum_eq (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : S ⊆ box n) :
    allSum n S = (allSquares n S).card := by
  rw [allSum_eq_card]
  -- `(a, b, c, d) ↦ (p, v)` with `p = (a + d - b, a)` and `v = (c - d, b - a)`; the inverse
  -- reads `a, b, c, d` off the columns of `p` and `q` and the rows of `r` and `s`.
  apply Finset.card_nbij' (fun x => (x.1 + x.2.2.2 - x.2.1, x.1, x.2.2.1 - x.2.2.2, x.2.1 - x.1))
    (fun w => (w.2.1, w.2.1 + w.2.2.2, w.1 + w.2.2.1 + w.2.2.2, w.1 + w.2.2.2))
  · rintro ⟨a, b, c, d⟩ hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_Ico] at hx
    obtain ⟨-, ⟨hp, hab⟩, hq, ⟨hr, hdc⟩, hs⟩ := hx
    have := bounds_of_mem hS hp
    have := bounds_of_mem hS hq
    have := bounds_of_mem hS hr
    have := bounds_of_mem hS hs
    simp only [allSquares, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
      Finset.mem_Ico]
    refine ⟨by omega, hp, mem_of_eq hq (by ring) (by ring), mem_of_eq hr (by ring) (by ring),
      mem_of_eq hs (by ring) (by ring)⟩
  · rintro ⟨p₁, p₂, v₁, v₂⟩ hw
    simp only [allSquares, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
      Finset.mem_Ico] at hw
    obtain ⟨hw, hp, hq, hr, hs⟩ := hw
    have := bounds_of_mem hS hp
    have := bounds_of_mem hS hq
    have := bounds_of_mem hS hr
    have := bounds_of_mem hS hs
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_Ico]
    refine ⟨by omega, ⟨mem_of_eq hp (by ring) rfl, by omega⟩, mem_of_eq hq (by ring) rfl,
      ⟨mem_of_eq hr rfl (by ring), by omega⟩, mem_of_eq hs rfl (by ring)⟩
  · rintro ⟨a, b, c, d⟩ -
    ext <;> dsimp only <;> ring
  · rintro ⟨p₁, p₂, v₁, v₂⟩ -
    ext <;> dsimp only <;> ring

/-- The corner set of the square named by `(p, v)`. -/
def cornerSet (w : ℤ × ℤ × ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(w.1, w.2.1), (w.1 + w.2.2.1, w.2.1 + w.2.2.2),
   (w.1 + w.2.2.1 + w.2.2.2, w.2.1 + w.2.2.2 - w.2.2.1), (w.1 + w.2.2.2, w.2.1 - w.2.2.1)}

/-- Each geometric square is named once: two names with `v₁ ≥ 0`, `v₂ > 0` and the
same four corners are equal. -/
theorem cornerSet_injective (w w' : ℤ × ℤ × ℤ × ℤ)
    (hw : 0 ≤ w.2.2.1 ∧ 0 < w.2.2.2) (hw' : 0 ≤ w'.2.2.1 ∧ 0 < w'.2.2.2)
    (h : cornerSet w = cornerSet w') : w = w' := by
  obtain ⟨p₁, p₂, v₁, v₂⟩ := w
  obtain ⟨p₁', p₂', v₁', v₂'⟩ := w'
  dsimp only at hw hw'
  have mem : ∀ x, x ∈ cornerSet (p₁, p₂, v₁, v₂) → x ∈ cornerSet (p₁', p₂', v₁', v₂') :=
    fun x hx => h ▸ hx
  -- Three corners of `w` among the four corners of `w'` leave 64 linear cases; in each, the
  -- sign conditions either force `w = w'` or give a contradiction.
  have h1 := mem _ (by simp [cornerSet] : (p₁, p₂) ∈ cornerSet (p₁, p₂, v₁, v₂))
  have h2 := mem _ (by simp [cornerSet] :
    (p₁ + v₁, p₂ + v₂) ∈ cornerSet (p₁, p₂, v₁, v₂))
  have h3 := mem _ (by simp [cornerSet] :
    (p₁ + v₁ + v₂, p₂ + v₂ - v₁) ∈ cornerSet (p₁, p₂, v₁, v₂))
  simp only [cornerSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2 h3
  simp only [Prod.mk.injEq]
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases h3 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  omega

end SquareDetection
