module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RepresentationTheory.Character

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# MathOverflow 414333: Kernels of Real-Valued Irreducible Characters of a 2-Group

For a finite group `P`, let `realKernel P` be the intersection of the kernels of all real-valued
irreducible complex representations of `P` (simple objects `V : FDRep ℂ P` with
`(V.character h).im = 0` for all `h : P`). MathOverflow question 414333 asks whether `realKernel P`
must be abelian whenever `P` is a finite `2`-group whose center `Subgroup.center P` is elementary
abelian (`∀ z ∈ Subgroup.center P, z ^ 2 = 1`), noting that GAP confirms this for `|P| ≤ 256`.

We answer this question in the negative and prove that `realKernel P` need not even have bounded
derived length or bounded nilpotency class:

1. `Mathoverflow414333.exists_counterexample_card_two_pow_25`: there is an explicit finite
   `2`-group `P` of order `2 ^ 25` (with center of order `4` and exponent `2`, built as a twisted
   Heisenberg group over the degree-`2` Galois rings `GR(2 ^ 3, 2)` and `GR(2 ^ 4, 2)` extended by
   `ZMod 4 × ZMod 8`) admitting `x, y ∈ realKernel P` with `x * y ≠ y * x`.
2. `Mathoverflow414333.exists_realKernel_derivedSeries_ne_bot`: for every `d : ℕ`, there is a
   finite `2`-group `P` with elementary abelian center such that the `d`-th derived subgroup
   `derivedSeries (realKernelSubgroup P) d` is nontrivial, constructed as a semidirect product
   `U_n(GR(2 ^ s, 2)) ⋊ (ZMod (2 ^ (s - 1))) ^ (n - 1)` with `n = 2 ^ max d 1 + 1` and
   `s = 2 ^ (2 * max d 1) + 1`.
3. `Mathoverflow414333.exists_realKernel_lowerCentralSeries_ne_bot`: consequently, for every
   `c : ℕ`, there is a finite `2`-group `P` with elementary abelian center whose real-character
   kernel has nontrivial `c`-th lower central series term (arbitrarily large nilpotency class).
4. `Mathoverflow414333.mathoverflow_414333`: unconditional refutation of the
   conjectured commutativity of `realKernel P`.
-/

namespace Mathoverflow414333

section Helpers

open scoped BigOperators
open CategoryTheory

/-! ### Section 1: The degree-2 Galois ring `GR(2 ^ s, 2) = (ZMod (2 ^ s))[w] / (w ^ 2 + w + 1)` -/

/-- The unramified degree-`2` Galois ring `(ZMod (2 ^ s))[w] / (w ^ 2 + w + 1)`, represented on the
free `ZMod (2 ^ s)`-basis `{1, w}` as pairs `⟨fst, snd⟩` corresponding to `fst + snd * w`. -/
structure GR (s : ℕ) : Type where
  fst : ZMod (2 ^ s)
  snd : ZMod (2 ^ s)

namespace GR

lemma ext {s : ℕ} {x y : GR s} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
  cases x; cases y; congr

instance instDecidableEq (s : ℕ) : DecidableEq (GR s) := fun x y =>
  decidable_of_iff (x.1 = y.1 ∧ x.2 = y.2) ⟨fun h => ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

def equivProd (s : ℕ) : GR s ≃ ZMod (2 ^ s) × ZMod (2 ^ s) where
  toFun x := (x.1, x.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance instFintype (s : ℕ) : Fintype (GR s) := Fintype.ofEquiv _ (equivProd s).symm

/-- Multiplication in `(ZMod (2 ^ s))[w] / (w ^ 2 + w + 1)`: since `w ^ 2 = -1 - w`,
`(a + b w)(c + d w) = (a c - b d) + (a d + b c - b d) w`. -/
def add {s : ℕ} (x y : GR s) : GR s := ⟨x.1 + y.1, x.2 + y.2⟩

def neg {s : ℕ} (x : GR s) : GR s := ⟨-x.1, -x.2⟩

def sub {s : ℕ} (x y : GR s) : GR s := ⟨x.1 - y.1, x.2 - y.2⟩

def zero (s : ℕ) : GR s := ⟨0, 0⟩

def one (s : ℕ) : GR s := ⟨1, 0⟩

def mul {s : ℕ} (x y : GR s) : GR s :=
  ⟨x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2⟩

def npowRec {s : ℕ} : ℕ → GR s → GR s
  | 0, _ => one s
  | k + 1, x => mul (npowRec k x) x

def nsmulImpl {s : ℕ} (n : ℕ) (x : GR s) : GR s := ⟨n • x.1, n • x.2⟩

def zsmulImpl {s : ℕ} (n : ℤ) (x : GR s) : GR s := ⟨n • x.1, n • x.2⟩

def natCast {s : ℕ} (n : ℕ) : GR s := ⟨(n : ZMod (2 ^ s)), 0⟩

def intCast {s : ℕ} (n : ℤ) : GR s := ⟨(n : ZMod (2 ^ s)), 0⟩

instance instCommRing (s : ℕ) : CommRing (GR s) where
  add := add
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := zero s
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  nsmul := nsmulImpl
  nsmul_zero a := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _) (succ_nsmul _ _)
  neg := neg
  sub := sub
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul := zsmulImpl
  zsmul_zero' a := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.1) (SubNegMonoid.zsmul_succ' n a.2)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.1) (SubNegMonoid.zsmul_neg' n a.2)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  mul := GR.mul
  left_distrib a b c := ext
    (show a.1 * (b.1 + c.1) - a.2 * (b.2 + c.2) =
      (a.1 * b.1 - a.2 * b.2) + (a.1 * c.1 - a.2 * c.2) by ring)
    (show a.1 * (b.2 + c.2) + a.2 * (b.1 + c.1) - a.2 * (b.2 + c.2) =
      (a.1 * b.2 + a.2 * b.1 - a.2 * b.2) + (a.1 * c.2 + a.2 * c.1 - a.2 * c.2) by ring)
  right_distrib a b c := ext
    (show (a.1 + b.1) * c.1 - (a.2 + b.2) * c.2 =
      (a.1 * c.1 - a.2 * c.2) + (b.1 * c.1 - b.2 * c.2) by ring)
    (show (a.1 + b.1) * c.2 + (a.2 + b.2) * c.1 - (a.2 + b.2) * c.2 =
      (a.1 * c.2 + a.2 * c.1 - a.2 * c.2) + (b.1 * c.2 + b.2 * c.1 - b.2 * c.2) by ring)
  zero_mul a := ext (show 0 * a.1 - 0 * a.2 = 0 by ring)
    (show 0 * a.2 + 0 * a.1 - 0 * a.2 = 0 by ring)
  mul_zero a := ext (show a.1 * 0 - a.2 * 0 = 0 by ring)
    (show a.1 * 0 + a.2 * 0 - a.2 * 0 = 0 by ring)
  mul_assoc a b c := ext
    (show (a.1 * b.1 - a.2 * b.2) * c.1 - (a.1 * b.2 + a.2 * b.1 - a.2 * b.2) * c.2 =
      a.1 * (b.1 * c.1 - b.2 * c.2) - a.2 * (b.1 * c.2 + b.2 * c.1 - b.2 * c.2) by ring)
    (show (a.1 * b.1 - a.2 * b.2) * c.2 + (a.1 * b.2 + a.2 * b.1 - a.2 * b.2) * c.1 -
        (a.1 * b.2 + a.2 * b.1 - a.2 * b.2) * c.2 =
      a.1 * (b.1 * c.2 + b.2 * c.1 - b.2 * c.2) + a.2 * (b.1 * c.1 - b.2 * c.2) -
        a.2 * (b.1 * c.2 + b.2 * c.1 - b.2 * c.2) by ring)
  one := GR.one s
  one_mul a := ext (show 1 * a.1 - 0 * a.2 = a.1 by ring)
    (show 1 * a.2 + 0 * a.1 - 0 * a.2 = a.2 by ring)
  mul_one a := ext (show a.1 * 1 - a.2 * 0 = a.1 by ring)
    (show a.1 * 0 + a.2 * 1 - a.2 * 0 = a.2 by ring)
  natCast := GR.natCast
  natCast_zero := ext (by change ((0 : ℕ) : ZMod (2 ^ s)) = 0; simp) rfl
  natCast_succ n := ext (by change ((n + 1 : ℕ) : ZMod (2 ^ s)) = (n : ZMod (2 ^ s)) + 1; simp)
    (add_zero 0).symm
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  intCast := GR.intCast
  intCast_ofNat n := ext (Int.cast_natCast n) rfl
  intCast_negSucc n := ext (Int.cast_negSucc n) neg_zero.symm
  mul_comm a b := ext (show a.1 * b.1 - a.2 * b.2 = b.1 * a.1 - b.2 * a.2 by ring)
    (show a.1 * b.2 + a.2 * b.1 - a.2 * b.2 = b.1 * a.2 + b.2 * a.1 - b.2 * a.2 by ring)

lemma fst_zero (s : ℕ) : ((0 : GR s)).1 = 0 := rfl
lemma snd_zero (s : ℕ) : ((0 : GR s)).2 = 0 := rfl
lemma fst_one (s : ℕ) : ((1 : GR s)).1 = 1 := rfl
lemma snd_one (s : ℕ) : ((1 : GR s)).2 = 0 := rfl
lemma fst_add {s : ℕ} (x y : GR s) : (x + y).1 = x.1 + y.1 := rfl
lemma snd_add {s : ℕ} (x y : GR s) : (x + y).2 = x.2 + y.2 := rfl
lemma fst_neg {s : ℕ} (x : GR s) : (-x).1 = -x.1 := rfl
lemma snd_neg {s : ℕ} (x : GR s) : (-x).2 = -x.2 := rfl
lemma fst_sub {s : ℕ} (x y : GR s) : (x - y).1 = x.1 - y.1 := rfl
lemma snd_sub {s : ℕ} (x y : GR s) : (x - y).2 = x.2 - y.2 := rfl
lemma fst_natCast (s n : ℕ) : ((n : GR s)).1 = (n : ZMod (2 ^ s)) := rfl
lemma snd_natCast (s n : ℕ) : ((n : GR s)).2 = 0 := rfl
lemma fst_mul {s : ℕ} (x y : GR s) : (x * y).1 = x.1 * y.1 - x.2 * y.2 := rfl
lemma snd_mul {s : ℕ} (x y : GR s) : (x * y).2 = x.1 * y.2 + x.2 * y.1 - x.2 * y.2 := rfl

lemma card_gr (s : ℕ) : Fintype.card (GR s) = 2 ^ (2 * s) := by
  have _ : NeZero (2 ^ s) := ⟨by positivity⟩
  rw [Fintype.card_congr (equivProd s), Fintype.card_prod, ZMod.card, ← pow_add, two_mul]

/-- The adjoined root `w = ⟨0, 1⟩` satisfying `w ^ 2 + w + 1 = 0`. -/
def omega (s : ℕ) : GR s := ⟨0, 1⟩

/-- The fundamental unit `u = 1 + 2 * w = ⟨1, 2⟩` of multiplicative order `2 ^ (s - 1)` (for
`s ≥ 1`). -/
def u (s : ℕ) : GR s := 1 + 2 * omega s

lemma omega_sq (s : ℕ) : (omega s) ^ 2 = -1 - omega s := by
  rw [sq]
  apply ext
  · change (0 : ZMod (2 ^ s)) * 0 - 1 * 1 = -1 - 0
    ring
  · change (0 : ZMod (2 ^ s)) * 1 + 1 * 0 - 1 * 1 = -0 - 1
    ring

lemma isUnit_omega (s : ℕ) : IsUnit (omega s) := by
  refine IsUnit.of_mul_eq_one (-1 - omega s) ?_
  calc omega s * (-1 - omega s) = -(omega s + (omega s) ^ 2) := by ring
    _ = -(omega s + (-1 - omega s)) := by rw [omega_sq]
    _ = 1 := by ring

lemma isUnit_one_add_omega (s : ℕ) : IsUnit (1 + omega s) := by
  refine IsUnit.of_mul_eq_one (-omega s) ?_
  calc (1 + omega s) * (-omega s) = -(omega s + (omega s) ^ 2) := by ring
    _ = -(omega s + (-1 - omega s)) := by rw [omega_sq]
    _ = 1 := by ring

lemma isUnit_omega_add_sq (s : ℕ) : IsUnit (omega s + (omega s) ^ 2) := by
  rw [omega_sq]
  refine IsUnit.of_mul_eq_one (-1) ?_
  ring

lemma two_pow_s_eq_zero (s : ℕ) : ((2 : GR s) ^ s) = 0 := by
  have hcast : ((2 : GR s) ^ s) = ((2 ^ s : ℕ) : GR s) := by push_cast; rfl
  rw [hcast]
  apply ext
  · rw [fst_natCast, ZMod.natCast_self, fst_zero]
  · rw [snd_natCast, snd_zero]

lemma isUnit_one_add_two_mul {s : ℕ} (y : GR s) : IsUnit (1 + 2 * y) := by
  refine IsUnit.of_mul_eq_one (∑ j ∈ Finset.range s, (-(2 * y)) ^ j) ?_
  have hgeom : (∑ j ∈ Finset.range s, (-(2 * y)) ^ j) * (-(2 * y) - 1) = (-(2 * y)) ^ s - 1 :=
    geom_sum_mul (-(2 * y)) s
  have hnil : (-(2 * y)) ^ s = 0 := by
    rw [show -(2 * y) = (2 : GR s) * (-y) by ring, mul_pow, two_pow_s_eq_zero, zero_mul]
  rw [hnil, zero_sub] at hgeom
  calc (1 + 2 * y) * ∑ j ∈ Finset.range s, (-(2 * y)) ^ j
      = -((∑ j ∈ Finset.range s, (-(2 * y)) ^ j) * (-(2 * y) - 1)) := by ring
    _ = -(-1) := by rw [hgeom]
    _ = 1 := by ring

lemma isUnit_add_two_mul {s : ℕ} {q : GR s} (hq : IsUnit q) (y : GR s) :
    IsUnit (q + 2 * y) := by
  rcases hq with ⟨qu, rfl⟩
  have heq : (qu : GR s) + 2 * y = (qu : GR s) * (1 + 2 * ((↑qu⁻¹ : GR s) * y)) := by
    calc (qu : GR s) + 2 * y = (qu : GR s) + 2 * (((qu : GR s) * ↑qu⁻¹) * y) := by
          rw [Units.mul_inv, one_mul]
      _ = (qu : GR s) * (1 + 2 * ((↑qu⁻¹ : GR s) * y)) := by ring
  rw [heq]
  exact qu.isUnit.mul (isUnit_one_add_two_mul _)

/-- Exact `2`-adic expansion of `2`-power iterates of `u s = 1 + 2 * w`. -/
lemma u_pow_two_pow (s t : ℕ) :
    ∃ q : GR s, IsUnit q ∧ (u s) ^ (2 ^ t) = 1 + (2 : GR s) ^ (t + 1) * q := by
  induction t with
  | zero =>
    exact ⟨omega s, isUnit_omega s, by simp [u]⟩
  | succ t ih =>
    cases t with
    | zero =>
      refine ⟨omega s + (omega s) ^ 2, isUnit_omega_add_sq s, ?_⟩
      simp only [u]
      ring
    | succ t =>
      rcases ih with ⟨q, hq, heq⟩
      refine ⟨q + (2 : GR s) ^ (t + 1) * q ^ 2, ?_, ?_⟩
      · rw [show (2 : GR s) ^ (t + 1) * q ^ 2 = 2 * ((2 : GR s) ^ t * q ^ 2) by ring]
        exact isUnit_add_two_mul hq _
      · rw [pow_succ, pow_mul, heq]
        ring

lemma u_pow_card {s : ℕ} (hs : 1 ≤ s) : (u s) ^ (2 ^ (s - 1)) = 1 := by
  rcases u_pow_two_pow s (s - 1) with ⟨q, _, hq⟩
  rw [hq, show s - 1 + 1 = s by omega, two_pow_s_eq_zero, zero_mul, add_zero]

lemma isUnit_u (s : ℕ) : IsUnit (u s) :=
  isUnit_one_add_two_mul (omega s)

lemma two_pow_ne_zero {s k : ℕ} (hk : k < s) : ((2 : GR s) ^ k) ≠ 0 := by
  intro h
  have hcast : ((2 : GR s) ^ k) = ((2 ^ k : ℕ) : GR s) := by push_cast; rfl
  have h1 : ((2 ^ k : ℕ) : ZMod (2 ^ s)) = 0 := by
    have := congr_arg GR.fst (hcast.symm.trans h)
    rwa [fst_natCast, fst_zero] at this
  have hdvd : 2 ^ s ∣ 2 ^ k := (ZMod.natCast_eq_zero_iff (2 ^ k) (2 ^ s)).mp h1
  have hle : 2 ^ s ≤ 2 ^ k := Nat.le_of_dvd (by positivity) hdvd
  exact absurd (Nat.pow_lt_pow_right (by omega : 1 < 2) hk) (not_lt.mpr hle)

lemma odd_pow_expand {s a m : ℕ} (ha : 1 ≤ a) {q : GR s} (hq : IsUnit q) :
    ∃ q' : GR s, IsUnit q' ∧
      (1 + (2 : GR s) ^ a * q) ^ (2 * m + 1) = 1 + (2 : GR s) ^ a * q' := by
  induction m with
  | zero =>
    exact ⟨q, hq, by simp⟩
  | succ m ih =>
    rcases ih with ⟨q', hq', heq⟩
    have hstep : (1 + (2 : GR s) ^ a * q) ^ (2 * (m + 1) + 1) =
        (1 + (2 : GR s) ^ a * q') * (1 + (2 : GR s) ^ a * q) ^ 2 := by
      rw [← heq, ← pow_add]
      exact congr_arg ((1 + (2 : GR s) ^ a * q) ^ ·) (by omega)
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨b, rfl⟩
    refine ⟨q' + 2 * (q + (2 : GR s) ^ b * (q ^ 2 + 2 * q' * q +
        (2 : GR s) ^ (b + 1) * q' * q ^ 2)), isUnit_add_two_mul hq' _, ?_⟩
    rw [hstep]
    simp only [Nat.succ_eq_add_one, pow_succ]
    ring

lemma nat_eq_two_pow_mul_odd : ∀ k : ℕ, k ≠ 0 → ∃ t m : ℕ, k = 2 ^ t * (2 * m + 1)
  | 0, h => absurd rfl h
  | k + 1, _ => by
    by_cases he : 2 ∣ k + 1
    · rcases he with ⟨j, hj⟩
      rcases nat_eq_two_pow_mul_odd j (by omega) with ⟨t, m, hjm⟩
      exact ⟨t + 1, m, by rw [hj, hjm, pow_succ']; ring⟩
    · exact ⟨0, k / 2, by simp; omega⟩

/-- The multiplicative order of `u s` in `GR s` is exactly `2 ^ (s - 1)` for `s ≥ 1`. -/
lemma dvd_of_u_pow_eq_one {s k : ℕ} (hs : 1 ≤ s) (hk : (u s) ^ k = 1) :
    2 ^ (s - 1) ∣ k := by
  by_cases hk0 : k = 0
  · subst hk0; exact dvd_zero _
  · obtain ⟨t, l, rfl⟩ := nat_eq_two_pow_mul_odd k hk0
    by_cases hts : s - 1 ≤ t
    · exact dvd_trans (Nat.pow_dvd_pow 2 hts) (dvd_mul_right _ _)
    · exfalso
      rcases u_pow_two_pow s t with ⟨q, hq, hqt⟩
      rw [pow_mul, hqt] at hk
      rcases odd_pow_expand (by omega : 1 ≤ t + 1) hq (m := l) with ⟨q', hq', hql⟩
      rw [hql] at hk
      have hzero : (2 : GR s) ^ (t + 1) * q' = 0 := by
        calc (2 : GR s) ^ (t + 1) * q' = 1 + (2 : GR s) ^ (t + 1) * q' - 1 := by ring
          _ = 1 - 1 := by rw [hk]
          _ = 0 := sub_self 1
      rcases hq' with ⟨qu, rfl⟩
      have h2 : (2 : GR s) ^ (t + 1) = 0 := by
        calc (2 : GR s) ^ (t + 1) = (2 : GR s) ^ (t + 1) * (qu : GR s) * ↑qu⁻¹ := by
              rw [mul_assoc, Units.mul_inv, mul_one]
          _ = 0 := by rw [hzero, zero_mul]
      exact two_pow_ne_zero (by omega : t + 1 < s) h2

lemma u_even_pow_sub_one (s l : ℕ) : ∃ y : GR s, (u s) ^ (2 * l) = 1 + 4 * y := by
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    rcases ih with ⟨y, hy⟩
    refine ⟨y + (omega s + (omega s) ^ 2) + 4 * y * (omega s + (omega s) ^ 2), ?_⟩
    rw [Nat.mul_succ, pow_add, hy]
    simp only [u]
    ring

/-- Crucial anti-fixed-point property: for every `k : ℕ`, `(u s) ^ k + 1` is `2` times a unit of
`GR s`. -/
lemma u_pow_add_one_eq_two_mul_unit (s k : ℕ) :
    ∃ q : GR s, IsUnit q ∧ (u s) ^ k + 1 = 2 * q := by
  rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
  · rcases u_even_pow_sub_one s l with ⟨y, hy⟩
    refine ⟨1 + 2 * y, isUnit_one_add_two_mul y, ?_⟩
    rw [hy]; ring
  · rcases u_even_pow_sub_one s l with ⟨y, hy⟩
    refine ⟨(1 + omega s) + 2 * (y + 2 * omega s * y),
      isUnit_add_two_mul (isUnit_one_add_omega s) _, ?_⟩
    rw [pow_add, pow_one, hy, u]
    ring

lemma u_sub_one_eq_two_mul_unit (s : ℕ) :
    ∃ q : GR s, IsUnit q ∧ u s - 1 = 2 * q :=
  ⟨omega s, isUnit_omega s, by simp [u]⟩

lemma two_mul_eq_zero_of_unit_mul {s : ℕ} {q c : GR s} (hq : IsUnit q) (h : (2 * q) * c = 0) :
    2 * c = 0 := by
  rcases hq with ⟨qu, rfl⟩
  calc (2 : GR s) * c = (2 * c) * ((qu : GR s) * ↑qu⁻¹) := by rw [Units.mul_inv, mul_one]
    _ = ((2 * (qu : GR s)) * c) * ↑qu⁻¹ := by ring
    _ = 0 := by rw [h, zero_mul]

/-- The well-defined ZMod-indexed power `uPow s k = (u s) ^ k.val` for `k : ZMod (2 ^ (s - 1))`. -/
def uPow (s : ℕ) (k : ZMod (2 ^ (s - 1))) : GR s := (u s) ^ k.val

lemma uPow_zero (s : ℕ) : uPow s 0 = 1 := by
  have _ : NeZero (2 ^ (s - 1)) := ⟨by positivity⟩
  simp [uPow]

lemma uPow_natCast {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    uPow s (n : ZMod (2 ^ (s - 1))) = (u s) ^ n := by
  have _ : NeZero (2 ^ (s - 1)) := ⟨by positivity⟩
  unfold uPow
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n (2 ^ (s - 1))]
  rw [pow_add, pow_mul, u_pow_card hs, one_pow, one_mul]

lemma uPow_add {s : ℕ} (hs : 1 ≤ s) (k l : ZMod (2 ^ (s - 1))) :
    uPow s (k + l) = uPow s k * uPow s l := by
  have _ : NeZero (2 ^ (s - 1)) := ⟨by positivity⟩
  calc uPow s (k + l) = uPow s ((k.val + l.val : ℕ) : ZMod (2 ^ (s - 1))) := by simp
    _ = (u s) ^ (k.val + l.val) := uPow_natCast hs _
    _ = uPow s k * uPow s l := by rw [pow_add]; rfl

lemma uPow_sub_mul_uPow_sub {s : ℕ} (hs : 1 ≤ s) (a b c : ZMod (2 ^ (s - 1))) :
    uPow s (a - b) * uPow s (b - c) = uPow s (a - c) := by
  rw [← uPow_add hs, sub_add_sub_cancel]

lemma eq_zero_of_uPow_eq_one {s : ℕ} (hs : 1 ≤ s) {k : ZMod (2 ^ (s - 1))}
    (hk : uPow s k = 1) : k = 0 := by
  have _ : NeZero (2 ^ (s - 1)) := ⟨by positivity⟩
  have hdvd : 2 ^ (s - 1) ∣ k.val := dvd_of_u_pow_eq_one hs hk
  have hval : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt k)
  exact (ZMod.val_eq_zero k).mp hval

end GR

/-! ### Section 2: Master representation-theoretic killing lemma for real simple modules -/

/-- A simple `FDRep ℂ P` has nontrivial underlying space. -/
lemma simple_exists_ne_zero {P : Type} [Group P] (V : FDRep ℂ P) [Simple V] :
    ∃ v : V, v ≠ 0 := by
  by_contra hall
  have hsub : ∀ v : V, v = 0 := fun v => Classical.byContradiction fun hv => hall ⟨v, hv⟩
  have hzero : Limits.IsZero V := by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply Action.Hom.ext
    ext v
    exact hsub v
  exact Simple.not_isZero V hzero

/-- Any nonzero `P`-invariant subspace of a simple `FDRep ℂ P` is `⊤`. -/
lemma simple_subrep_eq_top {P : Type} [Group P] (V : FDRep ℂ P) [Simple V]
    (W : Submodule ℂ V) (hinv : ∀ (g : P) (w : V), w ∈ W → V.ρ g w ∈ W) (hne : W ≠ ⊥) :
    W = ⊤ := by
  have hcomap : ∀ g : P, W ≤ Submodule.comap (V.ρ g) W := fun g w hw => hinv g w hw
  let Wrep : FDRep ℂ P := FDRep.of (Representation.subrepresentation V.ρ W hcomap)
  let ι : Wrep ⟶ V :=
    { hom := FGModuleCat.ofHom W.subtype
      comm := fun g => by
        ext x
        exact rfl }
  have hmono : Mono ι := by
    constructor
    intro Z f₁ f₂ heq
    apply Action.Hom.ext
    ext z
    exact congr_arg (fun φ : Z ⟶ V => φ.hom.hom.hom z) heq
  have hιne : ι ≠ 0 := by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨w, hw, hw0⟩
    intro h0
    have hz : w = 0 := congr_arg (fun φ : Wrep ⟶ V => φ.hom.hom.hom ⟨w, hw⟩) h0
    exact hw0 hz
  have hiso : IsIso ι := (Simple.mono_isIso_iff_nonzero ι).mpr hιne
  rw [eq_top_iff]
  intro v _
  have hinv_id : ((inv ι).hom.hom.hom v : V) = v :=
    congr_arg (fun φ : V ⟶ V => φ.hom.hom.hom v) (IsIso.inv_hom_id ι)
  rw [← hinv_id]
  exact ((inv ι).hom.hom.hom v).2

/-- The trace of an idempotent linear endomorphism equals the `finrank` of its range. -/
lemma trace_idempotent_eq_finrank {E : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (e : E →ₗ[ℂ] E) (he : e ∘ₗ e = e) :
    LinearMap.trace ℂ E e = (Module.finrank ℂ (LinearMap.range e) : ℂ) := by
  let r : E →ₗ[ℂ] LinearMap.range e := e.rangeRestrict
  let i : LinearMap.range e →ₗ[ℂ] E := (LinearMap.range e).subtype
  have hcomm : LinearMap.trace ℂ (LinearMap.range e) (r ∘ₗ i) = LinearMap.trace ℂ E (i ∘ₗ r) :=
    LinearMap.congr_fun
      (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ (LinearMap.range e) E) r) i
  have hri : r ∘ₗ i = LinearMap.id := by
    ext ⟨_, u, rfl⟩
    exact LinearMap.congr_fun he u
  change LinearMap.trace ℂ E (i ∘ₗ r) = (Module.finrank ℂ (LinearMap.range e) : ℂ)
  rw [← hcomm, hri, LinearMap.trace_id]

/-- Additive characters `GR s → ℂˣ` are indexed by `GR s` via the primitive `(2 ^ s)`-th root of
unity `ζ_s = exp(2 π i / 2 ^ s)`. -/
noncomputable def zeta (s : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (2 ^ s : ℂ))

lemma zeta_pow_two_pow (s : ℕ) : (zeta s) ^ (2 ^ s) = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have hne : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
  have hsimp : ((2 ^ s : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / (2 : ℂ) ^ s) =
      2 * ↑Real.pi * Complex.I := by
    push_cast
    exact mul_div_cancel₀ _ hne
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hsimp ⊢
  rw [hsimp, Complex.exp_two_pi_mul_I]

lemma zeta_pow_ne_one {s k : ℕ} (hk0 : 0 < k) (hks : k < 2 ^ s) : (zeta s) ^ k ≠ 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hratio : ((k : ℂ) / (2 : ℂ) ^ s) = (m : ℂ) := by
    apply mul_right_cancel₀ hpi
    calc ((k : ℂ) / (2 : ℂ) ^ s) * (2 * ↑Real.pi * Complex.I)
        = (k : ℂ) * (2 * ↑Real.pi * Complex.I / (2 : ℂ) ^ s) := by ring
      _ = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
  have hreal : (k : ℝ) / (2 : ℝ) ^ s = (m : ℝ) := by
    have := congr_arg Complex.re hratio
    have hcast : (((k : ℝ) / (2 : ℝ) ^ s : ℝ) : ℂ) = (k : ℂ) / (2 : ℂ) ^ s := by
      push_cast; rfl
    rw [← hcast, Complex.ofReal_re, Complex.intCast_re] at this
    exact this
  have hpos : (0 : ℝ) < (m : ℝ) := by
    rw [← hreal]; positivity
  have hlt1 : (m : ℝ) < 1 := by
    rw [← hreal, div_lt_one (by positivity)]
    exact_mod_cast hks
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hpos
  have hm1 : m < (1 : ℤ) := by exact_mod_cast hlt1
  omega

/-- The additive character `χ_s(a) = (zeta s) ^ a.val` on `ZMod (2 ^ s)`. -/
noncomputable def zmodChar (s : ℕ) (a : ZMod (2 ^ s)) : ℂ := (zeta s) ^ a.val

lemma zmodChar_zero (s : ℕ) : zmodChar s 0 = 1 := by
  have _ : NeZero (2 ^ s) := ⟨by positivity⟩
  simp [zmodChar]

lemma zmodChar_natCast (s n : ℕ) : zmodChar s (n : ZMod (2 ^ s)) = (zeta s) ^ n := by
  have _ : NeZero (2 ^ s) := ⟨by positivity⟩
  unfold zmodChar
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n (2 ^ s)]
  rw [pow_add, pow_mul, zeta_pow_two_pow, one_pow, one_mul]

lemma zmodChar_add (s : ℕ) (a b : ZMod (2 ^ s)) :
    zmodChar s (a + b) = zmodChar s a * zmodChar s b := by
  have _ : NeZero (2 ^ s) := ⟨by positivity⟩
  calc zmodChar s (a + b) = zmodChar s ((a.val + b.val : ℕ) : ZMod (2 ^ s)) := by simp
    _ = (zeta s) ^ (a.val + b.val) := zmodChar_natCast s _
    _ = zmodChar s a * zmodChar s b := by rw [pow_add]; rfl

lemma zmodChar_ne_one_of_ne_zero {s : ℕ} {a : ZMod (2 ^ s)} (ha : a ≠ 0) :
    zmodChar s a ≠ 1 := by
  have _ : NeZero (2 ^ s) := ⟨by positivity⟩
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
  exact zeta_pow_ne_one hpos (ZMod.val_lt a)

/-- The additive character pairing `grChar l r` on `GR s`. -/
noncomputable def grChar {s : ℕ} (l r : GR s) : ℂ :=
  zmodChar s (l.1 * r.1 + l.2 * r.2)

lemma grChar_add_right {s : ℕ} (l r₁ r₂ : GR s) :
    grChar l (r₁ + r₂) = grChar l r₁ * grChar l r₂ := by
  unfold grChar
  rw [show l.1 * (r₁ + r₂).1 + l.2 * (r₁ + r₂).2 =
    (l.1 * r₁.1 + l.2 * r₁.2) + (l.1 * r₂.1 + l.2 * r₂.2) by
    rw [GR.fst_add, GR.snd_add]; ring]
  exact zmodChar_add s _ _

lemma grChar_add_left {s : ℕ} (l₁ l₂ r : GR s) :
    grChar (l₁ + l₂) r = grChar l₁ r * grChar l₂ r := by
  unfold grChar
  rw [show (l₁ + l₂).1 * r.1 + (l₁ + l₂).2 * r.2 =
    (l₁.1 * r.1 + l₁.2 * r.2) + (l₂.1 * r.1 + l₂.2 * r.2) by
    rw [GR.fst_add, GR.snd_add]; ring]
  exact zmodChar_add s _ _

lemma grChar_zero_right {s : ℕ} (l : GR s) : grChar l 0 = 1 := by
  simp [grChar, GR.fst_zero, GR.snd_zero, zmodChar_zero]

lemma grChar_neg_right {s : ℕ} (l r : GR s) : grChar l (-r) = grChar (-l) r := by
  unfold grChar
  congr 1
  rw [GR.fst_neg, GR.snd_neg, GR.fst_neg, GR.snd_neg]
  ring

lemma grChar_mul_neg_right {s : ℕ} (l r : GR s) : grChar l r * grChar l (-r) = 1 := by
  rw [← grChar_add_right, add_neg_cancel, grChar_zero_right]

lemma conj_zeta (s : ℕ) : starRingEnd ℂ (zeta s) = (zeta s)⁻¹ := by
  unfold zeta
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma conj_grChar {s : ℕ} (l r : GR s) : starRingEnd ℂ (grChar l r) = grChar l (-r) := by
  have hne : grChar l r ≠ 0 := fun h0 => by
    have := grChar_mul_neg_right l r; rw [h0, zero_mul] at this; exact zero_ne_one this
  have hinv : starRingEnd ℂ (grChar l r) = (grChar l r)⁻¹ := by
    unfold grChar zmodChar
    rw [map_pow, conj_zeta, inv_pow]
  rw [hinv]
  exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, grChar_mul_neg_right])

lemma sum_grChar_left {s : ℕ} (r : GR s) :
    ∑ l : GR s, grChar l r = if r = 0 then (Fintype.card (GR s) : ℂ) else 0 := by
  split_ifs with hr
  · subst hr; simp [grChar_zero_right]
  · have hex : ∃ l₀ : GR s, grChar l₀ r ≠ 1 := by
      by_cases h1 : r.1 ≠ 0
      · refine ⟨⟨1, 0⟩, ?_⟩
        simp only [grChar, one_mul, zero_mul, add_zero]
        exact zmodChar_ne_one_of_ne_zero h1
      · have h2 : r.2 ≠ 0 := fun h2 => hr (GR.ext (not_not.mp h1) h2)
        refine ⟨⟨0, 1⟩, ?_⟩
        simp only [grChar, one_mul, zero_mul, zero_add]
        exact zmodChar_ne_one_of_ne_zero h2
    rcases hex with ⟨l₀, hl₀⟩
    have hshift : grChar l₀ r * ∑ l : GR s, grChar l r = ∑ l : GR s, grChar l r := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun l _ => l₀ + l) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => add_left_cancel h)
        (fun l _ => ⟨-l₀ + l, Finset.mem_univ _, add_neg_cancel_left l₀ l⟩)
        (fun l _ => (grChar_add_left l₀ l r).symm)
    have hsub : (grChar l₀ r - 1) * ∑ l : GR s, grChar l r = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hl₀)

lemma sum_grChar_right {s : ℕ} (l : GR s) :
    ∑ r : GR s, grChar l r = if l = 0 then (Fintype.card (GR s) : ℂ) else 0 := by
  have hsym : ∀ r : GR s, grChar l r = grChar r l := fun r => by
    simp only [grChar, mul_comm]
  simp_rw [hsym]
  exact sum_grChar_left l

lemma eq_of_grChar_eq {s : ℕ} {l₁ l₂ : GR s} (h : ∀ r : GR s, grChar l₁ r = grChar l₂ r) :
    l₁ = l₂ := by
  by_contra hne
  have hsub : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsum := sum_grChar_right (l₁ - l₂)
  rw [if_neg hsub] at hsum
  have hall : ∀ r : GR s, grChar (l₁ - l₂) r = 1 := fun r => by
    rw [sub_eq_add_neg, grChar_add_left, ← grChar_neg_right, h r, grChar_mul_neg_right]
  simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum

/-- Adjoint of multiplication by `w : GR s` with respect to the pairing `grChar`. -/
def mulAdj {s : ℕ} (w l : GR s) : GR s :=
  ⟨w.1 * l.1 + w.2 * l.2, -w.2 * l.1 + (w.1 - w.2) * l.2⟩

lemma grChar_mul_right {s : ℕ} (l w r : GR s) :
    grChar l (w * r) = grChar (mulAdj w l) r := by
  unfold grChar mulAdj
  congr 1
  rw [GR.fst_mul, GR.snd_mul]
  ring

/-- `mulAdj` is the action of the transpose ring homomorphism (and `GR s` is commutative). -/
lemma mulAdj_mul {s : ℕ} (w₁ w₂ l : GR s) :
    mulAdj (w₁ * w₂) l = mulAdj w₂ (mulAdj w₁ l) := by
  apply eq_of_grChar_eq
  intro r
  rw [← grChar_mul_right, ← grChar_mul_right, ← grChar_mul_right, mul_assoc]

/-- Fourier idempotent projector on `V` attached to `ψ : GR s → (V →ₗ[ℂ] V)` and `l : GR s`. -/
noncomputable def fourierProj {s : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
    (ψ : GR s → (E →ₗ[ℂ] E)) (l : GR s) : E →ₗ[ℂ] E :=
  ((Fintype.card (GR s) : ℂ)⁻¹) • ∑ r : GR s, grChar l (-r) • ψ r

lemma fourierProj_apply_eig {s : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
    (ψ : GR s → (E →ₗ[ℂ] E)) (l l' : GR s) {v : E}
    (hv : ∀ r : GR s, ψ r v = grChar l' r • v) :
    fourierProj ψ l v = if l' = l then v else 0 := by
  have hcard : (Fintype.card (GR s) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold fourierProj
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ r : GR s, (grChar l (-r) • ψ r) v = grChar (l' + (-l)) r • v := fun r => by
    rw [LinearMap.smul_apply, hv r, smul_smul, grChar_add_left, ← grChar_neg_right, mul_comm]
  simp_rw [hterm, ← Finset.sum_smul, sum_grChar_right]
  by_cases h1 : l' = l
  · rw [if_pos h1, if_pos (by rw [h1, add_neg_cancel]), smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · rw [if_neg h1, if_neg (fun h2 => h1 (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg]))),
      zero_smul, smul_zero]

lemma psi_fourierProj {s : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
    (ψ : GR s → (E →ₗ[ℂ] E)) (hadd : ∀ r₁ r₂, ψ (r₁ + r₂) = ψ r₁ ∘ₗ ψ r₂)
    (l r₀ : GR s) (v : E) :
    ψ r₀ (fourierProj ψ l v) = grChar l r₀ • fourierProj ψ l v := by
  unfold fourierProj
  rw [LinearMap.smul_apply, map_smul, smul_comm, LinearMap.sum_apply, map_sum]
  apply congr_arg ((Fintype.card (GR s) : ℂ)⁻¹ • ·)
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft r₀)
    (fun r : GR s => ψ r₀ ((grChar l (-r) • ψ r) v))
    (fun r : GR s => grChar l r₀ • ((grChar l (-r) • ψ r) v)) fun r => ?_
  change ψ r₀ ((grChar l (-r) • ψ r) v) = grChar l r₀ • (grChar l (-(r₀ + r)) • ψ (r₀ + r) v)
  rw [LinearMap.smul_apply, map_smul, smul_smul]
  rw [show ψ r₀ (ψ r v) = ψ (r₀ + r) v by rw [hadd]; rfl]
  congr 1
  calc grChar l (-r) = grChar l r₀ * (grChar l (-r₀) * grChar l (-r)) := by
        rw [← mul_assoc, grChar_mul_neg_right, one_mul]
    _ = grChar l r₀ * grChar l (-(r₀ + r)) := by
        rw [neg_add, grChar_add_right]

lemma fourierProj_idem {s : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
    (ψ : GR s → (E →ₗ[ℂ] E)) (hadd : ∀ r₁ r₂, ψ (r₁ + r₂) = ψ r₁ ∘ₗ ψ r₂) (l : GR s) :
    fourierProj ψ l ∘ₗ fourierProj ψ l = fourierProj ψ l := by
  ext v
  simp only [LinearMap.comp_apply]
  rw [fourierProj_apply_eig ψ l l (fun r => psi_fourierProj ψ hadd l r v), if_pos rfl]

lemma sum_fourierProj {s : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
    (ψ : GR s → (E →ₗ[ℂ] E)) (hzero : ψ 0 = LinearMap.id) :
    ∑ l : GR s, fourierProj ψ l = LinearMap.id := by
  have hcard : (Fintype.card (GR s) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold fourierProj
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ r : GR s, (∑ l : GR s, grChar l (-r) • ψ r) =
      (if -r = 0 then (Fintype.card (GR s) : ℂ) else 0) • ψ r := fun r => by
    rw [← Finset.sum_smul, sum_grChar_left]
  simp_rw [hinner, neg_eq_zero]
  simp [hzero]

/-- **Master Real-Character Killing Lemma.** Let `V : FDRep ℂ P` be a simple complex
representation of a finite group `P` with real-valued character. Suppose `ϕ : GR s → P` is an
additive-to-multiplicative map (`ϕ 0 = 1`, `ϕ (r₁ + r₂) = ϕ r₁ * ϕ r₂`) such that, modulo
`ker V.ρ`, conjugation by every `g : P` rescales `r` by some power `(GR.u s) ^ k` (`k : ℕ`).
Then `V.ρ (ϕ (2 * a)) = 1` for every `a : GR s`. -/
lemma real_simple_kills_two {P : Type} [Group P] (V : FDRep ℂ P) [Simple V]
    (hreal : ∀ h : P, (V.character h).im = 0) {s : ℕ} (hs : 1 ≤ s)
    (ϕ : GR s → P) (hϕ0 : ϕ 0 = 1) (hϕadd : ∀ r₁ r₂, ϕ (r₁ + r₂) = ϕ r₁ * ϕ r₂)
    (hconj : ∀ g : P, ∃ k : ZMod (2 ^ (s - 1)), ∀ r : GR s,
      V.ρ g⁻¹ ∘ₗ V.ρ (ϕ r) ∘ₗ V.ρ g = V.ρ (ϕ (GR.uPow s k * r))) :
    ∀ a : GR s, V.ρ (ϕ (2 * a)) = 1 := by
  let ψ : GR s → (V →ₗ[ℂ] V) := fun r => V.ρ (ϕ r)
  have hψ0 : ψ 0 = LinearMap.id := by
    change V.ρ (ϕ 0) = LinearMap.id
    rw [hϕ0, map_one]; rfl
  have hψadd : ∀ r₁ r₂, ψ (r₁ + r₂) = ψ r₁ ∘ₗ ψ r₂ := fun r₁ r₂ => by
    change V.ρ (ϕ (r₁ + r₂)) = V.ρ (ϕ r₁) ∘ₗ V.ρ (ϕ r₂)
    rw [hϕadd, map_mul]; rfl
  let eig : GR s → Submodule ℂ V := fun l =>
    { carrier := {v : V | ∀ r : GR s, ψ r v = grChar l r • v}
      add_mem' := fun {x y} hx hy r => by rw [map_add, hx r, hy r, smul_add]
      zero_mem' := fun r => by rw [map_zero, smul_zero]
      smul_mem' := fun c {x} hx r => by rw [map_smul, hx r, smul_comm] }
  have hproj_mem : ∀ (l : GR s) (v : V), fourierProj ψ l v ∈ eig l :=
    fun l v r => psi_fourierProj ψ hψadd l r v
  -- Step 1: pick l₀ with fourierProj ψ l₀ ≠ 0.
  obtain ⟨v₀, hv₀⟩ := simple_exists_ne_zero V
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : GR s, fourierProj ψ l₀ ≠ 0 := by
    by_contra hall
    have hsum := LinearMap.congr_fun (sum_fourierProj ψ hψ0) v₀
    rw [LinearMap.sum_apply, LinearMap.id_apply] at hsum
    have h0 : ∑ l : GR s, (fourierProj ψ l) v₀ = 0 :=
      Finset.sum_eq_zero fun l _ => by
        rw [Classical.byContradiction fun h => hall ⟨l, h⟩, LinearMap.zero_apply]
    exact hv₀ (hsum.symm.trans h0)
  -- Step 2: real character implies trace(fourierProj ψ (-l₀)) = conj(trace(fourierProj ψ l₀)) ≠ 0.
  have htr_pos : LinearMap.trace ℂ V (fourierProj ψ l₀) ≠ 0 := by
    rw [trace_idempotent_eq_finrank _ (fourierProj_idem ψ hψadd l₀)]
    have hrne : Module.finrank ℂ (LinearMap.range (fourierProj ψ l₀)) ≠ 0 := by
      intro hfr
      have hsub : Subsingleton (LinearMap.range (fourierProj ψ l₀)) :=
        Module.finrank_zero_iff.mp hfr
      apply hl₀
      ext u
      have heq : (⟨fourierProj ψ l₀ u, ⟨u, rfl⟩⟩ : LinearMap.range (fourierProj ψ l₀)) = 0 :=
        Subsingleton.elim _ _
      exact congr_arg Subtype.val heq
    exact Nat.cast_ne_zero.mpr hrne
  have htr_neg : LinearMap.trace ℂ V (fourierProj ψ (-l₀)) =
      starRingEnd ℂ (LinearMap.trace ℂ V (fourierProj ψ l₀)) := by
    unfold fourierProj
    rw [map_smul, map_smul, map_sum, map_sum, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀,
      map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
    have htr_real : starRingEnd ℂ (LinearMap.trace ℂ V (ψ r)) = LinearMap.trace ℂ V (ψ r) :=
      Complex.conj_eq_iff_im.mpr (hreal (ϕ r))
    rw [htr_real, conj_grChar, neg_neg, grChar_neg_right, neg_neg]
  have hneg_ne : ∃ w₀ : V, w₀ ∈ eig (-l₀) ∧ w₀ ≠ 0 := by
    have hproj_neg : fourierProj ψ (-l₀) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at htr_neg
      exact htr_pos ((starRingEnd ℂ).injective (by rw [← htr_neg, map_zero]))
    have : ∃ u : V, fourierProj ψ (-l₀) u ≠ 0 := by
      by_contra h
      exact hproj_neg (LinearMap.ext fun u => Classical.byContradiction fun hu => h ⟨u, hu⟩)
    rcases this with ⟨u, hu⟩
    exact ⟨fourierProj ψ (-l₀) u, hproj_mem (-l₀) u, hu⟩
  -- Step 3: the sum W = ⨆ m, eig (mulAdj (uPow s m) l₀) is a nonzero P-subrepresentation, hence ⊤.
  let orb : ZMod (2 ^ (s - 1)) → GR s := fun m => mulAdj (GR.uPow s m) l₀
  let W : Submodule ℂ V := ⨆ m : ZMod (2 ^ (s - 1)), eig (orb m)
  have hW_ne : W ≠ ⊥ := by
    have hmem0 : eig (orb 0) ≤ W := le_iSup (fun m => eig (orb m)) 0
    have horb0 : orb 0 = l₀ := by
      apply eq_of_grChar_eq; intro r
      rw [← grChar_mul_right, GR.uPow_zero, one_mul]
    rw [horb0] at hmem0
    intro hbot
    apply hl₀
    ext u
    have hu : fourierProj ψ l₀ u ∈ (⊥ : Submodule ℂ V) := hbot ▸ hmem0 (hproj_mem l₀ u)
    exact (Submodule.mem_bot ℂ).mp hu
  have hW_inv : ∀ (g : P) (w : V), w ∈ W → V.ρ g w ∈ W := by
    intro g
    have hsub : W ≤ Submodule.comap (V.ρ g) W := by
      refine iSup_le fun m v hv => ?_
      rcases hconj g with ⟨k, hk⟩
      have hmem : V.ρ g v ∈ eig (orb (m + k)) := by
        intro r
        have hstep := LinearMap.congr_fun (hk r) v
        simp only [LinearMap.comp_apply] at hstep
        have happ : V.ρ g (V.ρ g⁻¹ (ψ r (V.ρ g v))) = ψ r (V.ρ g v) := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [← happ, hstep]
        change V.ρ g (ψ (GR.uPow s k * r) v) = grChar (orb (m + k)) r • V.ρ g v
        rw [hv (GR.uPow s k * r), map_smul]
        congr 1
        rw [grChar_mul_right]
        unfold orb
        rw [GR.uPow_add hs m k, mulAdj_mul]
      exact le_iSup (fun m' => eig (orb m')) (m + k) hmem
    exact fun w hw => hsub hw
  have hW_top : W = ⊤ := simple_subrep_eq_top V W hW_inv hW_ne
  -- Step 4: -l₀ = orb m₀ for some m₀, forcing grChar l₀ (2 * a) = 1 for all a.
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ZMod (2 ^ (s - 1)), orb m₀ = -l₀ := by
    by_contra hnone
    rcases hneg_ne with ⟨w₀, hw₀, hw₀0⟩
    have hker : W ≤ LinearMap.ker (fourierProj ψ (-l₀)) := by
      refine iSup_le fun m v hv => ?_
      change fourierProj ψ (-l₀) v = 0
      rw [fourierProj_apply_eig ψ (-l₀) (orb m) hv, if_neg (fun h => hnone ⟨m, h⟩)]
    have hw_in : w₀ ∈ W := by rw [hW_top]; trivial
    have hzero : fourierProj ψ (-l₀) w₀ = 0 := hker hw_in
    rw [fourierProj_apply_eig ψ (-l₀) (-l₀) hw₀, if_pos rfl] at hzero
    exact hw₀0 hzero
  have hkill_l₀ : ∀ b : GR s, grChar l₀ (2 * b) = 1 := by
    intro b
    rcases GR.u_pow_add_one_eq_two_mul_unit s m₀.val with ⟨q, hq, hqu⟩
    rcases hq with ⟨qu, rfl⟩
    let r : GR s := ↑qu⁻¹ * b
    have heval : grChar (orb m₀) r = grChar (-l₀) r := by rw [hm₀]
    rw [← grChar_mul_right, ← grChar_neg_right] at heval
    have hprod : grChar l₀ ((GR.uPow s m₀ + 1) * r) = 1 := by
      rw [add_mul, one_mul, grChar_add_right, heval, mul_comm, grChar_mul_neg_right]
    have hsimp : (GR.uPow s m₀ + 1) * r = 2 * b := by
      change ((GR.u s) ^ m₀.val + 1) * (↑qu⁻¹ * b) = 2 * b
      rw [hqu, mul_assoc (2 : GR s), Units.mul_inv_cancel_left]
    rwa [hsimp] at hprod
  -- Step 5: every orb m kills 2 * a, so ψ (2 * a) fixes W = ⊤.
  intro a
  have hfix : W ≤ LinearMap.ker (ψ (2 * a) - LinearMap.id) := by
    refine iSup_le fun m v hv => ?_
    change ψ (2 * a) v - v = 0
    rw [hv (2 * a), ← grChar_mul_right,
      show GR.uPow s m * (2 * a) = 2 * (GR.uPow s m * a) by ring,
      hkill_l₀, one_smul, sub_self]
  ext v
  have hv : ψ (2 * a) v - v = 0 := hfix (by rw [hW_top]; trivial)
  exact sub_eq_zero.mp hv

/-! ### Section 3: Explicit counterexample of order `2 ^ 25` -/

/-- The doubling lift `GR 3 →+ GR 4` sending `⟨a, b⟩ mod 8` to `⟨2 * a, 2 * b⟩ mod 16`. -/
def lift2 (x : GR 3) : GR 4 :=
  ⟨2 * (x.1.val : ZMod (2 ^ 4)), 2 * (x.2.val : ZMod (2 ^ 4))⟩

lemma lift2_zero : lift2 0 = 0 := by
  have _ : NeZero (2 ^ 3) := ⟨by positivity⟩
  apply GR.ext <;> simp [lift2, GR.fst_zero, GR.snd_zero]

lemma zmod16_two_mul_natCast (n : ℕ) :
    2 * (((n : ZMod (2 ^ 3)).val : ℕ) : ZMod (2 ^ 4)) = 2 * (n : ZMod (2 ^ 4)) := by
  have _ : NeZero (2 ^ 3) := ⟨by positivity⟩
  rw [ZMod.val_natCast]
  have hdiv : n = 8 * (n / 2 ^ 3) + n % 2 ^ 3 := (Nat.div_add_mod n (2 ^ 3)).symm
  conv_rhs => rw [hdiv]
  push_cast
  have h16 : (2 : ZMod (2 ^ 4)) * 8 = 0 := by
    change ((16 : ℕ) : ZMod 16) = 0
    exact ZMod.natCast_self 16
  rw [mul_add, ← mul_assoc, h16, zero_mul, zero_add]

lemma lift2_add (x y : GR 3) : lift2 (x + y) = lift2 x + lift2 y := by
  have ha : ∀ a b : ZMod (2 ^ 3),
      2 * ((a + b).val : ZMod (2 ^ 4)) =
        2 * (a.val : ZMod (2 ^ 4)) + 2 * (b.val : ZMod (2 ^ 4)) := fun a b => by
    have h1 := zmod16_two_mul_natCast (a.val + b.val)
    simp only [Nat.cast_add, ZMod.natCast_zmod_val] at h1
    rw [h1, mul_add]
  exact GR.ext (ha x.1 y.1) (ha x.2 y.2)

lemma lift2_neg (x : GR 3) : lift2 (-x) = -lift2 x :=
  eq_neg_of_add_eq_zero_left (by rw [← lift2_add, neg_add_cancel, lift2_zero])

lemma lift2_eq_two_mul (x : GR 3) :
    lift2 x = 2 * (⟨(x.1.val : ZMod (2 ^ 4)), (x.2.val : ZMod (2 ^ 4))⟩ : GR 4) := by
  have h2 : (2 : GR 4) = ⟨2, 0⟩ := rfl
  apply GR.ext
  · rw [GR.fst_mul, h2]; dsimp [lift2]; ring
  · rw [GR.snd_mul, h2]; dsimp [lift2]; ring

lemma eq_zero_of_lift2_eq_zero {x : GR 3} (hx : lift2 x = 0) : x = 0 := by
  have coord : ∀ a : ZMod (2 ^ 3), 2 * (a.val : ZMod (2 ^ 4)) = 0 → a = 0 := by
    intro a ha
    have _ : NeZero (2 ^ 3) := ⟨by positivity⟩
    have hcast : ((2 * a.val : ℕ) : ZMod 16) = 0 := by push_cast; exact ha
    have hdvd : 16 ∣ 2 * a.val := (ZMod.natCast_eq_zero_iff (2 * a.val) 16).mp hcast
    have hlt : a.val < 8 := ZMod.val_lt a
    have h0 : a.val = 0 := by omega
    exact (ZMod.val_eq_zero a).mp h0
  exact GR.ext (coord x.1 (congr_arg GR.fst hx)) (coord x.2 (congr_arg GR.snd hx))

lemma lift2_u_mul (x : GR 3) : lift2 (GR.u 3 * x) = GR.u 4 * lift2 x := by
  have ha : ∀ a b : ZMod (2 ^ 3),
      2 * ((a + b).val : ZMod (2 ^ 4)) =
        2 * (a.val : ZMod (2 ^ 4)) + 2 * (b.val : ZMod (2 ^ 4)) :=
    fun a b => congr_arg GR.fst (lift2_add ⟨a, 0⟩ ⟨b, 0⟩)
  have hsub : ∀ a b : ZMod (2 ^ 3),
      2 * ((a - b).val : ZMod (2 ^ 4)) =
        2 * (a.val : ZMod (2 ^ 4)) - 2 * (b.val : ZMod (2 ^ 4)) :=
    fun a b => eq_sub_of_add_eq (by rw [← ha, sub_add_cancel])
  have hmul : ∀ a b : ZMod (2 ^ 3),
      2 * ((a * b).val : ZMod (2 ^ 4)) =
        2 * ((a.val : ZMod (2 ^ 4)) * (b.val : ZMod (2 ^ 4))) := fun a b => by
    have h1 := zmod16_two_mul_natCast (a.val * b.val)
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at h1
    exact h1
  have hu3 : GR.u 3 = ⟨1, 2⟩ := rfl
  have hu4 : GR.u 4 = ⟨1, 2⟩ := rfl
  have hval1 : ((1 : ZMod (2 ^ 3)).val : ZMod (2 ^ 4)) = 1 := rfl
  have hval2 : ((2 : ZMod (2 ^ 3)).val : ZMod (2 ^ 4)) = 2 := rfl
  apply GR.ext
  · change 2 * (((GR.u 3 * x).1).val : ZMod (2 ^ 4)) = (GR.u 4 * lift2 x).1
    rw [GR.fst_mul, GR.fst_mul, hu3, hu4, hsub, hmul, hmul, hval1, hval2]
    dsimp [lift2]; ring
  · change 2 * (((GR.u 3 * x).2).val : ZMod (2 ^ 4)) = (GR.u 4 * lift2 x).2
    rw [GR.snd_mul, GR.snd_mul, hu3, hu4, hsub, ha, hmul, hmul, hmul, hval1, hval2]
    dsimp [lift2]; ring

lemma lift2_u_pow_mul (n : ℕ) (x : GR 3) :
    lift2 ((GR.u 3) ^ n * x) = (GR.u 4) ^ n * lift2 x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, lift2_u_mul, ih, pow_succ', mul_assoc]

/-- Reduction homomorphism `ZMod 8 →+ ZMod 4` (i.e. `ZMod (2 ^ 3) → ZMod (2 ^ 2)`). -/
def mod4 (k : ZMod (2 ^ 3)) : ZMod (2 ^ 2) := (k.val : ZMod (2 ^ 2))

lemma mod4_add (k l : ZMod (2 ^ 3)) : mod4 (k + l) = mod4 k + mod4 l := by
  have _ : NeZero (2 ^ 3) := ⟨by positivity⟩
  unfold mod4
  rw [ZMod.val_add]
  have hdiv : k.val + l.val = 8 * ((k.val + l.val) / 8) + (k.val + l.val) % 8 :=
    (Nat.div_add_mod _ 8).symm
  have hcast := congr_arg (fun n : ℕ => (n : ZMod 4)) hdiv
  push_cast at hcast
  have h8 : (8 : ZMod 4) = 0 := by
    rw [show (8 : ZMod 4) = ((4 : ℕ) : ZMod 4) * 2 by ring, ZMod.natCast_self, zero_mul]
  rw [h8, zero_mul, zero_add] at hcast
  exact hcast.symm

lemma mod4_zero : mod4 0 = 0 := by
  have _ : NeZero (2 ^ 3) := ⟨by positivity⟩
  simp [mod4]

lemma mod4_neg (k : ZMod (2 ^ 3)) : mod4 (-k) = -mod4 k :=
  eq_neg_of_add_eq_zero_left (by rw [← mod4_add, neg_add_cancel, mod4_zero])

lemma lift2_compat (k₁ : ZMod (2 ^ 2)) (k₂ : ZMod (2 ^ 3)) (x y : GR 3) :
    lift2 ((GR.uPow 3 k₁ * x) * (GR.uPow 3 (mod4 k₂ - k₁) * y)) =
      GR.uPow 4 k₂ * lift2 (x * y) := by
  have hprod : (GR.uPow 3 k₁ * x) * (GR.uPow 3 (mod4 k₂ - k₁) * y) =
      (GR.uPow 3 k₁ * GR.uPow 3 (mod4 k₂ - k₁)) * (x * y) := by ring
  rw [hprod, ← GR.uPow_add (by omega), add_sub_cancel, mod4,
    GR.uPow_natCast (by omega), lift2_u_pow_mul]
  rfl

/-- The explicit finite `2`-group `P25` of order `2 ^ 25 = 33,554,432`. -/
structure P25 : Type where
  a : GR 3
  b : GR 3
  c : GR 4
  k₁ : ZMod (2 ^ 2)
  k₂ : ZMod (2 ^ 3)

namespace P25

lemma ext {g h : P25} (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c)
    (hk₁ : g.k₁ = h.k₁) (hk₂ : g.k₂ = h.k₂) : g = h := by
  cases g; cases h; congr

def equivProd : P25 ≃ GR 3 × GR 3 × GR 4 × ZMod (2 ^ 2) × ZMod (2 ^ 3) where
  toFun g := (g.a, g.b, g.c, g.k₁, g.k₂)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv g := by cases g; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

instance instFintype : Fintype P25 := Fintype.ofEquiv _ equivProd.symm

lemma card_p25 : Fintype.card P25 = 2 ^ 25 := by
  rw [Fintype.card_congr equivProd]
  simp only [Fintype.card_prod, GR.card_gr, ZMod.card]
  norm_num

def mul (g h : P25) : P25 where
  a := g.a + GR.uPow 3 g.k₁ * h.a
  b := g.b + GR.uPow 3 (mod4 g.k₂ - g.k₁) * h.b
  c := g.c + GR.uPow 4 g.k₂ * h.c + lift2 (g.a * (GR.uPow 3 (mod4 g.k₂ - g.k₁) * h.b))
  k₁ := g.k₁ + h.k₁
  k₂ := g.k₂ + h.k₂

def one : P25 := ⟨0, 0, 0, 0, 0⟩

def inv (g : P25) : P25 where
  a := -(GR.uPow 3 (-g.k₁) * g.a)
  b := -(GR.uPow 3 (-(mod4 g.k₂ - g.k₁)) * g.b)
  c := GR.uPow 4 (-g.k₂) * (lift2 (g.a * g.b) - g.c)
  k₁ := -g.k₁
  k₂ := -g.k₂

instance instGroup : Group P25 where
  mul := mul
  mul_assoc f g h := by
    apply ext
    · change (f.a + GR.uPow 3 f.k₁ * g.a) + GR.uPow 3 (f.k₁ + g.k₁) * h.a =
        f.a + GR.uPow 3 f.k₁ * (g.a + GR.uPow 3 g.k₁ * h.a)
      rw [GR.uPow_add (by omega : 1 ≤ 3)]
      ring
    · change (f.b + GR.uPow 3 (mod4 f.k₂ - f.k₁) * g.b) +
          GR.uPow 3 (mod4 (f.k₂ + g.k₂) - (f.k₁ + g.k₁)) * h.b =
        f.b + GR.uPow 3 (mod4 f.k₂ - f.k₁) * (g.b + GR.uPow 3 (mod4 g.k₂ - g.k₁) * h.b)
      rw [mod4_add, show mod4 f.k₂ + mod4 g.k₂ - (f.k₁ + g.k₁) =
        (mod4 f.k₂ - f.k₁) + (mod4 g.k₂ - g.k₁) by ring, GR.uPow_add (by omega : 1 ≤ 3)]
      ring
    · change (f.c + GR.uPow 4 f.k₂ * g.c +
          lift2 (f.a * (GR.uPow 3 (mod4 f.k₂ - f.k₁) * g.b))) +
          GR.uPow 4 (f.k₂ + g.k₂) * h.c +
          lift2 ((f.a + GR.uPow 3 f.k₁ * g.a) *
            (GR.uPow 3 (mod4 (f.k₂ + g.k₂) - (f.k₁ + g.k₁)) * h.b)) =
        f.c + GR.uPow 4 f.k₂ * (g.c + GR.uPow 4 g.k₂ * h.c +
          lift2 (g.a * (GR.uPow 3 (mod4 g.k₂ - g.k₁) * h.b))) +
          lift2 (f.a * (GR.uPow 3 (mod4 f.k₂ - f.k₁) *
            (g.b + GR.uPow 3 (mod4 g.k₂ - g.k₁) * h.b)))
      rw [GR.uPow_add (by omega : 1 ≤ 4), mod4_add,
        show mod4 f.k₂ + mod4 g.k₂ - (f.k₁ + g.k₁) =
          (mod4 f.k₂ - f.k₁) + (mod4 g.k₂ - g.k₁) by ring,
        GR.uPow_add (by omega : 1 ≤ 3),
        add_mul, mul_add (GR.uPow 3 (mod4 f.k₂ - f.k₁)), mul_add f.a, lift2_add, lift2_add,
        mul_assoc (GR.uPow 3 (mod4 f.k₂ - f.k₁)),
        lift2_compat f.k₁ f.k₂ g.a (GR.uPow 3 (mod4 g.k₂ - g.k₁) * h.b)]
      ring
    · exact add_assoc f.k₁ g.k₁ h.k₁
    · exact add_assoc f.k₂ g.k₂ h.k₂
  one := one
  one_mul g := ext
    (show 0 + GR.uPow 3 0 * g.a = g.a by simp [GR.uPow_zero])
    (show 0 + GR.uPow 3 (mod4 0 - 0) * g.b = g.b by simp [mod4_zero, GR.uPow_zero])
    (show 0 + GR.uPow 4 0 * g.c + lift2 (0 * (GR.uPow 3 (mod4 0 - 0) * g.b)) = g.c by
      simp [GR.uPow_zero, lift2_zero])
    (zero_add g.k₁) (zero_add g.k₂)
  mul_one g := ext
    (show g.a + GR.uPow 3 g.k₁ * 0 = g.a by simp)
    (show g.b + GR.uPow 3 (mod4 g.k₂ - g.k₁) * 0 = g.b by simp)
    (show g.c + GR.uPow 4 g.k₂ * 0 + lift2 (g.a * (GR.uPow 3 (mod4 g.k₂ - g.k₁) * 0)) = g.c by
      simp [lift2_zero])
    (add_zero g.k₁) (add_zero g.k₂)
  inv := inv
  inv_mul_cancel g := by
    apply ext
    · change -(GR.uPow 3 (-g.k₁) * g.a) + GR.uPow 3 (-g.k₁) * g.a = 0
      ring
    · change -(GR.uPow 3 (-(mod4 g.k₂ - g.k₁)) * g.b) +
        GR.uPow 3 (mod4 (-g.k₂) - -g.k₁) * g.b = 0
      rw [mod4_neg, show -mod4 g.k₂ - -g.k₁ = -(mod4 g.k₂ - g.k₁) by ring]
      ring
    · change GR.uPow 4 (-g.k₂) * (lift2 (g.a * g.b) - g.c) +
        GR.uPow 4 (-g.k₂) * g.c +
        lift2 (-(GR.uPow 3 (-g.k₁) * g.a) * (GR.uPow 3 (mod4 (-g.k₂) - -g.k₁) * g.b)) = 0
      rw [mod4_neg, neg_mul, lift2_neg,
        show -mod4 g.k₂ - -g.k₁ = mod4 (-g.k₂) - -g.k₁ by rw [mod4_neg],
        lift2_compat (-g.k₁) (-g.k₂) g.a g.b]
      ring
    · exact neg_add_cancel g.k₁
    · exact neg_add_cancel g.k₂

@[simp] lemma mul_a (g h : P25) : (g * h).a = g.a + GR.uPow 3 g.k₁ * h.a := rfl
@[simp] lemma mul_b (g h : P25) : (g * h).b = g.b + GR.uPow 3 (mod4 g.k₂ - g.k₁) * h.b := rfl
@[simp] lemma mul_c (g h : P25) :
    (g * h).c = g.c + GR.uPow 4 g.k₂ * h.c +
      lift2 (g.a * (GR.uPow 3 (mod4 g.k₂ - g.k₁) * h.b)) := rfl
@[simp] lemma mul_k₁ (g h : P25) : (g * h).k₁ = g.k₁ + h.k₁ := rfl
@[simp] lemma mul_k₂ (g h : P25) : (g * h).k₂ = g.k₂ + h.k₂ := rfl
@[simp] lemma one_a : (1 : P25).a = 0 := rfl
@[simp] lemma one_b : (1 : P25).b = 0 := rfl
@[simp] lemma one_c : (1 : P25).c = 0 := rfl
@[simp] lemma one_k₁ : (1 : P25).k₁ = 0 := rfl
@[simp] lemma one_k₂ : (1 : P25).k₂ = 0 := rfl
@[simp] lemma inv_a (g : P25) : g⁻¹.a = -(GR.uPow 3 (-g.k₁) * g.a) := rfl
@[simp] lemma inv_b (g : P25) : g⁻¹.b = -(GR.uPow 3 (-(mod4 g.k₂ - g.k₁)) * g.b) := rfl
@[simp] lemma inv_c (g : P25) : g⁻¹.c = GR.uPow 4 (-g.k₂) * (lift2 (g.a * g.b) - g.c) := rfl
@[simp] lemma inv_k₁ (g : P25) : g⁻¹.k₁ = -g.k₁ := rfl
@[simp] lemma inv_k₂ (g : P25) : g⁻¹.k₂ = -g.k₂ := rfl

lemma isPGroup : IsPGroup 2 P25 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [IsPGroup.iff_card, Nat.card_eq_fintype_card, card_p25]
  exact ⟨25, rfl⟩

lemma center_sq_eq_one : ∀ z ∈ Subgroup.center P25, z ^ 2 = 1 := by
  intro z hz
  rw [Subgroup.mem_center_iff] at hz
  have h1 := hz ⟨1, 0, 0, 0, 0⟩
  have hk₁ : z.k₁ = 0 := by
    have ha := congr_arg P25.a h1
    simp only [mul_a, GR.uPow_zero, one_mul, mul_one] at ha
    exact GR.eq_zero_of_uPow_eq_one (by omega : 1 ≤ 3)
      (add_left_cancel (ha.symm.trans (add_comm 1 z.a)))
  have hb : z.b = 0 := by
    have hc := congr_arg P25.c h1
    simp only [mul_c, mod4_zero, sub_zero, GR.uPow_zero, one_mul, mul_zero, zero_add, add_zero,
      lift2_zero] at hc
    exact eq_zero_of_lift2_eq_zero (add_left_cancel (hc.trans (add_zero z.c).symm))
  have h3 := hz ⟨0, 0, 1, 0, 0⟩
  have hk₂ : z.k₂ = 0 := by
    have hc := congr_arg P25.c h3
    simp only [mul_c, GR.uPow_zero, one_mul, mul_one, mul_zero, zero_mul, add_zero,
      lift2_zero] at hc
    exact GR.eq_zero_of_uPow_eq_one (by omega : 1 ≤ 4)
      (add_left_cancel (hc.symm.trans (add_comm 1 z.c)))
  have h2 := hz ⟨0, 1, 0, 0, 0⟩
  have ha : z.a = 0 := by
    have hc := congr_arg P25.c h2
    simp only [mul_c, hk₁, hk₂, mod4_zero, sub_zero, GR.uPow_zero, one_mul, mul_one,
      mul_zero, zero_mul, zero_add, add_zero, lift2_zero] at hc
    exact eq_zero_of_lift2_eq_zero (add_left_cancel (hc.symm.trans (add_zero z.c).symm))
  have h4 := hz ⟨0, 0, 0, 0, 1⟩
  have h2c : 2 * z.c = 0 := by
    have hc := congr_arg P25.c h4
    simp only [mul_c, ha, mul_zero, zero_mul, add_zero, zero_add, lift2_zero] at hc
    have hu1 : GR.uPow 4 1 = GR.u 4 := by
      simpa using GR.uPow_natCast (by omega : 1 ≤ 4) 1
    rw [hu1] at hc
    have hdiff : (GR.u 4 - 1) * z.c = 0 := by rw [sub_mul, one_mul, hc, sub_self]
    rcases GR.u_sub_one_eq_two_mul_unit 4 with ⟨q, hq, hqu⟩
    rw [hqu] at hdiff
    exact GR.two_mul_eq_zero_of_unit_mul hq hdiff
  rw [sq]
  apply ext <;>
    simp [ha, hb, hk₁, hk₂, GR.uPow_zero, lift2_zero, ← two_mul, h2c]

def inC (r : GR 4) : P25 := ⟨0, 0, r, 0, 0⟩
def inA (r : GR 3) : P25 := ⟨r, 0, 0, 0, 0⟩
def inB (r : GR 3) : P25 := ⟨0, r, 0, 0, 0⟩

lemma conj_inC (g : P25) (r : GR 4) : g⁻¹ * inC r * g = inC (GR.uPow 4 (-g.k₂) * r) := by
  have hexp : mod4 (-g.k₂) - -g.k₁ = -(mod4 g.k₂ - g.k₁) := by rw [mod4_neg]; ring
  apply ext
  · simp [inC]
  · simp only [mul_b, inv_b, inv_k₁, inv_k₂, mul_k₁, mul_k₂, inC, mul_zero, add_zero, hexp]
    ring
  · simp only [mul_c, inv_a, inv_c, inv_k₁, inv_k₂, mul_a, mul_k₁, mul_k₂, inC,
      mul_zero, add_zero, lift2_zero]
    rw [neg_mul, lift2_neg, lift2_compat (-g.k₁) (-g.k₂) g.a g.b]
    ring
  · simp [inC]
  · simp [inC]

lemma conj_inA (g : P25) (r : GR 3) :
    g⁻¹ * inA r * g = inA (GR.uPow 3 (-g.k₁) * r) *
      inC (lift2 ((GR.uPow 3 (-g.k₁) * r) * (GR.uPow 3 (mod4 (-g.k₂) - -g.k₁) * g.b))) := by
  have hexp : mod4 (-g.k₂) - -g.k₁ = -(mod4 g.k₂ - g.k₁) := by rw [mod4_neg]; ring
  apply ext
  · simp [inA, inC]
  · simp only [mul_b, inv_b, inv_k₁, inv_k₂, mul_k₁, mul_k₂, inA, inC, mul_zero, add_zero, hexp]
    ring
  · simp only [mul_c, inv_a, inv_c, inv_k₁, inv_k₂, mul_a, mul_k₁, mul_k₂, inA, inC,
      GR.uPow_zero, one_mul, mul_zero, add_zero, zero_add, lift2_zero]
    rw [add_mul, neg_mul, lift2_add, lift2_neg, lift2_compat (-g.k₁) (-g.k₂) g.a g.b]
    ring
  · simp [inA, inC]
  · simp [inA, inC]

lemma conj_inB (g : P25) (r : GR 3) :
    g⁻¹ * inB r * g = inB (GR.uPow 3 (-(mod4 g.k₂ - g.k₁)) * r) *
      inC (-(GR.uPow 4 (-g.k₂) * lift2 (g.a * r))) := by
  have hexp : mod4 (-g.k₂) - -g.k₁ = -(mod4 g.k₂ - g.k₁) := by rw [mod4_neg]; ring
  apply ext
  · simp [inB, inC]
  · simp only [mul_b, inv_b, inv_k₁, inv_k₂, mul_k₁, mul_k₂, inB, inC, mul_zero, add_zero, hexp]
    ring
  · simp only [mul_c, inv_a, inv_c, inv_k₁, inv_k₂, mul_a, mul_k₁, mul_k₂, inB, inC,
      GR.uPow_zero, one_mul, mul_zero, add_zero, zero_add, lift2_zero]
    rw [neg_mul, neg_mul, lift2_neg, lift2_neg, lift2_compat (-g.k₁) (-g.k₂) g.a r,
      lift2_compat (-g.k₁) (-g.k₂) g.a g.b]
    ring
  · simp [inB, inC]
  · simp [inB, inC]

lemma real_simple_kills_x_and_y (V : FDRep ℂ P25) [Simple V]
    (hreal : ∀ h : P25, (V.character h).im = 0) :
    V.ρ (inA 2) = 1 ∧ V.ρ (inB 2) = 1 := by
  have hC : ∀ c : GR 4, V.ρ (inC (2 * c)) = 1 := by
    refine real_simple_kills_two V hreal (by omega : 1 ≤ 4) inC rfl
      (fun r₁ r₂ => by apply ext <;> simp [inC, GR.uPow_zero, lift2_zero])
      (fun g => ⟨-g.k₂, fun r => ?_⟩)
    ext v
    simp only [LinearMap.comp_apply]
    change (V.ρ g⁻¹ * V.ρ (inC r) * V.ρ g) v = _
    rw [← map_mul, ← map_mul, conj_inC]
  have hlift : ∀ z : GR 3, V.ρ (inC (lift2 z)) = 1 := fun z => by
    rw [lift2_eq_two_mul]; exact hC _
  have hA : ∀ a : GR 3, V.ρ (inA (2 * a)) = 1 := by
    refine real_simple_kills_two V hreal (by omega : 1 ≤ 3) inA rfl
      (fun r₁ r₂ => by apply ext <;> simp [inA, GR.uPow_zero, lift2_zero])
      (fun g => ⟨-g.k₁, fun r => ?_⟩)
    ext v
    change (V.ρ g⁻¹ * V.ρ (inA r) * V.ρ g) v = _
    rw [← map_mul, ← map_mul, conj_inA, map_mul, hlift, mul_one]
  have hB : ∀ b : GR 3, V.ρ (inB (2 * b)) = 1 := by
    refine real_simple_kills_two V hreal (by omega : 1 ≤ 3) inB rfl
      (fun r₁ r₂ => by apply ext <;> simp [inB, mod4_zero, GR.uPow_zero, lift2_zero])
      (fun g => ⟨-(mod4 g.k₂ - g.k₁), fun r => ?_⟩)
    ext v
    change (V.ρ g⁻¹ * V.ρ (inB r) * V.ρ g) v = _
    rw [← map_mul, ← map_mul, conj_inB, map_mul]
    have hkill : V.ρ (inC (-(GR.uPow 4 (-g.k₂) * lift2 (g.a * r)))) = 1 := by
      rw [lift2_eq_two_mul, show -(GR.uPow 4 (-g.k₂) *
        (2 * (⟨((g.a * r).1.val : ZMod (2 ^ 4)), ((g.a * r).2.val : ZMod (2 ^ 4))⟩ : GR 4))) =
        2 * (-(GR.uPow 4 (-g.k₂) *
          (⟨((g.a * r).1.val : ZMod (2 ^ 4)), ((g.a * r).2.val : ZMod (2 ^ 4))⟩ : GR 4))) by ring]
      exact hC _
    rw [hkill, mul_one]
  exact ⟨by simpa using hA 1, by simpa using hB 1⟩

lemma inA_two_mul_inB_two_ne : inA 2 * inB 2 ≠ inB 2 * inA 2 := by
  intro heq
  have hc := congr_arg (fun g : P25 => g.c.1) heq
  simp only [mul_c, inA, inB, mod4_zero, sub_zero, GR.uPow_zero, one_mul, zero_mul,
    add_zero, zero_add, lift2_zero, GR.fst_zero] at hc
  have h22 : ((2 : GR 3) * (2 : GR 3)).1.val = 4 := by
    change ((4 : ZMod 8)).val = 4
    rfl
  change ((2 * ((2 : GR 3) * (2 : GR 3)).1.val : ℕ) : ZMod 16) = 0 at hc
  rw [h22] at hc
  have hdvd : 16 ∣ 8 := (ZMod.natCast_eq_zero_iff 8 16).mp hc
  omega

end P25

/-! ### Section 4: Unbounded derived length via `U_n(GR s) ⋊ (ZMod (2 ^ (s - 1))) ^ (n - 1)` -/

/-- The group `UT n s` of `n × n` upper unitriangular matrices over `GR s`. -/
structure UT (n s : ℕ) : Type where
  toMat : Matrix (Fin n) (Fin n) (GR s)
  diag : ∀ i : Fin n, toMat i i = 1
  lower : ∀ i j : Fin n, j < i → toMat i j = 0

namespace UT

lemma ext {n s : ℕ} {A B : UT n s} (h : A.toMat = B.toMat) : A = B := by
  cases A; cases B; congr

lemma mul_diag {n s : ℕ} (A B : UT n s) (i : Fin n) : (A.toMat * B.toMat) i i = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [A.diag, B.diag, one_mul]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [A.lower i k hlt, zero_mul]
    · rw [B.lower k i hgt, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma mul_lower {n s : ℕ} (A B : UT n s) {i j : Fin n} (hij : j < i) :
    (A.toMat * B.toMat) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k < i
  · rw [A.lower i k hki, zero_mul]
  · rw [B.lower k j (lt_of_lt_of_le hij (not_lt.mp hki)), mul_zero]

instance instMul (n s : ℕ) : Mul (UT n s) where
  mul A B := ⟨A.toMat * B.toMat, mul_diag A B, fun _ _ h => mul_lower A B h⟩

instance instOne (n s : ℕ) : One (UT n s) where
  one := ⟨1, fun i => Matrix.one_apply_eq i,
    fun _ _ hij => Matrix.one_apply_ne (ne_of_gt hij)⟩

lemma strict_pow_zero {n s : ℕ} (N : Matrix (Fin n) (Fin n) (GR s))
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), j.val < i.val + k → (N ^ k) i j = 0
  | 0, i, j, hij => by
    have hne : i ≠ j := fun h => by subst h; omega
    exact Matrix.one_apply_ne hne
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hli : i.val + k ≤ l.val
    · rw [hN l j (Fin.le_def.mpr (by omega)), mul_zero]
    · rw [strict_pow_zero N hN k i l (by omega), zero_mul]

def invMat {n s : ℕ} (A : UT n s) : Matrix (Fin n) (Fin n) (GR s) :=
  ∑ k ∈ Finset.range n, (-(A.toMat - 1)) ^ k

lemma invMat_mul {n s : ℕ} (A : UT n s) : invMat A * A.toMat = 1 := by
  let N : Matrix (Fin n) (Fin n) (GR s) := A.toMat - 1
  have hN : ∀ i j : Fin n, j ≤ i → (-N) i j = 0 := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp [N, A.diag]
    · simp [N, A.lower i j hlt, Matrix.one_apply_ne (ne_of_gt hlt)]
  have hpow : (-N) ^ n = 0 := by
    ext i j
    exact strict_pow_zero (-N) hN n i j (by omega)
  have hA : A.toMat = 1 - (-N) := by
    ext i j; simp [N]
  have hgeom : (∑ k ∈ Finset.range n, (-N) ^ k) * (1 - (-N)) = 1 - (-N) ^ n :=
    geom_sum_mul_neg (-N) n
  change (∑ k ∈ Finset.range n, (-N) ^ k) * A.toMat = 1
  rw [hA, hgeom, hpow, sub_zero]

lemma invMat_diag {n s : ℕ} (A : UT n s) (i : Fin n) : invMat A i i = 1 := by
  let N : Matrix (Fin n) (Fin n) (GR s) := -(A.toMat - 1)
  have hN : ∀ a b : Fin n, b ≤ a → N a b = 0 := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [N, A.diag]
    · simp [N, A.lower a b hlt, Matrix.one_apply_ne (ne_of_gt hlt)]
  unfold invMat
  rw [Matrix.sum_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      exact strict_pow_zero N hN k i i (by omega)
    · intro h0; exact absurd (Finset.mem_range.mpr hn) h0

lemma invMat_lower {n s : ℕ} (A : UT n s) {i j : Fin n} (hij : j < i) : invMat A i j = 0 := by
  let N : Matrix (Fin n) (Fin n) (GR s) := -(A.toMat - 1)
  have hN : ∀ a b : Fin n, b ≤ a → N a b = 0 := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [N, A.diag]
    · simp [N, A.lower a b hlt, Matrix.one_apply_ne (ne_of_gt hlt)]
  unfold invMat
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ =>
    strict_pow_zero N hN k i j (by have : j.val < i.val := hij; omega)

@[simp] lemma toMat_one (n s : ℕ) : (1 : UT n s).toMat = 1 := rfl
@[simp] lemma toMat_mul {n s : ℕ} (A B : UT n s) : (A * B).toMat = A.toMat * B.toMat := rfl

instance instGroup (n s : ℕ) : Group (UT n s) where
  mul_assoc A B C := ext (Matrix.mul_assoc _ _ _)
  one_mul A := ext (Matrix.one_mul _)
  mul_one A := ext (Matrix.mul_one _)
  inv A := ⟨invMat A, invMat_diag A, fun _ _ h => invMat_lower A h⟩
  inv_mul_cancel A := ext (invMat_mul A)

/-- Upper-triangular index pairs `{p : Fin n × Fin n | p.1 < p.2}`. -/
def UpperIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

instance instDecidableEqUpperIdx (n : ℕ) : DecidableEq (UpperIdx n) :=
  inferInstanceAs (DecidableEq {p : Fin n × Fin n // p.1 < p.2})

instance instFintypeUpperIdx (n : ℕ) : Fintype (UpperIdx n) :=
  Subtype.fintype (fun p : Fin n × Fin n => p.1 < p.2)

def equivFun (n s : ℕ) : UT n s ≃ (UpperIdx n → GR s) where
  toFun A p := A.toMat p.1.1 p.1.2
  invFun f :=
    { toMat := fun i j =>
        if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
      diag := fun i => by simp
      lower := fun i j hij => by
        rw [dif_neg (not_lt_of_gt hij), if_neg (ne_of_gt hij)] }
  left_inv A := by
    apply ext; ext i j
    by_cases hij : i < j
    · simp [hij]
    · simp only [dif_neg hij]
      rcases eq_or_lt_of_le (not_lt.mp hij) with rfl | hgt
      · simp [A.diag]
      · rw [if_neg (ne_of_gt hgt), A.lower i j hgt]
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩; simp [hij]

instance instFintype (n s : ℕ) : Fintype (UT n s) := Fintype.ofEquiv _ (equivFun n s).symm

lemma card_ut (n s : ℕ) : Fintype.card (UT n s) = 2 ^ (2 * s * Fintype.card (UpperIdx n)) := by
  rw [Fintype.card_congr (equivFun n s), Fintype.card_fun, GR.card_gr, ← pow_mul]

/-- Elementary transvection `transv i j hij r = I + r * E_{i, j}` in `UT n s`. -/
def transv {n s : ℕ} (i j : Fin n) (hij : i < j) (r : GR s) : UT n s where
  toMat := 1 + Matrix.single i j r
  diag a := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single, Matrix.of_apply]
    rw [if_neg (fun h : i = a ∧ j = a => ne_of_lt hij (h.1.trans h.2.symm)), add_zero]
  lower a b hba := by
    simp only [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hba), zero_add, Matrix.single,
      Matrix.of_apply]
    exact if_neg (fun h : i = a ∧ j = b => not_lt_of_gt hba (h.1 ▸ h.2 ▸ hij))

lemma single_mul_single_zero {n s : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (hne : j₁ ≠ i₂) (r₁ r₂ : GR s) :
    Matrix.single i₁ j₁ r₁ * Matrix.single i₂ j₂ r₂ = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k = j₁
  · subst h
    have h2 : Matrix.single i₂ j₂ r₂ k b = 0 := if_neg (fun hp => hne hp.1.symm)
    rw [h2, mul_zero]
  · have h1 : Matrix.single i₁ j₁ r₁ a k = 0 := if_neg (fun hp => h hp.2.symm)
    rw [h1, zero_mul]

lemma single_mul_single_eq {n s : ℕ} (i l j : Fin n) (r₁ r₂ : GR s) :
    Matrix.single i l r₁ * Matrix.single l j r₂ = Matrix.single i j (r₁ * r₂) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · by_cases ha : i = a <;> by_cases hb : j = b <;> simp [Matrix.single, ha, hb]
  · intro k _ hkl
    have h1 : Matrix.single i l r₁ a k = 0 := if_neg (fun hp => hkl hp.2.symm)
    rw [h1, zero_mul]
  · intro hl; exact absurd (Finset.mem_univ l) hl

lemma transv_zero {n s : ℕ} (i j : Fin n) (hij : i < j) : transv i j hij (0 : GR s) = 1 := by
  apply ext; ext a b; simp [transv, Matrix.single]

lemma transv_add {n s : ℕ} (i j : Fin n) (hij : i < j) (r₁ r₂ : GR s) :
    transv i j hij (r₁ + r₂) = transv i j hij r₁ * transv i j hij r₂ := by
  apply ext
  change 1 + Matrix.single i j (r₁ + r₂) = (1 + Matrix.single i j r₁) * (1 + Matrix.single i j r₂)
  rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    single_mul_single_zero (ne_of_gt hij), add_zero, add_assoc]
  congr 1
  ext a b; by_cases h : i = a ∧ j = b <;> simp [Matrix.single, h, add_comm]

lemma transv_inv {n s : ℕ} (i j : Fin n) (hij : i < j) (r : GR s) :
    (transv i j hij r)⁻¹ = transv i j hij (-r) :=
  inv_eq_of_mul_eq_one_left (by rw [← transv_add, neg_add_cancel, transv_zero])

/-- Standard Steinberg commutator relation `[I + a E_{i, l}, I + b E_{l, j}] = I + (a * b) E_{i, j}`
for `i < l < j`. -/
lemma commutator_transv {n s : ℕ} (i l j : Fin n) (hil : i < l) (hlj : l < j) (a b : GR s) :
    transv i l hil a * transv l j hlj b * (transv i l hil a)⁻¹ * (transv l j hlj b)⁻¹ =
      transv i j (lt_trans hil hlj) (a * b) := by
  rw [transv_inv, transv_inv]
  apply ext
  change (1 + Matrix.single i l a) * (1 + Matrix.single l j b) *
      (1 + Matrix.single i l (-a)) * (1 + Matrix.single l j (-b)) =
    1 + Matrix.single i j (a * b)
  have h1 : (1 + Matrix.single i l a) * (1 + Matrix.single l j b) =
      1 + Matrix.single i l a + Matrix.single l j b + Matrix.single i j (a * b) := by
    rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      single_mul_single_eq]
    abel
  have h2 : (1 + Matrix.single i l (-a)) * (1 + Matrix.single l j (-b)) =
      1 + Matrix.single i l (-a) + Matrix.single l j (-b) + Matrix.single i j (a * b) := by
    rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      single_mul_single_eq, neg_mul_neg]
    abel
  have hsimp : (1 + Matrix.single i l a + Matrix.single l j b + Matrix.single i j (a * b)) *
      (1 + Matrix.single i l (-a) + Matrix.single l j (-b) + Matrix.single i j (a * b)) =
      1 + (Matrix.single i l a + Matrix.single i l (-a)) +
        (Matrix.single l j b + Matrix.single l j (-b)) +
        (Matrix.single i j (a * b) + Matrix.single i j (a * b) + Matrix.single i j (-(a * b))) := by
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
      single_mul_single_zero (ne_of_gt hil),
      single_mul_single_zero (ne_of_gt hlj),
      single_mul_single_zero (ne_of_gt (lt_trans hil hlj)),
      single_mul_single_eq i l j a (-b), mul_neg, add_zero]
    abel
  rw [mul_assoc (_ * _), h1, h2, hsimp]
  have hcancel : ∀ (p q : Fin n) (x : GR s),
      Matrix.single p q x + Matrix.single p q (-x) = 0 := fun p q x => by
    ext u v; by_cases h : p = u ∧ q = v <;> simp [Matrix.single, h]
  rw [hcancel, hcancel, add_assoc (Matrix.single i j (a * b)), hcancel, add_zero, add_zero,
    add_zero]

/-- Diagonal torus `(ZMod (2 ^ (s - 1))) ^ n` normalized by `k 0 = 0`, modeled as
`Fin (n - 1) → ZMod (2 ^ (s - 1))`. -/
abbrev Torus (n s : ℕ) : Type := Fin (n - 1) → ZMod (2 ^ (s - 1))

def torusExp {n s : ℕ} (k : Torus n s) (i : Fin n) : ZMod (2 ^ (s - 1)) :=
  if h : i.val = 0 then 0 else k ⟨i.val - 1, by omega⟩

lemma torusExp_zero {n s : ℕ} (i : Fin n) : torusExp (0 : Torus n s) i = 0 := by
  unfold torusExp; split_ifs <;> rfl

lemma torusExp_add {n s : ℕ} (k l : Torus n s) (i : Fin n) :
    torusExp (k + l) i = torusExp k i + torusExp l i := by
  unfold torusExp; split_ifs <;> simp

lemma torusExp_neg {n s : ℕ} (k : Torus n s) (i : Fin n) :
    torusExp (-k) i = -torusExp k i := by
  unfold torusExp; split_ifs <;> simp

/-- Diagonal conjugation action of `Torus n s` on `UT n s`. -/
def act {n s : ℕ} (k : Torus n s) (A : UT n s) : UT n s where
  toMat i j := GR.uPow s (torusExp k i - torusExp k j) * A.toMat i j
  diag i := by rw [sub_self, GR.uPow_zero, A.diag, one_mul]
  lower i j hij := by rw [A.lower i j hij, mul_zero]

lemma act_zero {n s : ℕ} (A : UT n s) : act (0 : Torus n s) A = A := by
  apply ext; ext i j; simp [act, torusExp_zero, GR.uPow_zero]

lemma act_one {n s : ℕ} (k : Torus n s) : act k (1 : UT n s) = 1 := by
  apply ext; ext i j
  change GR.uPow s (torusExp k i - torusExp k j) * (1 : Matrix _ _ _) i j = (1 : Matrix _ _ _) i j
  by_cases h : i = j
  · subst h; simp [GR.uPow_zero]
  · simp [Matrix.one_apply_ne h]

lemma act_add {n s : ℕ} (hs : 1 ≤ s) (k l : Torus n s) (A : UT n s) :
    act (k + l) A = act k (act l A) := by
  apply ext; ext i j
  simp only [act, torusExp_add, show torusExp k i + torusExp l i - (torusExp k j + torusExp l j) =
    (torusExp k i - torusExp k j) + (torusExp l i - torusExp l j) by ring,
    GR.uPow_add hs, mul_assoc]

lemma act_mul {n s : ℕ} (hs : 1 ≤ s) (k : Torus n s) (A B : UT n s) :
    act k (A * B) = act k A * act k B := by
  apply ext; ext i j
  change GR.uPow s (torusExp k i - torusExp k j) * (A.toMat * B.toMat) i j =
    ∑ l : Fin n, (GR.uPow s (torusExp k i - torusExp k l) * A.toMat i l) *
      (GR.uPow s (torusExp k l - torusExp k j) * B.toMat l j)
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← GR.uPow_sub_mul_uPow_sub hs (torusExp k i) (torusExp k l) (torusExp k j)]
  ring

lemma act_transv {n s : ℕ} (k : Torus n s) (i j : Fin n) (hij : i < j) (r : GR s) :
    act k (transv i j hij r) =
      transv i j hij (GR.uPow s (torusExp k i - torusExp k j) * r) := by
  apply ext; ext a b
  change GR.uPow s (torusExp k a - torusExp k b) * (1 + Matrix.single i j r) a b =
    (1 + Matrix.single i j (GR.uPow s (torusExp k i - torusExp k j) * r)) a b
  simp only [Matrix.add_apply, mul_add]
  congr 1
  · by_cases h : a = b
    · subst h; simp [GR.uPow_zero]
    · simp [Matrix.one_apply_ne h]
  · by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single]
    · simp [Matrix.single, h]

end UT

/-- The semidirect product `PG n s = UT n s ⋊ Torus n s` (a finite `2`-group). -/
structure PG (n s : ℕ) : Type where
  fst : UT n s
  snd : UT.Torus n s

namespace PG

lemma ext {n s : ℕ} {g h : PG n s} (h1 : g.1 = h.1) (h2 : g.2 = h.2) : g = h := by
  cases g; cases h; congr

def equivProd (n s : ℕ) : PG n s ≃ UT n s × UT.Torus n s where
  toFun g := (g.1, g.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl

instance instFintype (n s : ℕ) [Fact (1 ≤ s)] : Fintype (PG n s) := by
  have _ : NeZero (2 ^ (s - 1)) := ⟨by positivity⟩
  exact Fintype.ofEquiv _ (equivProd n s).symm

instance instGroup (n s : ℕ) [Fact (1 ≤ s)] : Group (PG n s) where
  mul g h := ⟨g.1 * UT.act g.2 h.1, g.2 + h.2⟩
  mul_assoc f g h := by
    have hs : 1 ≤ s := Fact.out
    apply ext
    · change f.1 * UT.act f.2 g.1 * UT.act (f.2 + g.2) h.1 =
        f.1 * UT.act f.2 (g.1 * UT.act g.2 h.1)
      rw [UT.act_mul hs, UT.act_add hs, mul_assoc]
    · exact add_assoc f.2 g.2 h.2
  one := ⟨1, 0⟩
  one_mul g := ext (by change 1 * UT.act 0 g.1 = g.1; rw [UT.act_zero, one_mul])
    (zero_add g.2)
  mul_one g := ext (by change g.1 * UT.act g.2 1 = g.1; rw [UT.act_one, mul_one])
    (add_zero g.2)
  inv g := ⟨UT.act (-g.2) g.1⁻¹, -g.2⟩
  inv_mul_cancel g := by
    have hs : 1 ≤ s := Fact.out
    refine ext ?_ (neg_add_cancel g.2)
    change UT.act (-g.2) g.1⁻¹ * UT.act (-g.2) g.1 = 1
    rw [← UT.act_mul hs, inv_mul_cancel, UT.act_one]

lemma isPGroup (n s : ℕ) [Fact (1 ≤ s)] : IsPGroup 2 (PG n s) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : NeZero (2 ^ (s - 1)) := ⟨by positivity⟩
  rw [IsPGroup.iff_card, Nat.card_eq_fintype_card, Fintype.card_congr (equivProd n s),
    Fintype.card_prod, UT.card_ut, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← pow_mul, ← pow_add]
  exact ⟨_, rfl⟩

def inU {n s : ℕ} (A : UT n s) : PG n s := ⟨A, 0⟩

lemma inU_one (n s : ℕ) [Fact (1 ≤ s)] : inU (1 : UT n s) = 1 := rfl

lemma inU_mul {n s : ℕ} [Fact (1 ≤ s)] (A B : UT n s) : inU (A * B) = inU A * inU B :=
  ext (by change A * B = A * UT.act 0 B; rw [UT.act_zero]) (zero_add 0).symm

lemma inU_inv {n s : ℕ} [Fact (1 ≤ s)] (A : UT n s) : inU A⁻¹ = (inU A)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by rw [← inU_mul A⁻¹ A, inv_mul_cancel, inU_one])).symm

lemma inU_commutator {n s : ℕ} [Fact (1 ≤ s)] (A B : UT n s) :
    inU (A * B * A⁻¹ * B⁻¹) = inU A * inU B * (inU A)⁻¹ * (inU B)⁻¹ := by
  simp only [inU_mul, inU_inv]

lemma conj_inU {n s : ℕ} [Fact (1 ≤ s)] (g : PG n s) (A : UT n s) :
    g⁻¹ * inU A * g = inU (UT.act (-g.2) (g.1⁻¹ * A * g.1)) := by
  have hs : 1 ≤ s := Fact.out
  apply ext
  · change UT.act (-g.2) g.1⁻¹ * UT.act (-g.2) A * UT.act (-g.2 + 0) g.1 =
      UT.act (-g.2) (g.1⁻¹ * A * g.1)
    rw [add_zero, ← UT.act_mul hs, ← UT.act_mul hs]
  · change -g.2 + 0 + g.2 = 0
    simp

/-- For every `n ≥ 3` and `s ≥ 1`, the center of `PG n s` is elementary abelian. -/
lemma center_sq_eq_one {n s : ℕ} (hn : 3 ≤ n) [Fact (1 ≤ s)] :
    ∀ z ∈ Subgroup.center (PG n s), z ^ 2 = 1 := by
  have hs : 1 ≤ s := Fact.out
  intro z hz
  rw [Subgroup.mem_center_iff] at hz
  -- Step 1: z.2 = 0 by commuting with inU (transv 0 j _ 1) for each 1 ≤ j < n.
  have hk0 : z.2 = 0 := by
    ext ⟨j, hj⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    let j₁ : Fin n := ⟨j + 1, by omega⟩
    have hij : i₀ < j₁ := Fin.mk_lt_mk.mpr (by omega)
    have hcomm := congr_arg (fun g : PG n s => g.1.toMat i₀ j₁) (hz (inU (UT.transv i₀ j₁ hij 1)))
    have hlhs : ((inU (UT.transv i₀ j₁ hij 1)) * z).1.toMat i₀ j₁ = z.1.toMat i₀ j₁ + 1 := by
      change ((UT.transv i₀ j₁ hij 1 * UT.act 0 z.1).toMat) i₀ j₁ = z.1.toMat i₀ j₁ + 1
      rw [UT.act_zero]
      change ((1 + Matrix.single i₀ j₁ (1 : GR s)) * z.1.toMat) i₀ j₁ = z.1.toMat i₀ j₁ + 1
      rw [add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single j₁]
      · simp [Matrix.single, z.1.diag j₁]
      · intro k _ hkj
        have : Matrix.single i₀ j₁ (1 : GR s) i₀ k = 0 := if_neg (fun hp => hkj hp.2.symm)
        rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    have hrhs : (z * inU (UT.transv i₀ j₁ hij 1)).1.toMat i₀ j₁ =
        z.1.toMat i₀ j₁ + GR.uPow s (-z.2 ⟨j, hj⟩) := by
      change (z.1.toMat * (UT.act z.2 (UT.transv i₀ j₁ hij 1)).toMat) i₀ j₁ = _
      rw [UT.act_transv]
      change (z.1.toMat * (1 + Matrix.single i₀ j₁
        (GR.uPow s (UT.torusExp z.2 i₀ - UT.torusExp z.2 j₁) * 1))) i₀ j₁ = _
      rw [mul_one, mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_eq_single i₀]
      · have hexp0 : UT.torusExp z.2 i₀ = 0 := by simp [UT.torusExp, i₀]
        have hexpj : UT.torusExp z.2 j₁ = z.2 ⟨j, hj⟩ := by simp [UT.torusExp, j₁]
        simp [Matrix.single, z.1.diag i₀, hexp0, hexpj]
      · intro k _ hki
        have : Matrix.single i₀ j₁ (GR.uPow s (UT.torusExp z.2 i₀ - UT.torusExp z.2 j₁)) k j₁ =
            0 := if_neg (fun hp => hki hp.1.symm)
        rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hlhs, hrhs] at hcomm
    have hu : GR.uPow s (-z.2 ⟨j, hj⟩) = 1 := add_left_cancel hcomm.symm
    exact neg_eq_zero.mp (GR.eq_zero_of_uPow_eq_one hs hu)
  -- Step 2: every off-diagonal entry z.1.toMat a b = 0 except possibly (0, n - 1).
  have hoff : ∀ a b : Fin n, a < b → ¬(a.val = 0 ∧ b.val = n - 1) → z.1.toMat a b = 0 := by
    intro a b hab hnot
    have mul_single_entry : ∀ (p q : Fin n) (hpq : p < q),
        z.1.toMat * Matrix.single p q (1 : GR s) = Matrix.single p q (1 : GR s) * z.1.toMat := by
      intro p q hpq
      have hcomm := congr_arg (fun g : PG n s => g.1.toMat) (hz (inU (UT.transv p q hpq 1)))
      change (UT.transv p q hpq 1 * UT.act 0 z.1).toMat =
        (z.1 * UT.act z.2 (UT.transv p q hpq 1)).toMat at hcomm
      rw [UT.act_zero, hk0, UT.act_zero] at hcomm
      change (1 + Matrix.single p q (1 : GR s)) * z.1.toMat =
        z.1.toMat * (1 + Matrix.single p q (1 : GR s)) at hcomm
      rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one] at hcomm
      exact (add_left_cancel hcomm).symm
    by_cases ha0 : a.val = 0
    · have hbn : b.val < n - 1 := by omega
      let last : Fin n := ⟨n - 1, by omega⟩
      have hbl : b < last := Fin.mk_lt_mk.mpr hbn
      have he := congr_fun (congr_fun (mul_single_entry b last hbl) a) last
      have hl : (z.1.toMat * Matrix.single b last (1 : GR s)) a last = z.1.toMat a b := by
        rw [Matrix.mul_apply, Finset.sum_eq_single b]
        · simp [Matrix.single]
        · intro k _ hkb
          have : Matrix.single b last (1 : GR s) k last = 0 := if_neg (fun hp => hkb hp.1.symm)
          rw [this, mul_zero]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hr : (Matrix.single b last (1 : GR s) * z.1.toMat) a last = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : Matrix.single b last (1 : GR s) a k = 0 :=
          if_neg (fun hp => (ne_of_lt hab) hp.1.symm)
        rw [this, zero_mul]
      rwa [hl, hr] at he
    · let i₀ : Fin n := ⟨0, by omega⟩
      have h0a : i₀ < a := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero ha0)
      have he := congr_fun (congr_fun (mul_single_entry i₀ a h0a) i₀) b
      have hl : (z.1.toMat * Matrix.single i₀ a (1 : GR s)) i₀ b = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : Matrix.single i₀ a (1 : GR s) k b = 0 :=
          if_neg (fun hp => (ne_of_lt hab) hp.2)
        rw [this, mul_zero]
      have hr : (Matrix.single i₀ a (1 : GR s) * z.1.toMat) i₀ b = z.1.toMat a b := by
        rw [Matrix.mul_apply, Finset.sum_eq_single a]
        · simp [Matrix.single]
        · intro k _ hka
          have : Matrix.single i₀ a (1 : GR s) i₀ k = 0 := if_neg (fun hp => hka hp.2.symm)
          rw [this, zero_mul]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hl, hr] at he
      exact he.symm
  -- Step 3: 2 * z.1.toMat 0 (n - 1) = 0 by commuting with (1, k_last).
  let i₀ : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let klast : UT.Torus n s := fun _ => -1
  have h2c : 2 * z.1.toMat i₀ last = 0 := by
    have hcomm := congr_arg (fun g : PG n s => g.1.toMat i₀ last) (hz ⟨1, klast⟩)
    change (1 * UT.act klast z.1).toMat i₀ last = (z.1 * UT.act z.2 1).toMat i₀ last at hcomm
    rw [one_mul, UT.act_one, mul_one] at hcomm
    change GR.uPow s (UT.torusExp klast i₀ - UT.torusExp klast last) * z.1.toMat i₀ last =
      z.1.toMat i₀ last at hcomm
    have hexp : UT.torusExp klast i₀ - UT.torusExp klast last = 1 := by
      simp [UT.torusExp, i₀, last, klast, show ¬(n - 1 = 0) by omega]
    have hu1 : GR.uPow s 1 = GR.u s := by simpa using GR.uPow_natCast hs 1
    rw [hexp, hu1] at hcomm
    have hdiff : (GR.u s - 1) * z.1.toMat i₀ last = 0 := by
      rw [sub_mul, one_mul, hcomm, sub_self]
    rcases GR.u_sub_one_eq_two_mul_unit s with ⟨q, hq, hqu⟩
    rw [hqu] at hdiff
    exact GR.two_mul_eq_zero_of_unit_mul hq hdiff
  -- Step 4: z = (I + c E_{0, n-1}, 0) with 2 * c = 0, so z ^ 2 = 1.
  have hzmat : z.1 = UT.transv i₀ last (Fin.mk_lt_mk.mpr (by omega)) (z.1.toMat i₀ last) := by
    apply UT.ext; ext a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · by_cases hcorner : a.val = 0 ∧ b.val = n - 1
      · have ha : a = i₀ := Fin.ext hcorner.1
        have hb : b = last := Fin.ext hcorner.2
        subst ha hb
        simp [UT.transv, Matrix.single, Matrix.one_apply_ne (ne_of_lt hab)]
      · rw [hoff a b hab hcorner]
        have hne : ¬(i₀ = a ∧ last = b) := fun hp =>
          hcorner ⟨(congr_arg Fin.val hp.1).symm, (congr_arg Fin.val hp.2).symm⟩
        simp [UT.transv, Matrix.single, hne, Matrix.one_apply_ne (ne_of_lt hab)]
    · rw [z.1.diag, (UT.transv _ _ _ _).diag]
    · rw [z.1.lower a b hba, (UT.transv _ _ _ _).lower a b hba]
  have hzeq : z = inU (UT.transv i₀ last (Fin.mk_lt_mk.mpr (by omega)) (z.1.toMat i₀ last)) :=
    ext hzmat hk0
  rw [hzeq, sq, ← inU_mul, ← UT.transv_add, ← two_mul, h2c, UT.transv_zero, inU_one]

/-- Factoring a matrix in `UT n s` whose small-gap off-diagonal entries vanish and whose remaining
off-diagonal entries are divisible by `2 ^ t` into transvections killed by `V.ρ`. -/
lemma kill_high_gap {n s : ℕ} [Fact (1 ≤ s)] (V : FDRep ℂ (PG n s)) (d t : ℕ)
    (hdt : d + t = n - 1)
    (hIH : ∀ (a b : Fin n) (hab : a < b), d < b.val - a.val →
      ∀ r : GR s, V.ρ (inU (UT.transv a b hab ((2 : GR s) ^ (n - (b.val - a.val)) * r))) = 1) :
    ∀ (rem : ℕ) (Z : UT n s),
      (∀ a b : Fin n, a < b → b.val - a.val ≤ n - rem → Z.toMat a b = 0) →
      (∀ a b : Fin n, a < b → ∃ q : GR s, Z.toMat a b = (2 : GR s) ^ t * q) →
      n - rem ≥ d →
      V.ρ (inU Z) = 1
  | 0, Z, hvan, _, _ => by
    have hZ : Z = 1 := by
      apply UT.ext; ext a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · rw [hvan a b hab (by omega)]
        exact (Matrix.one_apply_ne (ne_of_lt hab)).symm
      · rw [Z.diag a, UT.toMat_one, Matrix.one_apply_eq]
      · rw [Z.lower a b hba]; exact (Matrix.one_apply_ne (ne_of_gt hba)).symm
    rw [hZ, inU_one, map_one]
  | rem + 1, Z, hvan, hdvd, hgd => by
    let g := n - (rem + 1)
    -- Peel off all entries Z.toMat a b with b.val - a.val = g + 1 one row at a time.
    have peel : ∀ (row : ℕ) (W : UT n s),
        (∀ a b : Fin n, a < b → b.val - a.val ≤ g → W.toMat a b = 0) →
        (∀ a b : Fin n, a < b → b.val - a.val = g + 1 → row ≤ a.val → W.toMat a b = 0) →
        (∀ a b : Fin n, a < b → ∃ q : GR s, W.toMat a b = (2 : GR s) ^ t * q) →
        ∃ W' : UT n s, V.ρ (inU W) = V.ρ (inU W') ∧
          (∀ a b : Fin n, a < b → b.val - a.val ≤ g + 1 → W'.toMat a b = 0) ∧
          (∀ a b : Fin n, a < b → ∃ q : GR s, W'.toMat a b = (2 : GR s) ^ t * q) := by
      intro row
      induction row with
      | zero =>
        intro W hle heq hdv
        refine ⟨W, rfl, fun a b hab hgap => ?_, hdv⟩
        rcases lt_or_eq_of_le hgap with hlt | hgg
        · exact hle a b hab (by omega)
        · exact heq a b hab hgg (Nat.zero_le _)
      | succ row ihr =>
        intro W hle heq hdv
        by_cases hvalid : row + (g + 1) < n
        · let a₀ : Fin n := ⟨row, by omega⟩
          let b₀ : Fin n := ⟨row + (g + 1), hvalid⟩
          have hab₀ : a₀ < b₀ := Fin.mk_lt_mk.mpr (by omega)
          let c := W.toMat a₀ b₀
          let W₁ : UT n s := UT.transv a₀ b₀ hab₀ (-c) * W
          have hkillT : V.ρ (inU (UT.transv a₀ b₀ hab₀ c)) = 1 := by
            rcases hdv a₀ b₀ hab₀ with ⟨q, hq⟩
            have hgap : b₀.val - a₀.val = g + 1 := by simp [a₀, b₀]
            have hexp : n - (b₀.val - a₀.val) ≤ t := by omega
            have hc_eq : c = (2 : GR s) ^ (n - (b₀.val - a₀.val)) *
                ((2 : GR s) ^ (t - (n - (b₀.val - a₀.val))) * q) := by
              change W.toMat a₀ b₀ = _
              rw [hq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hexp]
            rw [hc_eq]
            exact hIH a₀ b₀ hab₀ (by omega) _
          have hρ : V.ρ (inU W) = V.ρ (inU W₁) := by
            have hW : W = UT.transv a₀ b₀ hab₀ c * W₁ := by
              simp only [W₁, ← mul_assoc, ← UT.transv_add, add_neg_cancel, UT.transv_zero, one_mul]
            conv_lhs => rw [hW, inU_mul, map_mul, hkillT, one_mul]
          have hW₁_entry : ∀ a b : Fin n,
              W₁.toMat a b = W.toMat a b + (if a = a₀ then (-c) * W.toMat b₀ b else 0) := by
            intro a b
            change ((1 + Matrix.single a₀ b₀ (-c)) * W.toMat) a b = _
            rw [add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
              Finset.sum_eq_single b₀]
            · by_cases ha : a = a₀
              · subst ha; simp [Matrix.single]
              · have : ¬(a₀ = a) := fun h => ha h.symm
                simp [Matrix.single, ha, this]
            · intro k _ hkb
              have : Matrix.single a₀ b₀ (-c) a k = 0 := if_neg (fun hp => hkb hp.2.symm)
              rw [this, zero_mul]
            · intro h; exact absurd (Finset.mem_univ b₀) h
          have hle₁ : ∀ a b : Fin n, a < b → b.val - a.val ≤ g → W₁.toMat a b = 0 := by
            intro a b hab hgap
            rw [hW₁_entry, hle a b hab hgap, zero_add]
            split_ifs with ha
            · subst ha
              rw [W.lower b₀ b (Fin.mk_lt_mk.mpr (by dsimp [a₀, b₀] at hgap ⊢; omega)), mul_zero]
            · rfl
          have heq₁ : ∀ a b : Fin n, a < b → b.val - a.val = g + 1 → row ≤ a.val →
              W₁.toMat a b = 0 := by
            intro a b hab hgap hrow
            rw [hW₁_entry]
            rcases eq_or_lt_of_le hrow with hreq | hrlt
            · have ha : a = a₀ := Fin.ext hreq.symm
              have hb : b = b₀ := Fin.ext (by simp [b₀]; omega)
              subst ha hb
              rw [if_pos rfl, W.diag b₀, mul_one]
              exact add_neg_cancel c
            · have ha : a ≠ a₀ := fun h => by rw [h] at hrlt; simp [a₀] at hrlt
              rw [if_neg ha, add_zero]
              exact heq a b hab hgap (by omega)
          have hdv₁ : ∀ a b : Fin n, a < b → ∃ q : GR s, W₁.toMat a b = (2 : GR s) ^ t * q := by
            intro a b hab
            rw [hW₁_entry]
            rcases hdv a b hab with ⟨q₁, hq₁⟩
            rcases hdv a₀ b₀ hab₀ with ⟨q₀, hq₀⟩
            split_ifs with ha
            · refine ⟨q₁ - q₀ * W.toMat b₀ b, ?_⟩
              change W.toMat a b + (-W.toMat a₀ b₀) * W.toMat b₀ b = _
              rw [hq₁, hq₀]; ring
            · exact ⟨q₁, by rw [hq₁, add_zero]⟩
          rcases ihr W₁ hle₁ heq₁ hdv₁ with ⟨W', hρ', h1, h2⟩
          exact ⟨W', hρ.trans hρ', h1, h2⟩
        · refine ihr W hle (fun a b hab hgap hrow => ?_) hdv
          rcases eq_or_lt_of_le hrow with hreq | hrlt
          · exfalso; exact hvalid (by omega)
          · exact heq a b hab hgap (by omega)
    rcases peel n Z hvan (fun a b _ _ hna => absurd a.isLt (not_lt.mpr hna)) hdvd with
      ⟨W', hρ, hvan', hdvd'⟩
    rw [hρ]
    by_cases hrem : rem < n
    · have hng : n - rem = g + 1 := by omega
      exact kill_high_gap V d t hdt hIH rem W'
        (fun a b hab hle => hvan' a b hab (by omega)) hdvd' (by omega)
    · by_cases hn2 : 2 ≤ n
      · have hterm : n - 1 < rem + 1 := by omega
        exact kill_high_gap V d t hdt hIH (n - 1) W'
          (fun a b hab hle => hvan' a b hab (by omega)) hdvd' (by omega)
      · have hW' : W' = 1 := by
          apply UT.ext; ext a b
          rcases lt_trichotomy a b with hab | rfl | hba
          · exact absurd (show b.val < n from b.isLt) (by have : a.val < b.val := hab; omega)
          · rw [W'.diag a, UT.toMat_one, Matrix.one_apply_eq]
          · rw [W'.lower a b hba, UT.toMat_one, Matrix.one_apply_ne (ne_of_gt hba)]
        rw [hW', inU_one, map_one]

/-- **Gap-induction theorem for `PG n s`.** Every real-valued simple `V : FDRep ℂ (PG n s)` kills
`inU (transv i j hij (2 ^ (n - (j - i)) * r))` for all `i < j` and `r : GR s`. -/
lemma real_simple_kills_transv {n s : ℕ} (hn : 3 ≤ n) [Fact (1 ≤ s)]
    (V : FDRep ℂ (PG n s)) [Simple V] (hreal : ∀ h : PG n s, (V.character h).im = 0) :
    ∀ (t : ℕ), t ≤ n - 2 →
      ∀ (i j : Fin n) (hij : i < j), n - 1 - t ≤ j.val - i.val →
        ∀ r : GR s, V.ρ (inU (UT.transv i j hij ((2 : GR s) ^ (n - (j.val - i.val)) * r))) = 1 := by
  have hs : 1 ≤ s := Fact.out
  intro t
  induction t with
  | zero =>
    intro _ i j hij hgap
    have hd : j.val - i.val = n - 1 := by omega
    have hpow : n - (j.val - i.val) = 1 := by omega
    rw [hpow, pow_one]
    let ϕ : GR s → PG n s := fun r => inU (UT.transv i j hij r)
    refine real_simple_kills_two V hreal hs ϕ
      (by simp [ϕ, UT.transv_zero, inU_one])
      (fun r₁ r₂ => by simp [ϕ, UT.transv_add, inU_mul])
      (fun g => ⟨UT.torusExp (-g.2) i - UT.torusExp (-g.2) j, fun r => ?_⟩)
    have hconj_eq : g.1⁻¹ * UT.transv i j hij r * g.1 = UT.transv i j hij r := by
      apply UT.ext; ext a b
      change ((g.1⁻¹.toMat * (1 + Matrix.single i j r)) * g.1.toMat) a b =
        (1 + Matrix.single i j r) a b
      have hinv : g.1⁻¹.toMat * g.1.toMat = 1 := congr_arg UT.toMat (inv_mul_cancel g.1)
      rw [mul_add, Matrix.mul_one, add_mul, hinv, Matrix.add_apply, Matrix.add_apply]
      congr 1
      have hi0 : i.val = 0 := by omega
      have hjn : j.val = n - 1 := by omega
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · by_cases ha : a = i <;> by_cases hb : b = j
          · subst ha hb; simp [Matrix.single, g.1⁻¹.diag, g.1.diag]
          · subst ha
            rw [g.1.lower j b (Fin.mk_lt_mk.mpr (by have := fun h => hb (Fin.ext h); omega)),
              mul_zero]
            exact (if_neg (fun hp : a = a ∧ j = b => hb hp.2.symm)).symm
          · subst hb
            rw [g.1⁻¹.lower a i (Fin.mk_lt_mk.mpr (by have := fun h => ha (Fin.ext h); omega)),
              zero_mul, zero_mul]
            exact (if_neg (fun hp : i = a ∧ b = b => ha hp.1.symm)).symm
          · rw [g.1⁻¹.lower a i (Fin.mk_lt_mk.mpr (by have := fun h => ha (Fin.ext h); omega)),
              zero_mul, zero_mul]
            exact (if_neg (fun hp : i = a ∧ j = b => ha hp.1.symm)).symm
        · intro k _ hki
          have : Matrix.single i j r k j = 0 := if_neg (fun hp => hki hp.1.symm)
          rw [this, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hkj
        rw [Matrix.mul_apply, Finset.sum_eq_zero (fun l _ => ?_), zero_mul]
        have : Matrix.single i j r l k = 0 := if_neg (fun hp => hkj hp.2.symm)
        rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    ext v
    change (V.ρ g⁻¹ * V.ρ (ϕ r) * V.ρ g) v = _
    rw [← map_mul, ← map_mul, conj_inU, hconj_eq, UT.act_transv]
  | succ t iht =>
    intro htn i j hij hgap
    let d := n - 1 - (t + 1)
    have hIH : ∀ (a b : Fin n) (hab : a < b), d < b.val - a.val →
        ∀ r : GR s, V.ρ (inU (UT.transv a b hab ((2 : GR s) ^ (n - (b.val - a.val)) * r))) = 1 :=
      fun a b hab hgt r => iht (by omega) a b hab (by omega) r
    rcases lt_or_eq_of_le hgap with hstrict | heqd
    · exact hIH i j hij hstrict
    · have hpow : n - (j.val - i.val) = (t + 1) + 1 := by omega
      rw [hpow, pow_succ]
      intro r₀
      rw [show (2 : GR s) ^ (t + 1) * 2 * r₀ = (2 : GR s) ^ (t + 1) * (2 * r₀) by ring]
      let ϕ : GR s → PG n s := fun r => inU (UT.transv i j hij ((2 : GR s) ^ (t + 1) * r))
      refine real_simple_kills_two V hreal hs ϕ
        (by simp [ϕ, UT.transv_zero, inU_one])
        (fun r₁ r₂ => by simp [ϕ, mul_add, UT.transv_add, inU_mul])
        (fun g => ⟨UT.torusExp (-g.2) i - UT.torusExp (-g.2) j, fun r => ?_⟩) r₀
      let w := GR.uPow s (UT.torusExp (-g.2) i - UT.torusExp (-g.2) j)
      let Y : UT n s := UT.act (-g.2) (g.1⁻¹ * UT.transv i j hij ((2 : GR s) ^ (t + 1) * r) * g.1)
      let T : UT n s := UT.transv i j hij ((2 : GR s) ^ (t + 1) * (w * r))
      let Z : UT n s := T⁻¹ * Y
      have hY_off : ∀ a b : Fin n, a < b →
          Y.toMat a b = GR.uPow s (UT.torusExp (-g.2) a - UT.torusExp (-g.2) b) *
            ((2 : GR s) ^ (t + 1) * (g.1⁻¹.toMat a i * r * g.1.toMat j b)) := by
        intro a b hab
        have hinv : g.1⁻¹.toMat * g.1.toMat = 1 := congr_arg UT.toMat (inv_mul_cancel g.1)
        change GR.uPow s (UT.torusExp (-g.2) a - UT.torusExp (-g.2) b) *
          ((g.1⁻¹.toMat * (1 + Matrix.single i j ((2 : GR s) ^ (t + 1) * r)) * g.1.toMat) a b) = _
        rw [mul_add, Matrix.mul_one, add_mul, hinv, Matrix.add_apply,
          Matrix.one_apply_ne (ne_of_lt hab), zero_add]
        congr 1
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · simp only [Matrix.single, Matrix.of_apply, and_self, ite_true]; ring
          · intro k _ hki
            have : Matrix.single i j ((2 : GR s) ^ (t + 1) * r) k j = 0 :=
              if_neg (fun hp => hki hp.1.symm)
            rw [this, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro k _ hkj
          rw [Matrix.mul_apply, Finset.sum_eq_zero (fun l _ => ?_), zero_mul]
          have : Matrix.single i j ((2 : GR s) ^ (t + 1) * r) l k = 0 :=
            if_neg (fun hp => hkj hp.2.symm)
          rw [this, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hY_small : ∀ a b : Fin n, a < b → b.val - a.val ≤ d →
          Y.toMat a b = if a = i ∧ b = j then (2 : GR s) ^ (t + 1) * (w * r) else 0 := by
        intro a b hab hle
        rw [hY_off a b hab]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          rw [g.1⁻¹.diag, g.1.diag]; ring
        · by_cases hai : i < a
          · rw [g.1⁻¹.lower a i hai]; ring
          · have hjb : b < j := by
              have hai' : a.val ≤ i.val := not_lt.mp (fun hlt => hai (Fin.mk_lt_mk.mpr hlt))
              have hne : ¬(a.val = i.val ∧ b.val = j.val) :=
                fun hp => h ⟨Fin.ext hp.1, Fin.ext hp.2⟩
              exact Fin.mk_lt_mk.mpr (by omega)
            rw [g.1.lower j b hjb]; ring
      have hZ_entry : ∀ a b : Fin n,
          Z.toMat a b = Y.toMat a b +
            (if a = i then (-((2 : GR s) ^ (t + 1) * (w * r))) * Y.toMat j b else 0) := by
        intro a b
        have hTinv : T⁻¹ = UT.transv i j hij (-((2 : GR s) ^ (t + 1) * (w * r))) :=
          UT.transv_inv _ _ _ _
        change (T⁻¹ * Y).toMat a b = _
        rw [hTinv]
        change ((1 + Matrix.single i j (-((2 : GR s) ^ (t + 1) * (w * r)))) * Y.toMat) a b = _
        rw [add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single j]
        · by_cases ha : a = i
          · subst ha; simp [Matrix.single]
          · have : ¬(i = a) := fun hp => ha hp.symm
            simp [Matrix.single, ha, this]
        · intro k _ hkj
          have : Matrix.single i j (-((2 : GR s) ^ (t + 1) * (w * r))) a k = 0 :=
            if_neg (fun hp => hkj hp.2.symm)
          rw [this, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hZ_van : ∀ a b : Fin n, a < b → b.val - a.val ≤ n - (t + 2) → Z.toMat a b = 0 := by
        intro a b hab hle
        have hled : b.val - a.val ≤ d := by omega
        rw [hZ_entry, hY_small a b hab hled]
        by_cases ha : a = i
        · subst ha
          rw [if_pos rfl]
          by_cases hb : b = j
          · subst hb; simp [Y.diag]
          · have hbj : b < j := Fin.mk_lt_mk.mpr
              (by have := fun h => hb (Fin.ext h); omega)
            simp [hb, Y.lower j b hbj]
        · simp [ha]
      have hZ_dvd : ∀ a b : Fin n, a < b → ∃ q : GR s, Z.toMat a b = (2 : GR s) ^ (t + 1) * q := by
        intro a b hab
        rw [hZ_entry, hY_off a b hab]
        split_ifs with ha
        · exact ⟨GR.uPow s (UT.torusExp (-g.2) a - UT.torusExp (-g.2) b) *
            (g.1⁻¹.toMat a i * r * g.1.toMat j b) - (w * r) * Y.toMat j b, by ring⟩
        · exact ⟨GR.uPow s (UT.torusExp (-g.2) a - UT.torusExp (-g.2) b) *
            (g.1⁻¹.toMat a i * r * g.1.toMat j b), by ring⟩
      have hZ_kill : V.ρ (inU Z) = 1 :=
        kill_high_gap V d (t + 1) (by omega) hIH (t + 2) Z hZ_van hZ_dvd (by omega)
      have hY_eq : Y = T * Z := by simp [Z]
      ext v
      change (V.ρ g⁻¹ * V.ρ (ϕ r) * V.ρ g) v = (V.ρ (inU T)) v
      rw [← map_mul, ← map_mul, conj_inU]
      change (V.ρ (inU Y)) v = _
      rw [hY_eq, inU_mul, map_mul, hZ_kill, mul_one]

lemma derivedSeries_le_lowerCentralSeries {G : Type} [Group G] :
    ∀ k : ℕ, derivedSeries G k ≤ Subgroup.lowerCentralSeries (⊤ : Subgroup G) k
  | 0 => le_top
  | k + 1 => by
    rw [derivedSeries_succ, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mono (derivedSeries_le_lowerCentralSeries k) le_top

end PG

end Helpers

/-! ### Section 5: Exported definitions and main theorems -/

@[expose] public section

/-- The intersection of the kernels of the real-valued irreducible complex characters of `P`. -/
def realKernel (P : Type) [Group P] [Fintype P] : Set P :=
  {g | ∀ V : FDRep ℂ P, CategoryTheory.Simple V →
    (∀ h : P, (V.character h).im = 0) → V.ρ g = 1}

/-- `realKernel P` as a subgroup of `P`. -/
def realKernelSubgroup (P : Type) [Group P] [Fintype P] : Subgroup P where
  carrier := realKernel P
  one_mem' _ _ _ := map_one _
  mul_mem' {x y} hx hy V hS hR := by rw [map_mul, hx V hS hR, hy V hS hR, one_mul]
  inv_mem' {x} hx V hS hR := by
    calc V.ρ x⁻¹ = V.ρ x⁻¹ * 1 := (mul_one _).symm
      _ = V.ρ x⁻¹ * V.ρ x := by rw [hx V hS hR]
      _ = V.ρ (x⁻¹ * x) := (map_mul V.ρ x⁻¹ x).symm
      _ = 1 := by rw [inv_mul_cancel, map_one]

/-- Explicit finite `2`-group of order `2 ^ 25` with elementary abelian center whose
real-character kernel `realKernel P` is non-abelian. -/
theorem exists_counterexample_card_two_pow_25 :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P),
      Fintype.card P = 2 ^ 25 ∧
      IsPGroup 2 P ∧
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) ∧
      ∃ x ∈ realKernel P, ∃ y ∈ realKernel P, x * y ≠ y * x := by
  refine ⟨P25, inferInstance, inferInstance, P25.card_p25, P25.isPGroup, P25.center_sq_eq_one,
    P25.inA 2, ?_, P25.inB 2, ?_, P25.inA_two_mul_inB_two_ne⟩
  · intro V hS hR
    exact (P25.real_simple_kills_x_and_y V hR).1
  · intro V hS hR
    exact (P25.real_simple_kills_x_and_y V hR).2

/-- **Unbounded derived length of the real-character kernel.** For every `d : ℕ`, there exists a
finite `2`-group `P` whose center is elementary abelian (`∀ z ∈ Subgroup.center P, z ^ 2 = 1`)
such that the `d`-th derived subgroup `derivedSeries (realKernelSubgroup P) d` is nontrivial. -/
theorem exists_realKernel_derivedSeries_ne_bot (d : ℕ) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P),
      IsPGroup 2 P ∧
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) ∧
      derivedSeries (realKernelSubgroup P) d ≠ ⊥ := by
  let d' := max d 1
  have hd' : 1 ≤ d' := le_max_right d 1
  let n := 2 ^ d' + 1
  have hn : 3 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ d' := Nat.pow_le_pow_right (by omega) hd'
    omega
  let s := 2 ^ (2 * d') + 1
  have _ : Fact (1 ≤ s) := ⟨Nat.le_add_left 1 _⟩
  refine ⟨PG n s, inferInstance, inferInstance, PG.isPGroup n s, PG.center_sq_eq_one hn, ?_⟩
  let K := realKernelSubgroup (PG n s)
  -- Superdiagonal elements g_{0, m} = inU (transv m (m + 1) _ (2 ^ (2 ^ d'))) lie in K.
  have hsuper : ∀ (m : ℕ) (hm : m < 2 ^ d'),
      PG.inU (UT.transv ⟨m, by omega⟩ ⟨m + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) ((2 : GR s) ^ (2 ^ d'))) ∈ K := by
    intro m hm V hS hR
    have hkill := PG.real_simple_kills_transv hn V hR (n - 2) le_rfl
      ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega) 1
    have hexp : n - ((m + 1) - m) = 2 ^ d' := by dsimp only [n]; omega
    simp only [hexp, mul_one] at hkill
    exact hkill
  -- Binary commutator tree: for 0 ≤ t ≤ d' and m < 2 ^ (d' - t),
  -- inU (transv (m * 2 ^ t) ((m + 1) * 2 ^ t) _ (2 ^ (2 ^ (d' + t)))) lies in derivedSeries K t.
  have htree : ∀ (t : ℕ) (ht : t ≤ d') (m : ℕ) (hm : m < 2 ^ (d' - t)),
      ∃ hk : PG.inU (UT.transv
        ⟨m * 2 ^ t, by
          have h1 : m * 2 ^ t ≤ (m + 1) * 2 ^ t := Nat.mul_le_mul_right _ (Nat.le_succ m)
          have h2 : (m + 1) * 2 ^ t ≤ 2 ^ d' := by
            calc (m + 1) * 2 ^ t ≤ 2 ^ (d' - t) * 2 ^ t := Nat.mul_le_mul_right _ hm
              _ = 2 ^ d' := by rw [← pow_add, Nat.sub_add_cancel ht]
          dsimp only [n]; omega⟩
        ⟨(m + 1) * 2 ^ t, by
          have : (m + 1) * 2 ^ t ≤ 2 ^ d' := by
            calc (m + 1) * 2 ^ t ≤ 2 ^ (d' - t) * 2 ^ t := Nat.mul_le_mul_right _ hm
              _ = 2 ^ d' := by rw [← pow_add, Nat.sub_add_cancel ht]
          dsimp only [n]; omega⟩
        (Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) (by positivity)))
        ((2 : GR s) ^ (2 ^ (d' + t)))) ∈ K,
        (⟨_, hk⟩ : K) ∈ derivedSeries K t := by
    intro t
    induction t with
    | zero =>
      intro _ m hm
      simp only [Nat.sub_zero, pow_zero, mul_one, add_zero] at hm ⊢
      exact ⟨hsuper m hm, Subgroup.mem_top _⟩
    | succ t iht =>
      intro ht m hm
      have hsub : 2 ^ (d' - t) = 2 * 2 ^ (d' - (t + 1)) := by
        rw [← pow_succ', show d' - (t + 1) + 1 = d' - t by omega]
      have hm1 : 2 * m < 2 ^ (d' - t) := by omega
      have hm2 : 2 * m + 1 < 2 ^ (d' - t) := by omega
      rcases iht (by omega) (2 * m) hm1 with ⟨hk₁, hd₁⟩
      rcases iht (by omega) (2 * m + 1) hm2 with ⟨hk₂, hd₂⟩
      have hbound : (m + 1) * 2 ^ (t + 1) ≤ 2 ^ d' := by
        calc (m + 1) * 2 ^ (t + 1) ≤ 2 ^ (d' - (t + 1)) * 2 ^ (t + 1) :=
              Nat.mul_le_mul_right _ hm
          _ = 2 ^ d' := by rw [← pow_add, Nat.sub_add_cancel ht]
      have hbound' : (2 * m + 2) * 2 ^ t ≤ 2 ^ d' := by
        calc (2 * m + 2) * 2 ^ t = (m + 1) * 2 ^ (t + 1) := by rw [pow_succ']; ring
          _ ≤ 2 ^ d' := hbound
      have hpt : 0 < 2 ^ t := by positivity
      have hlt0 : 2 * m * 2 ^ t < n := by
        have : 2 * m * 2 ^ t ≤ (2 * m + 2) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
        dsimp only [n]; omega
      have hlt1 : (2 * m + 1) * 2 ^ t < n := by
        have : (2 * m + 1) * 2 ^ t ≤ (2 * m + 2) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
        dsimp only [n]; omega
      have hlt2 : (2 * m + 1 + 1) * 2 ^ t < n := by
        have : (2 * m + 1 + 1) * 2 ^ t = (2 * m + 2) * 2 ^ t := rfl
        dsimp only [n]; omega
      have hltL : m * 2 ^ (t + 1) < n := by
        have : m * 2 ^ (t + 1) ≤ (m + 1) * 2 ^ (t + 1) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [n]; omega
      have hltR : (m + 1) * 2 ^ (t + 1) < n := by dsimp only [n]; omega
      let i₀ : Fin n := ⟨2 * m * 2 ^ t, hlt0⟩
      let i₁ : Fin n := ⟨(2 * m + 1) * 2 ^ t, hlt1⟩
      let i₂ : Fin n := ⟨(2 * m + 1 + 1) * 2 ^ t, hlt2⟩
      let g₁ : K := ⟨_, hk₁⟩
      let g₂ : K := ⟨_, hk₂⟩
      let gcomm : K := g₁ * g₂ * g₁⁻¹ * g₂⁻¹
      have hcomm_sub : gcomm ∈ derivedSeries K (t + 1) := by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator hd₁ hd₂
      have hval_eq : (gcomm : PG n s) =
          PG.inU (UT.transv ⟨m * 2 ^ (t + 1), hltL⟩ ⟨(m + 1) * 2 ^ (t + 1), hltR⟩
            (Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) (by positivity)))
            ((2 : GR s) ^ (2 ^ (d' + (t + 1))))) := by
        change PG.inU (UT.transv i₀ i₁ _ _) * PG.inU (UT.transv i₁ i₂ _ _) *
            (PG.inU (UT.transv i₀ i₁ _ _))⁻¹ * (PG.inU (UT.transv i₁ i₂ _ _))⁻¹ = _
        have hpow2 : (2 : GR s) ^ (2 ^ (d' + t)) * (2 : GR s) ^ (2 ^ (d' + t)) =
            (2 : GR s) ^ (2 ^ (d' + (t + 1))) := by
          rw [← pow_add, ← two_mul, ← pow_succ', show d' + t + 1 = d' + (t + 1) by omega]
        rw [← PG.inU_commutator, UT.commutator_transv]
        congr 1
        apply UT.ext; ext a b
        have hi₀ : i₀ = ⟨m * 2 ^ (t + 1), hltL⟩ :=
          Fin.ext (by dsimp [i₀]; rw [pow_succ']; ring)
        have hi₂ : i₂ = ⟨(m + 1) * 2 ^ (t + 1), hltR⟩ :=
          Fin.ext (by dsimp [i₂]; rw [pow_succ']; ring)
        simp [UT.transv, hi₀, hi₂, hpow2]
      refine ⟨hval_eq ▸ gcomm.2, ?_⟩
      convert hcomm_sub using 1
      exact Subtype.ext hval_eq.symm
  rcases htree d' le_rfl 0 (by simp) with ⟨hk, hmem⟩
  have hmem_d : (⟨_, hk⟩ : K) ∈ derivedSeries K d :=
    derivedSeries_antitone K (le_max_left d 1) hmem
  intro hbot
  have hone : (⟨_, hk⟩ : K) = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem_d)
  have hmat := congr_arg
    (fun g : PG n s => g.1.toMat ⟨0, by dsimp only [n]; omega⟩ ⟨2 ^ d', by dsimp only [n]; omega⟩)
    (show (⟨_, hk⟩ : K).1 = PG.inU 1 from congr_arg Subtype.val hone)
  have hlt : (⟨0, by dsimp only [n]; omega⟩ : Fin n) < ⟨2 ^ d', by dsimp only [n]; omega⟩ :=
    Fin.mk_lt_mk.mpr (by positivity)
  simp only [Nat.zero_mul, zero_add, one_mul, PG.inU, UT.transv, UT.toMat_one, Matrix.add_apply,
    Matrix.one_apply_ne (ne_of_lt hlt), Matrix.single, Matrix.of_apply, and_self, ite_true,
    ← two_mul] at hmat
  exact GR.two_pow_ne_zero (by dsimp only [s]; omega : 2 ^ (2 * d') < s) hmat

/-- **Unbounded nilpotency class of the real-character kernel.** For every `c : ℕ`, there exists a
finite `2`-group `P` with elementary abelian center such that the `c`-th term of the lower central
series of `realKernelSubgroup P` is nontrivial. -/
theorem exists_realKernel_lowerCentralSeries_ne_bot (c : ℕ) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P),
      IsPGroup 2 P ∧
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) ∧
      Subgroup.lowerCentralSeries (⊤ : Subgroup (realKernelSubgroup P)) c ≠ ⊥ := by
  rcases exists_realKernel_derivedSeries_ne_bot c with ⟨P, hG, hF, hP, hZ, hne⟩
  refine ⟨P, hG, hF, hP, hZ, fun hbot => hne ?_⟩
  exact eq_bot_iff.mpr (le_trans (PG.derivedSeries_le_lowerCentralSeries c) (hbot.le))

/-- **Negative resolution of MathOverflow 414333.** Not every finite `2`-group with elementary
abelian center has abelian real-character kernel. -/
theorem mathoverflow_414333 :
    ¬ ∀ (P : Type) [Group P] [Fintype P], IsPGroup 2 P →
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) →
      ∀ x ∈ realKernel P, ∀ y ∈ realKernel P, x * y = y * x := by
  intro hall
  rcases exists_counterexample_card_two_pow_25 with
    ⟨P, hG, hF, _, hP, hZ, x, hx, y, hy, hne⟩
  exact hne (@hall P hG hF hP hZ x hx y hy)

end

end Mathoverflow414333


set_option linter.hashCommand false in
/--
info: 'Mathoverflow414333.exists_counterexample_card_two_pow_25' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow414333.exists_counterexample_card_two_pow_25

set_option linter.hashCommand false in
/--
info: 'Mathoverflow414333.exists_realKernel_derivedSeries_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow414333.exists_realKernel_derivedSeries_ne_bot

set_option linter.hashCommand false in
/--
info: 'Mathoverflow414333.exists_realKernel_lowerCentralSeries_ne_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow414333.exists_realKernel_lowerCentralSeries_ne_bot

set_option linter.hashCommand false in
/--
info: 'Mathoverflow414333.mathoverflow_414333' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow414333.mathoverflow_414333
