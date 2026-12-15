module

public import J2.TwoTwentyEight.Ends

/-! # A linear complementary factor at the two sevenfold roots in ratio 3 to 5 -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}

/-- Coordinates in which the sevenfold roots are 0 and 1. -/
structure Pair (P Q : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Face 3 5 3 2 15 P Q f J where
  leftRoot : f.rootMultiplicity 0 = 7
  rightRoot : f.rootMultiplicity 1 = 7
  hp : Bound (axis 1) P 45
  hq : Bound (axis 1) Q 75

abbrev Linear (f : Polynomial K) (a : K) := PairFactor f (X+C a) 7 1

theorem Pair.factor (h : Pair P Q f J) : ∃ a, Linear f a := by
  obtain ⟨L,d⟩ := pair_factor h.toFace h.leftRoot h.rightRoot (d := 1) rfl
  have he : L = X+C (L.coeff 0) := by
    have ht := d.monic.coeff_natDegree
    rw [d.degree] at ht
    conv_lhs => rw [L.as_sum_range_C_mul_X_pow]
    simp [d.degree,Finset.sum_range_succ,ht,add_comm]
  exact ⟨_,he ▸ d⟩

theorem Linear.simple (d : Linear f a) (t : K) (ht : t ≠ 0) (hu : t ≠ 1) :
    f.rootMultiplicity t ≤ 1 := by
  rw [d.factor,rootMultiplicity_mul (mul_ne_zero (span_monic.pow 7).ne_zero d.monic.ne_zero),
    rootMultiplicity_eq_zero (by simp [span,IsRoot,ht,sub_ne_zero.mpr hu]),zero_add]
  exact (order_le_degree _ _).trans_eq d.degree

theorem Pair.simple (h : Pair P Q f J) (t : K) (ht : t ≠ 0) (hu : t ≠ 1) :
    f.rootMultiplicity t ≤ 1 := by
  obtain ⟨a,ha⟩ := h.factor
  exact ha.simple t ht hu

theorem Pair.order (h : Pair P Q f J) (e : EndPoint z ε) : f.rootMultiplicity z = 7 := by
  rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact h.leftRoot
  exact h.rightRoot

theorem Pair.top (h : Pair P Q f J) : (slice P 45).eval 0 = 1 := by
  rw [slice_border,h.first,← show (f^3).natDegree = 45 by rw [natDegree_pow,h.degree]]
  exact (h.monic.pow 3).coeff_natDegree

theorem Pair.other (h : Pair P Q f J) : (slice Q 75).eval 0 = 1 := by
  rw [slice_border,h.second,← show (f^5).natDegree = 75 by rw [natDegree_pow,h.degree]]
  exact (h.monic.pow 5).coeff_natDegree

theorem Pair.tie [CharZero K] [IsAlgClosed K] (h : Pair P Q f J) (e : EndPoint z ε) :
    Tie (center z P) (center z Q) 3 5 7 2 5 := by
  have ch := h.chart (h.order e) (by decide)
  obtain ⟨U,V,path,_,t⟩ := ch.forced (by decide +kernel) (by decide : Nat.Coprime 2 5) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
  exact t

end J2.SevenPair
