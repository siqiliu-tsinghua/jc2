module

public import J2.FourHundred.FifteenThreeOuterFlat
import J2.Residue.FirstIndex
import J2.Double.Normalize

/-! # Rescaling the two columns of the double angle independently -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree.Outer
open Polynomial Residue TwoForty.First

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

def scaled (u : K) (P : Plane K) := MvPolynomial.C u⁻¹*P

theorem rescale (ha : Strip P 6) (hb : Strip Q 10)
    (hp : entry P 0 6 = a) (hq : entry Q 0 10 = b) (hu : a ≠ 0) (hv : b ≠ 0)
    (hj : localJac 9 15 P Q = MvPolynomial.C J) (hn : J ≠ 0) :
    Data (scaled a P) (scaled b Q) (a⁻¹*b⁻¹*J) := by
  refine ⟨?_,?_,?_,?_,?_,mul_ne_zero (mul_ne_zero (inv_ne_zero hu) (inv_ne_zero hv)) hn⟩
  · intro j i he
    rw [scaled,entry_scale,ha j i he,mul_zero]
  · intro j i he
    rw [scaled,entry_scale,hb j i he,mul_zero]
  · rw [scaled,entry_scale,hp,inv_mul_cancel₀ hu]
  · rw [scaled,entry_scale,hq,inv_mul_cancel₀ hv]
  · rw [scaled,scaled,localJac_scale,hj,← map_mul]

def missing (j : ℕ) := gap j ∨ j = 7

theorem sparse (i : ℕ) (hi : missing i) : SeparatedRow missing i :=
  ⟨(split_gap i hi).1,fun j hj he =>
    ((split_gap i hi).2 j hj he).imp Or.inl Or.inl⟩

theorem zero_prod (hu : ∀ i, missing i → coeffX P i = 0)
    (hv : ∀ i, missing i → coeffX Q i = 0) :
    ∀ i, missing i → coeffX (P*Q) i = 0 := by
  intro i hi
  rw [(sparse _ hi).product (fun j _ => hu j) (fun j _ => hv j),hu _ hi,hv _ hi]
  ring

theorem zoom_gap {G : Plane K} {l : ℕ} (hl : l = 0 ∨ l = 5) (he : zoom 11 5 G = x K^l*P)
    (i : ℕ) (hi : missing i) : coeffX P i = 0 := by
  ext j
  rw [coeffX_coeff,coeff_zero,← entry_pad P i j l,← he]
  by_cases e : 11*j ≤ i+l
  · apply entry_zoom_zero G (by decide)
    unfold missing gap at hi
    rw [Nat.ModEq]
    omega
  rw [← slice_coeff,slice_zoom]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by unfold missing gap at hi; omega)

variable [CharZero K]

theorem Data.silent (h : Data P Q J) (h₅ : entry P 4 5 = 0)
    (hd : (border Q).natDegree = 10) {G : Plane K} (hg : ∀ j, missing j → coeffX G j = 0) (hi : missing i)
    (hv : AtIndex Q (G*P^2) 10 n i v) (hn : i < n) : v = 0 := by
  have hp (j : ℕ) (hj : missing j) := (h.flats h₅ j hj).1
  have hq (j : ℕ) (hj : missing j) := (h.flats h₅ j hj).2
  rw [pow_two] at hv
  have hu := zero_prod hg (zero_prod hp hp)
  have he := hv.sparse_variation hn (by decide) hd (sparse _ hi)
    (fun j _ => sparse j) (fun j _ => hq j) (fun j _ => hu j)
  rw [hu _ hi,hq _ hi,mul_zero,zero_mul,sub_zero] at he
  exact he.unique (Amplitude.small (by rw [natDegree_zero,natDegree_pow,hd]; decide))

theorem silent {G : Plane K} (ha : Strip P 6) (hb : Strip Q 10)
    (hp : entry P 0 6 = a) (hq : entry Q 0 10 = b) (hu : a ≠ 0) (hw : b ≠ 0)
    (hj : localJac 9 15 P Q = MvPolynomial.C J) (hn : J ≠ 0)
    (h₅ : entry P 4 5 = 0) (hd : (border Q).natDegree = 10)
    (hg : ∀ j, missing j → coeffX G j = 0)
    (hi : missing i) (ht : i < n) (hv : AtIndex Q (G*P^2) 10 n i v) :
    v = 0 := by
  have h := rescale ha hb hp hq hu hw hj hn
  have hs := hv.scale (inv_ne_zero hw) (a⁻¹^2)
  rw [map_pow,mul_left_comm,← mul_pow] at hs
  have hne : border Q ≠ 0 := by intro e; rw [e,natDegree_zero] at hd; contradiction
  have he := h.silent (by rw [scaled,entry_scale,h₅,mul_zero]) (by
    rw [scaled,map_mul,border_C,natDegree_mul (C_ne_zero.mpr (inv_ne_zero hw)) hne,
      natDegree_C,zero_add,hd]) hg hi hs ht
  exact (mul_eq_zero.mp he).resolve_left
    (div_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) (inv_ne_zero hw))

end J2.FourHundred.FifteenThree.Outer
