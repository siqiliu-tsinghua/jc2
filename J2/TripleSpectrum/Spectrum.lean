module

public import J2.TripleSpectrum.Root

/-! # The first changing spectral coefficient is a primitive of the cubic -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}

def wave (H : Plane K) (i : ℕ) (c : K) :=
  MvPolynomial.C c*(x K^i*H^(9-i))

def series (H : Plane K) (f : ℕ → K) (n : ℕ) :=
  ∑ i ∈ Finset.range n, wave H i (f i)

theorem homogeneous (hi : i ≤ 9) (H : Plane K) (c : K) :
    localJac 1 9 H (wave H i c) = 0 := by
  have ht := localJac_pad (F := (9:ℤ)-i) (T := 9) (by omega) 1 H (H^(9-i))
  rw [sub_sub_cancel,Int.toNat_natCast] at ht
  have he := localJac_pow 1 1 H H (9-i)
  rw [Nat.cast_sub hi,Nat.cast_ofNat,mul_one,show localJac 1 1 H H = 0 by unfold localJac; ring,
    mul_zero] at he
  rw [wave,localJac_C_mul,ht,he,mul_zero,mul_zero]

variable [CharZero K]

theorem successive (hH : border H = 1) (hn : n ≤ 9)
    (hj : x K^9 ∣ 3*localJac 1 9 H W) :
    ∃ f : ℕ → K, x K^n ∣ W-series H f n ∧
      localJac 1 9 H (W-series H f n) = localJac 1 9 H W := by
  induction n with
  | zero => exact ⟨fun _ => 0,by simp,by simp [series]⟩
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih (by omega)
    let T := W-series H f n
    have hd : x K^9 ∣ 3*localJac 1 9 H T := by unfold T; rwa [he]
    have hz := coeffX_vanish hd hn
    rw [show (3:Plane K) = ↑(3:ℕ) by norm_num,coeffX_nat,localJac_row _ _ _ hf,hH,
      derivative_one,mul_zero,sub_zero,Int.cast_one,one_mul,one_mul] at hz
    have ha := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    let c := (coeffX T n).coeff 0
    have hc : coeffX T n = C c := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp ha)
    let g := Function.update f n c
    have hg : series H g (n+1) = series H f n + wave H n c := by
      rw [series,Finset.sum_range_succ,show g n = c from Function.update_self ..,series]
      congr 1
      exact Finset.sum_congr rfl (fun i hi => by
        rw [show g i = f i from Function.update_of_ne (Finset.mem_range.mp hi).ne _ _])
    have hw : W-series H g (n+1) = T-wave H n c := by rw [hg,← sub_sub]
    refine ⟨g,?_,?_⟩
    · rw [hw]
      have hv : wave H n c = x K^n*(MvPolynomial.C c*H^(9-n)) := mul_left_comm _ _ _
      refine dvd_succ_of_coeffX (dvd_sub hf (by rw [hv]; exact dvd_mul_right _ _)) ?_
      rw [coeffX_sub,hc,hv,coeffX_of_pad,map_mul,border_C,map_pow,hH,one_pow,mul_one,sub_self]
    rw [hw,localJac_sub,homogeneous (by omega),sub_zero]
    exact he

/-- The first nine coefficients are scalar. The tenth is an
antiderivative, determined up to one common scalar. -/
structure Expansion (U V H : Plane K) (D L : K[X]) (f : ℕ → K) : Prop where
  unit : border H = 1
  cube : x K^10 ∣ U-H^3
  ninth : 3*derivative L = D
  relation : x K^10 ∣ V*H^4-series H f 9-x K^9*vertical L

theorem expansion (hu : border U = 1) (hj : localJac 3 5 U V = x K^9*vertical D) :
    ∃ H L f, Expansion U V H D L f := by
  obtain ⟨H,hH,hU⟩ := root hu 9
  have hs := source_mod hU hH hj
  have ht : x K^9 ∣ 3*localJac 1 9 H (V*H^4) :=
    (dvd_sub_left (dvd_mul_right _ (vertical D))).mp ((pow_dvd_pow _ (by decide : 9 ≤ 10)).trans hs)
  obtain ⟨f,hf,he⟩ := successive hH (by decide : 9 ≤ 9) ht
  let T := V*H^4-series H f 9
  refine ⟨H,coeffX T 9,f,hH,hU,?_,?_⟩
  · have hh := coeffX_eq hs (by decide : 9 < 10)
    rw [← he,show (3:Plane K) = ↑(3:ℕ) by norm_num,coeffX_nat,localJac_row _ _ _ hf,hH,
      derivative_one,mul_zero,sub_zero,Int.cast_one,one_mul,one_mul,coeffX_of_pad,border_vertical,
      Nat.cast_ofNat] at hh
    exact hh
  apply dvd_succ_of_coeffX (dvd_sub hf (dvd_mul_right _ _))
  rw [coeffX_sub,coeffX_of_pad,border_vertical,sub_self]

end J2.TripleSpectrum
