module

public import J2.ThreeEightyFour.TwelveAdjust
import J2.Exchange.Scale
import J2.TwoRoots.Bracket
import J2.Twenty375.Lift

/-! # The five even coefficients of the quartic and their local factors -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

open scoped Classical

variable {T B N D E : K[X]} {c : K} {m : ℕ}

def pack (A₄ A₃ A₂ A₁ A₀ : K[X]) : Plane K :=
  vertical A₄ + x K^2*vertical A₃ + x K^4*vertical A₂ +
    x K^6*vertical A₁ + x K^8*vertical A₀

omit [IsAlgClosed K] [CharZero K] in
theorem packed (hp : ∀ i, 8 < i → coeffX P i = 0) (ho : ∀ i, i%2 = 1 → coeffX P i = 0) :
    P = pack (border P) (coeffX P 2) (coeffX P 4) (coeffX P 6) (coeffX P 8) := by
  apply coeffX_ext
  intro i
  simp only [pack,coeffX_add,coeffX_x_vertical]
  rw [show vertical (border P) = x K^0*vertical (border P) by simp,coeffX_x_vertical]
  by_cases hi : 8 < i
  · simp [hp i hi,show i ≠ 8 by omega,show i ≠ 6 by omega,show i ≠ 4 by omega,
      show i ≠ 2 by omega,show i ≠ 0 by omega]
  interval_cases i <;> norm_num [coeffX_zero,ho 1 rfl,ho 3 rfl,ho 5 rfl,ho 7 rfl]

theorem Column.factor (h : Column P Q f J) (hi : m+n ≤ 6) :
    nodes (group f 3)^m ∣ coeffX P n := by
  rw [nodes,← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hne =>
    (pairwise_coprime_X_sub_C (s := id) Function.injective_id hne).pow) ?_
  intro z hz
  apply order_of_center
  intro j hj
  by_contra hn
  have ht := (h.angle hz).1.first (idx n j) (MvPolynomial.mem_support_iff.mpr hn)
  rw [inward,wt_dir,idx_left,idx_right] at ht
  omega

theorem Column.pack_data (h : Column P Q f J) (a : Attached P Q)
    (hc : (group f 3).card = 4) :
    let T := nodes (group f 3)
    ∃ B N D S : K[X], P = pack (T^6) (2*T^4*B) (T^2*(B^2+2*N)) (D+2*B*N) S := by
  obtain ⟨U,hu⟩ := h.factor (n := 2) (m := 4) (by decide)
  obtain ⟨V,hv⟩ := h.factor (n := 4) (m := 2) (by decide)
  let B := C (1/2)*U
  let N := C (1/2)*(V-B^2)
  have hh : 2*C (1/2:K) = 1 := by rw [← map_ofNat C 2,← map_mul];norm_num
  have hB : 2*B = U := by rw [show B = _ from rfl,← mul_assoc,hh,one_mul]
  have hN : B^2+2*N = V := by rw [show N = _ from rfl,← mul_assoc,hh,one_mul,add_sub_cancel]
  refine ⟨B,N,coeffX P 6-2*B*N,coeffX P 8,?_⟩
  have he := packed a.ends.1 (h.even_table a hc).1
  rw [h.first,(h.four hc).1,← pow_mul,hu,hv] at he
  rw [hN,sub_add_cancel,mul_right_comm 2 _ B,hB,mul_comm U]
  exact he

end J2.ThreeEightyFour.Twelve
