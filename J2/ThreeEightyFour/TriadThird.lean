module

public import J2.ThreeEightyFour.TriadVelocity

/-! # The degree-46 coefficient after subtracting the leading forty-eighth power -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

omit [CharZero K] [IsAlgClosed K] in
theorem W_slice (b : K) (f : K[X]) (h : j ≤ n) :
    slice (W b f^n) j = base b^(2*j)*(-f)^(n-j)*(n.choose j:K[X]) := by
  have hh {ι : Type} (s : Finset ι) (A : ι → Plane K) :
      slice (∑ i ∈ s, A i) j = ∑ i ∈ s, slice (A i) j := by simp [slice,stripe]
  rw [W,sub_eq_add_neg,add_pow,hh]
  have he (i : ℕ) :
      slice ((along (base b^2)*y K)^i * (-along f)^(n-i) * (n.choose i:Plane K)) j =
        if i = j then base b^(2*i)*(-f)^(n-i)*(n.choose i:K[X]) else 0 := by
    rw [← slice_along_term]
    congr 1
    simp only [mul_pow,map_mul,map_pow,map_neg,map_natCast,pow_mul]
    ring
  simp_rw [he]
  exact Finset.sum_ite_eq' _ _ _ |>.trans (ite_eq_left (Finset.mem_range.mpr (by omega)))

def principal (b c : K) (f : K[X]) := along (C c*base b^24)*W b f^48

omit [CharZero K] [IsAlgClosed K] in
theorem principal_bound (b c : K) (f : K[X]) : Bound (axis 1) (principal b c f) 48 :=
  (along_bound _).mul ((W_bound _ _).pow _)

omit [CharZero K] [IsAlgClosed K] in
theorem principal_inf (b c : K) (hf : f.natDegree ≤ 2) :
    Infinity (correction b f) (principal b c f) 0 := by
  have hd : (C c*base b^24).natDegree ≤ 48 :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,base_degree])
  exact (Infinity.basic _ (along_degree hd _)).mul ((W_infinity b hf).pow 48)

omit [CharZero K] [IsAlgClosed K] in
theorem Rows.reduce (h : Rows P b c f) (hp : Bound (axis 1) P 48) :
    Bound (axis 1) (P-principal b c f) 46 := by
  have hs : slice (P-principal b c f) 48 = 0 := by
    rw [slice_sub,h.top,principal,slice_along_mul,W_slice _ _ le_rfl]
    norm_num
    ring
  have ht := (hp.sub (principal_bound _ _ _)).drop_slice (m := 48) hs
  apply Bound.drop_slice (m := 47) ht
  rw [slice_sub,h.next,principal,slice_along_mul,W_slice _ _ (by decide)]
  rw [show Nat.choose 48 47 = 48 by decide +kernel]
  norm_num
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem principal_div (b c : K) (f : K[X]) : base b^116 ∣ slice (principal b c f) 46 := by
  rw [principal,slice_along_mul,W_slice _ _ (by decide)]
  refine ⟨C c*((-f)^(48-46)*(Nat.choose 48 46:K[X])),?_⟩
  ring

theorem Rows.third (h : Rows P b c f) (p : Pair P Q b) :
    ∃ (k : K) (F : K[X]), slice P 46 = base b^115 * (C k + base b*F) := by
  have hi : Infinity (correction b f) P 0 := ⟨144,p.rp,h.width p⟩
  have hd := (hi.sub (principal_inf b c h.low)).degree
    (j := 46) (h.reduce p.hp) (n := 230) (by decide)
  obtain ⟨F,hF⟩ := principal_div b c f
  have hv : base b^115 ∣ slice (P-principal b c f) 46 := by
    rw [slice_sub,hF]
    exact dvd_sub (p.divides (by decide)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _)
  obtain ⟨G,hG,he⟩ := quotient hv (m := 0) hd
  rw [slice_sub,hF,eq_C_of_natDegree_eq_zero (show G.natDegree = 0 by omega)] at he
  refine ⟨G.coeff 0,F,?_⟩
  linear_combination he

end J2.ThreeEightyFour.Triad
